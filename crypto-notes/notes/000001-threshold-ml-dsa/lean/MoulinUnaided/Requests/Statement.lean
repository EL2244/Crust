import MoulinUnaided.Requests.Statement.Joined
import MoulinUnaided.Statement.Active
/-! # Unaided Moulin on real messages, with requests that list attempts

The game of `Statement/Active`, where the scheme after the final check is that of `Statement/Lists`. A request lists attempts of one
batch. A party takes it only if the list has no repeat and each attempt is live and unspent. The messages of one round go out as one
padded message, under a digest that takes in the list, the message, the attempts that still have a pick and all replies so far. A message counts as
signed only if each honest signer took one and the same request for it. The win is that of Model.bearing, as in `Refused/Active`, so no
command to reshare voids it. The caps on calls are those of `Refused/Level`.

Each definition follows the one of `Active`, `OneKey`, `MadeKeys` or `JoinedWhole` with the same name. The guesses cost `2^-128` at these caps, and the step to
single attempts costs a factor 64 in moves. The limits that `Active` and `Refused/Active` list stay: a classical adversary, static corruption, a fixed
list of fit committees, one key generation, the ideal parts, the caps kept by refusals, the encapsulations laid out ahead, and the run that is lost at
a read under a key that was not made. A release is noted at round 1 for the whole list, and it excuses each signature on the message.
*Differences from the specification,* beside those listed there: any list without a repeat is taken, where the protocol asks for a rising list.
List and message stand in the name at the root of the digest, the digest takes in the attempts that still have a pick and not the picks, and replies and
pads have fields for all 32 attempts of a batch. So each stream holds 33 sets of fields. A reply out of turn leaves the request waiting, where the protocol ends it.
*Not restated:* the ties of this game to those of `Active` and `OneKey` (`Active.Ties`, `OneKey.SameKey`), also at lists of one attempt. Of `closed`, the game
reads the types and the step. -/
noncomputable section
namespace MoulinUnaided.Requests
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State lists unlist)
open OneKey (Early Late seat AtCaps)
open Active (Ora)
open Moulin.Engine (Crs Top Piece)
open EngineWire (Limits Read Handle naming compileParts)
open IdealSigner (Oracle)

/-! ## Views, one PRF and one hash -/
/-- The name of a run, or of a request with its batch, list, message and signers. -/
abbrev Name := MoulinUnaided.Name ⊕ ℕ × Task × List Slot × Bytes × Finset ℕ
/-- A reply, a reply to a request, the attempts that send, or a list of commitments or openings. -/
abbrev Part := (In ⊕ Lists.Reply ⊕ List Slot) ⊕ Listed (Octets 64) Bits (Octets 64)
/-- A view as a name and its common parts, newest first. -/
def readView : rounds'.At × List (Listed (Octets 64) Bits (Octets 64)) → Name × List Part
  | ((.inl p, S), h) => (.inl (p.sid, p.task, p.attempt, S), h.reverse.map .inr ++ p.view.map (.inl <| .inl ·))
  | ((.inr r, S), h) => (.inr (r.order.sid, r.task, r.order.list, r.order.msg, S), h.reverse.map .inr ++
      .inl (.inr (.inr r.alive)) :: r.order.view.map (.inl <| .inr <| .inl ·) ++ r.batch.map (.inl <| .inl ·))
section
variable (G : Engine.Setup)
/-- A stream, of which each label reads its own part. -/
abbrev Stream := ((Octets 32 × Engine.Dealt) × EngineWire.Pad) × rounds'.V × F × Octets 32
instance : Inhabited Stream := ⟨(((default, 0), 0), 0, 0, default)⟩
abbrev Hashed := ((EngineWire.Name G ⊕ Piece × Engine.Common G) ⊕ Engine.Common G) ⊕ Name ⊕ Octets 64 × Part
/-- The hash and the PRF, two encodings of 64 bytes, and the name of the session that a number stands for. -/
structure Tools : Type 1 where
  (W : Type) [addW : AddCommGroup W] [finW : Fintype W] (enc : Piece ≃ W) (bytes : Piece ≃ Octets 64)
  (hash : Hashed G → Piece) (prf : Octets 32 → Early G ⊕ Late → Stream) (name : ℕ → EngineWire.Name G)
attribute [instance] Tools.addW Tools.finW
variable {G} (T : Tools G)
@[reducible] def Tools.engine : EngineWire.Suite G :=
  ⟨Octets 32, Octets 32, T.W, T.enc, fun y => T.hash (.inl y), fun k x => (T.prf k (.inl (.inl x))).1.1⟩
def Tools.wider : EngineWire.Wider T.engine := ⟨fun k x => (T.prf k (.inl x)).1, fun _ _ => rfl⟩
def Tools.digest (y : Name ⊕ Octets 64 × Part) : Octets 64 := T.bytes (T.hash (.inr y))
/-- The channels of the later rounds. A key name is the number and the task of the session, for a request those of its batch. -/
@[reducible] def Tools.suite : Suite rounds' where
  KN := ℕ × Task
  W := Bits
  Dig := Octets 64
  K := Octets 32
  Tag := Octets 32
  Rnd := Octets 64
  Fp := Octets 64
  keyOf p := p.elim (fun p => (p.sid, p.task)) fun r => (r.order.sid, r.task)
  enc := shareBits
  dec := partialInv shareBits
  dec_enc := partialInv_left shareBits_injective
  digest v := chain T.digest (readView v).1 (readView v).2
  F k x := (T.prf k (.inr x)).2
end
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}

/-! ## Inputs, keys and sides -/
/-- The keys of honest pairs: those that the engine names, and one of its own for a pair that holds no two memberships. -/
abbrev PairKey := Handle (Z.setup C R) ⊕ T.suite.Handle
/-- **The key that a pair uses in the later rounds.** -/
def keyFor (h : T.suite.Handle) : PairKey T := match seat (C := C) (R := R) h.1.2 h.2.1, seat (C := C) (R := R) h.1.2 h.2.2 with
  | some i, some j => .inl (match h.1.2 with
      | .keygen _ => .inr (T.name h.1.1)
      | .batch old k .. => .inl (k.com.label, old)
      | .reshare old k S _ => if h.2.1 ∈ S ∧ h.2.2 ∈ S then .inl (k.com.label, old) else .inr (T.name h.1.1), min i j, max i j)
  | _, _ => .inr h
/-- A session of a pair is a name and the pair, and its origin drops the nonces. A stored share points to the session that its number
names. -/
@[reducible] def keys : KeyChain.Plan where
  H := PairKey T
  S := EngineWire.Name (Z.setup C R) × Fin Z.n × Fin Z.n
  Org := Job Z C R × Fin Z.n × Fin Z.n
  Id := Fin Z.n
  Lab := Fin Z.n × Fin Z.n × Piece
  root | .inl (.inr s, p) => some ((s, p), false) | .inl (.inl (_, no), p) => some ((T.name no, p), true) | .inr _ => none
  origin s := (s.1.1, s.2)
  ends o := o.2
  label s := (s.2.1, s.2.2, T.hash (.inl (.inl (.inl s.1))))
/-- The PRF of `T` with one more label, whose stream is read as a key. -/
structure Storing where
  (prf : Octets 32 → (Early (Z.setup C R) ⊕ Late) ⊕ (keys T).Lab → Stream × Octets 32) (agrees : ∀ k x, (prf k (.inl x)).1 = T.prf k x)
/-- The inputs of streams before the hash, in the engine's rounds and in the later rounds. -/
abbrev Plain := EngineWire.Plain (Z.setup C R) ⊕ T.suite.Input
def pairKey : Plain T → PairKey T | .inl x => .inl x.handle | .inr x => keyFor T (T.suite.handle x.2.1 x.2.2.1 x)
def flat : Plain T → Early (Z.setup C R) ⊕ Late := Sum.map T.engine.flat T.suite.hashed
/-- An input names its session through its key. -/
@[reducible] def plan : KeyChain.Plan := { keys T with H := Plain T, root := (keys T).root ∘ pairKey T }
/-- Party `i` acts in the greater membership of the pair. -/
def second (i : Option ℕ) (h : T.suite.Handle) : Bool :=
  (keyFor T h).elim (fun k => i.bind (seat (C := C) (R := R) h.1.2) = some k.2.2) fun _ => false

/-! ## The game -/
section
variable (Γ : EngineWire.Suite (Z.setup C R))
/-- A party fetches its outputs and asks whether the listed attempts are live. The adversary reads the constants and moves in the engine. -/
inductive Want | fetch (sid : ℕ) (t : Task) (new : Bool) | live (sid : ℕ) (l : List Slot) | crs
  | engine (y : EngineWire.Move (rest Q Z C R).face Γ ⊕ EngineWire.Small Γ)
abbrev Want.Ans : Want Q Γ → Type
  | .fetch .. => Option Fetched | .live .. => Prop | .crs => Crs (Z.setup C R) | .engine y => Option (EngineWire.Asking _ Γ y)
/-- The calls of the scheme's steps. -/
def pass : (y : (Oracle ⊕ Ask) ⊕ Act rounds' rounds'.V F) → Prog ((Oracle ⊕ Want Q Γ) ⊕ Act rounds' rounds'.V F)
    (Two (Two Oracle.Answer (Want.Ans Q Γ)) (Act.Ans rounds')) (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds') y)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inr y) .ret
  | .inl (.inr (.fetch sid t new)) => .ask (.inl (.inr (.fetch sid t new))) .ret | .inl (.inr (.name ..)) => pure ()
def isBase : EngineWire.Move (rest Q Z C R).face Γ ⊕ EngineWire.Small Γ → Bool | .inl (.base _) => true | _ => false
end
/-- The attempts that a command asks for. -/
def asked : Command τ' ⊕ In ⊕ Lists.Reply → Option (ℕ × List Slot) | .inl (.sign ⟨_, _, _, .inr x⟩) => some x | _ => none
/-- The protocol with the engine's network as its resource. An adversary makes the moves of this protocol. -/
@[reducible] def closed : Protocol τ' Oracle Oracle.Answer rounds' where
  In := In ⊕ Lists.Reply
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := State × Set ℕ
  Shared := (Crs (Z.setup C R) × JoinedWhole.Net T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => ((.init, fun _ => none), ∅), (← EngineWire.constants, JoinedWhole.fresh T.engine), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x _ m := if x.isRight ∧ k ∉ m.2 then pure ((none, []), m) else do
    if ← (asked x).elim (pure True) fun y => .ask (.inl (.inr (.live y.1 y.2))) .ret then
      (fun r => (r.1, r.2, insert k m.2)) <$> (Lists.step i k m.1 x).via (pass Q T.engine)
    else pure ((none, []), m)
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> (protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0)
    | .live sid l, z => pure ((∃ i ∈ c, ¬ bad i) ∧ ∀ a ∈ l, z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (JoinedWhole.network T.wider L (rules n) z.1.1 y z.1.2).serve (around Q Z C R) z.2
  verify := (protocol Q).verify
def onStore : (x : Top (rest Q Z C R).face ⊕ Read (Z.setup C R)) → Store Z C R → Prog (Ora (Z.setup C R)) (Active.Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × Store Z C R)
  | .inl x, w => Active.inner (around Q Z C R x w)
  | .inr y, w => .ask (.inr (.inr y)) fun r => .ret (r, w)
/-- The protocol on the network whose streams name their reader. -/
@[reducible] def heard : Protocol τ' (Ora (Z.setup C R)) (Active.Ora.Ans _) rounds' where
  In := In ⊕ Lists.Reply
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := State × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => ((.init, fun _ => none), ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x c m := ((closed Q T L n).step i k x c m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> Active.inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid l, z => pure ((∃ i ∈ c, ¬ bad i) ∧ ∀ a ∈ l, z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.Named.lines T.wider (rules n) L z.1.1 y z.1.2).serve (onStore Q) z.2
  verify p k m s := Active.inner ((protocol Q).verify p k m s)
/-- The rules of `Lists.model'`. -/
def board : Model (heard Q T L n).onBoard :=
  { Model.static fun c => c.T - 1 with
    allows w _ _ x := {y : ℕ × Slot | ∃ h S msg l, y.2 ∈ l ∧ let c : Command τ' := .sign ⟨h, S, msg, .inr (y.1, l)⟩
      x = .inl c ∨ ∃ i n, w.Started i n c}.encard ≤ Q.attempts }
variable (κ : Capsule K₀) (σ : Slots)
/-- An adversary makes the moves of `closed`, reads the public side of the exchange and hands ciphertexts to parties. -/
abbrev Player (X α : Type) := Beside (closed Q T L n) T.suite (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) α
variable {Q T L n κ σ}
def up : (x : Move (Real (closed Q T L n) T.suite)) → Prog (Move (Real (heard Q T L n) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def logged (win : Goal (heard Q T L n).onBoard α) : LogGoal (heard Q T L n) α :=
  onLog win (fun _ => ((.init, fun _ => none), ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
def upward (A : Player Q T L n κ σ X α) : Beside (heard Q T L n) T.suite (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) α := fun w => (A w).via fun
  | .inl x => (up x).via fun y => .ask (.inl y) .ret
  | .inr y => .ask (.inr y) .ret
/-- The real game with the exchange and all streams of honest pairs left open. A stream names its input and the party that reads it. -/
abbrev named (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) := readGame (board Q T L n) C (logged win) (upward A)
/-- The same, where a stream names the side that reads it. -/
def game (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  (named win A).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
def chance (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  Crossed.chance party F₀ Ψ.prf (flat T) (game win A) (.random Oracle.law)
variable (A : Player Q T L n κ σ X (Forgery τ'))
/-- **The chance of a forgery on real messages under an active network.** -/
def forgery : ℝ := chance party F₀ Ψ ((board Q T L n).bearing.unanswered 4) A

/-! ## The solvers -/
/-- What the keys cost: faults of the KEM, and the advantages against the KEM and the PRF. -/
def keyTerms : ℝ := Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law)
variable (T) in
/-- The inputs of the hash that serve an input of a stream. -/
def Hashes (y : Hashed (Z.setup C R)) : Plain T → Prop
  | .inl (.inl x) => ∃ z, y = .inl z ∧ T.engine.Hashes z x
  | .inl (.inr (i, j, d)) => ∃ z, y = .inl z ∧ T.engine.Hashes z (.inl (.one, i, j, d, []))
  | .inr x => ∃ l ∈ (readView x.2.2.2).2.tails, y = .inr (lastInput T.digest (readView x.2.2.2).1 l)
/-- The solver against the hash. It runs the game on a random function and looks among the hashes of two inputs that clash. -/
def toHash : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes T y.1 x.1 ∧ Hashes T y.2 x.2 ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 then h.choose
    else (.inr (.inr (default, .inl (.inl .go))), .inr (.inr (default, .inl (.inl .go))))) <$>
  Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ (game ((board Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (.inl ⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash party F₀ A)
/-- The sides of keys, in the engine and in the later rounds, that belong to the side `s` of a session. -/
def early (s : Crossed.Side (plan T)) : EngineWire.Apart.Cut (Z.setup C R) :=
  fun i h => ∃ k ∈ (keys T).root (.inl h), (k.1, decide (i = h.2.2)) = s
def later (s : Crossed.Side (plan T)) : Apart.Cut (τ := τ') T.suite :=
  fun i h => ∃ k ∈ (keys T).root (keyFor T h), (k.1, second T i h) = s
/-- Passes moves on, runs the ideal exchange on the drawn keys and ciphertexts `w`, and cuts a side as `Crossed.judge` does. -/
def passing (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) :
    (y : Move (Real (closed Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) →
    Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)) →
    Prog (Move (Real (heard Q T L n) T.suite) ⊕ Apart.Cut (τ := τ') T.suite) (Two Move.Reply fun _ => Unit)
      (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y ×
        Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)))
  | .inl x, U => (·, U) <$> (up x).via fun y => .ask (.inl y) .ret
  | .inr (.inl y), U => (fun r => (r.1, r.2, U.2)) <$> KeyChain.publicSide F₀ w y U.1
  | .inr (.inr (s, a, u, c)), U => if Crossed.Free party U.2 s a u then let p := Crossed.held s a u (w.2 a).1 c
      (·, U.1, update U.2 s p) <$> if ∃ q ∈ U.2 s.peer, q.both ≠ p.both then
        .ask (.inl (.oracle (.inr (.inl (.inl (early s)))))) fun _ => .ask (.inr (later s)) .ret else pure () else pure ((), U)
def alone : Apart.Cutter (heard Q T L n) T.suite (Forgery τ') := fun x => do
  Prod.fst <$> (A x).serve (passing party F₀ (← sample drawAll)) (fun _ => none, fun _ => none)
variable (Q T L n) in
abbrev Book := Log (heard Q T L n).onBoard × (ℕ → Set ℕ)
abbrev Lower (Q : Caps) (T : Tools (Z.setup C R)) := Prog ((EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine) ⊕
  EngineWire.Apart.Cut (Z.setup C R)) (Two (EngineWire.Asking _ T.engine) fun _ => Unit)
def below (x : Move (lists Q)) : Lower Q T (Option x.Reply) := .ask (.inl (.inl (.base (.inl x)))) .ret
/-- Passes each move and each cut on, keeps the log and answers where a party refuses. -/
def lowering (s : Crs (Z.setup C R)) : (x : Move (heard Q T L n).onBoard) → Book Q T L n → Lower Q T (x.Reply × Book Q T L n)
  | .oracle (.inl z), w => (fun r => (r.getD (Oracle.law z).support_nonempty.some, w)) <$> below (.oracle z)
  | .oracle (.inr (.inl (.inl p))), w => .ask (.inr p) fun r => .ret (r, w)
  | .oracle (.inr (.inl (.inr _))), w => pure (False, w)
  | .oracle (.inr (.inr _)), w => pure (((default, 0), 0), w)
  | .corrupt _, w => pure (none, w)
  | .step i k x, w => if ¬ w.1.Corrupt i ∧ (board Q T L n).allows w.1 i k x ∧ (x.isLeft → ∀ t, ¬ w.1.Started i k t) then
      let quiet := (some (none, []), w.1.add (.step i k x none []), w.2)
      if x.isRight ∧ k ∉ w.2 i then pure quiet else (fun r => r.join.elim quiet fun y =>
        (some y, w.1.add (.step i k x y.1 y.2), update w.2 i (insert k (w.2 i)))) <$> below (.step i k x)
    else pure (none, w)
  | .ideal c (.inr y), w => (fun r => (r.join, w)) <$> below (.ideal c (.inr y))
  | .ideal c (.inl y), w => if ∀ i ∈ c, w.1.Corrupt i then match y with
      | .fetch .. => pure (some none, w) | .live .. => pure (some False, w) | .crs => pure (some s, w)
      | .engine y => if isBase Q T.engine y then pure (some none, w) else .ask (.inl y) fun r => .ret (some (some r), w)
    else pure (none, w)
/-- The adversary against the engine's network with cut sides, which simulates the channels of the later rounds. -/
def lower : EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ') := fun i => Prod.fst <$>
  (Apart.simulator 2 (alone party F₀ A) ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The adversary against the network with no cuts, and the one against the scheme with lists over ideal preprocessing. -/
def plainly : EngineWire.Asker (rest Q Z C R).face T.engine (Forgery τ') := EngineWire.Apart.guarded T.wider (lower party F₀ A)
def reduce : Adversary (lists Q) (Forgery τ') := translate Q (Z := Z) (C := C) (R := R)
  ((Engine.Shared.simulator (F := (rest Q Z C R).face) (naming L (Z.setup C R)) (rules n)).run (compileParts L (plainly party F₀ A)))
/-- The bound, if `x` bounds the chance in the scheme's game, for `s` steps, `m` messages and `q` calls of `G` in the engine. -/
def total (s m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainly party F₀ A)
  Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + x) +
    EngineWire.guesses T.engine m q + 1 / 2 ^ 128 + (s + 256 * m) / 2 ^ 256 + collisions party F₀ A + keyTerms party F₀ Ψ A
/-- The advantages against the engine's LWE problems alone. -/
def lattices : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainly party F₀ A)
  (Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B - n * 2 ^ (-135 : ℝ))

/-! ## Claims -/
def Want.isMessage : Want Q T.engine → Bool | .engine (.inl (.begin ..)) | .engine (.inl (.reply ..)) | .engine (.inl (.pass ..)) => true | _ => false
def isWhole : Want Q T.engine → Bool | .engine (.inl (.G (.toss ..))) | .engine (.inl (.G (.crs _))) => true | _ => false
def isSmall : Want Q T.engine → Bool | .engine (.inr _) | .engine (.inl (.G (.commit ..))) => true | _ => false
/-- The adversary makes `k` calls of the oracles, `s` steps, `2^190` calls of the hash of commitments in the later rounds, in the engine `m` messages,
`w` calls of `G` for a whole value and `p` small ones, and `d` ciphertexts that the holder of one KEM key decapsulates, at most. -/
structure Bounded (A : Player Q T L n κ σ X α) (k s m w p d : ℕ) : Prop where
  oracles : ∀ x, (A x).Calls (Sum.elim Move.isOracle fun _ => false) k
  steps : ∀ x, (A x).Calls (· matches .inl (.step ..)) s
  hashes : ∀ x, (A x).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) (2 ^ 190)
  messages : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ') (fun _ => false) false Want.isMessage) fun _ => false) m
  whole : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ') (fun _ => false) false isWhole) fun _ => false) w
  parts : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ') (fun _ => false) false isSmall) fun _ => false) p
  opens : ∀ j x, (A x).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d
  caps : s ≤ 2 ^ 72 ∧ m ≤ R
abbrev Always (p : ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (K₀ X : Type)
    (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin Z.n)
    (_ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (_ : Storing T) (_ : Player Q T L n κ σ X (Forgery τ')),
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Q Z C R T L n K₀ X κ σ [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ A k s m w q d, Bounded A k s m w q d →
    p Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q d

/-- **A forger under an active network is a forger against the scheme with lists**, but for the terms of the keys, one term for the hash, the
engine's terms and the guesses. -/
def ToScheme : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A _ s m w p _ => Z.Ok C → Injective party →
  forgery party F₀ Ψ A ≤ total party F₀ Ψ A s m (w + p) (Lists.Refused.forgery' Q C (reduce party F₀ A))
/-- **Calls of the reduction**, and the whole values that a solver draws behind the compiler. -/
def Counted : Prop := Always fun Q Z C R _ L _ _ _ _ _ _ _ _ party F₀ _ A k s m w _ _ =>
  (∀ i, Law.Calls Move.isOracle (reduce party F₀ A i) k) ∧ Sends Move.isOracle (reduce party F₀ A) (5 * s + 2 * m) ∧
  ∀ x : (rest Q Z C R).face.I × Crs (naming L (Z.setup C R)).N,
    let p := (EngineWire.wiredParts L (plainly party F₀ A) (x.1, (naming L _).str x.2 ⟨.make L.first⟩)).serve
      (EngineWire.compilingParts L x.2) (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
    compileParts L (plainly party F₀ A) x = EngineWire.parted (Prod.fst <$> p) ∧
      p.Calls (· matches .inr (.whole _)) (w + 2 * m) ∧ p.Calls (· matches .inl (.coin ..)) m
/-- **Calls of the solvers for the KEM, the PRF and the hash.** They run the real game, in which a step calls the oracles 39 times for each of
32 attempts, the last test 5 times, and a step or a message in the engine reads 1,280 streams, at most. -/
def Solvers : Prop := Always fun Q _ _ _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ d =>
  Crossed.Counted party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) (k + 1248 * s + 5) (1280 * (s + m)) d ∧
  (toHash party F₀ A).Calls (fun _ => true) (k + 1248 * s + 5)
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def Secure : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s m w p _ => ∀ α, Z.Ok C → Injective party → Q.names = 1 →
  IdealSigner.Range Q.signer α → let M := 5 * s + 2 * m; k + M + 558 * (64 * M) ≤ 2 ^ 256 →
  let D := reduction Q C (unlist C (reduce party F₀ A))
  let bound (signer : ℝ) := total party F₀ Ψ A s m (w + p) (signer + Q.extra (k + M) (64 * M))
  forgery party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed (k + M) (64 * M) / 2 ^ 512))
/-- **In numbers**, at the caps and premises of `Active.Level.Figure`: `2^190` calls, `2^60` listed attempts and `2^38` encapsulations. Here `ε` bounds each
advantage against the KEM, and `ε'` each advantage against the PRF under one key, of solvers with the calls of `Solvers`. -/
def Figure : Prop := Always fun Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ ε ε', Z.Ok C → Injective party →
  AtCaps Q Z L n 0 m w p → k ≤ 2 ^ 190 → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ε ε' →
  let D := reduction Q C (unlist C (reduce party F₀ A))
  let rest := 2 ^ 38 * (ε + 3 * ε') + lattices party F₀ A + collisions party F₀ A + 1 / 2 ^ 68
  let ν := naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
open Moulin.Engine (learning Q0) in
open Engine.Shared in
/-- **The engine's terms in one number.** If each solver against the engine's LWE problems gains `δ` at most, they cost `1.0003 · 2^93 δ`. -/
def Lattices : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀]
  [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀
  (A : Player Q T L n κ σ X (Forgery τ')) (δ : ℝ), L.tries ≤ 2 ^ 22 → n ≤ 2 ^ 62 + 2 ^ 55 →
  let ν := naming L (Z.setup C R); let ρ := rules n; let K := drawn Q Z C R; let B := compileParts L (plainly party F₀ A)
  (∀ r, learning 16 Q0 6 6 ((forTrapdoor ν ρ K r).run B) ≤ δ) →
  (∀ i back, learning 1 Engine.Q 1 3 ((solving ν ρ K i back (forCk ν)).run B) ≤ δ ∧
    (∀ x, learning 16 Q0 6 38 ((solving ν ρ K i back (forRk ν x)).run B) ≤ δ) ∧
    learning 1 Engine.Q 1 1 ((solving ν ρ K i back (forUk ν)).run B) ≤ δ ∧ learning 1 Engine.Q 1 177 ((solving ν ρ K i back (forSk ν)).run B) ≤ δ) →
  lattices party F₀ A ≤ 1.0003 * 2 ^ 93 * δ
variable (T) in
/-- The side `b` of the key that serves `x` is that of the membership `i`. -/
def Owns (i : Option (Fin Z.n)) (b : Bool) (x : Plain T) : Prop := ∀ k ∈ (plan T).root x, i = some (Crossed.Side.owner (k.1, b))
/-- **Each stream is read under the key of its reader**, in the engine's rounds and in the later rounds. -/
def OwnSide : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  (A : Player Q T L n κ σ X (Forgery τ')), (named ((board Q T L n).bearing.unanswered 4) A).Calls (fun
    | .inl (.inl (.inr (.inr (i, x)))) => decide ¬ Owns T i (i = some x.handle.2.2) (.inl x)
    | .inr (i, h, x) => decide ¬ Owns T (i.bind (seat (C := C) (R := R) h.1.2)) (second T i h) (.inr x)
    | _ => false) 0
/-- **Views are read one to one.** Two views have different names or parts, and the inputs of the hash in the later rounds have an
injective encoding in bytes, so the term for collisions can be small. -/
def Encodes : Prop := Injective readView ∧ ∃ code : Name ⊕ Octets 64 × Part → Bytes, Injective code
end MoulinUnaided.Requests
