import Block.Active.Statement.Lower
import Block.Active.Statement.EngineApart
import Block.Statement.Wire
import MoulinUnaided.Statement.Crossed
import Common.Channels.Statement.Apart
/-! # Blocks on the engine with real messages, exchanged keys and an active network

The game of `MoulinUnaided/Statement/Active` for Moulin in blocks. The engine of `Block/Engine` runs the programs of `Block/Joined` on real
messages: hash commitments to the pieces of each toss, echoes with tags, dealt points under Encrypt, matrices from seeds and the pad of the key
step. The public signs of a block are read from `G` at the total of toss 1. The later rounds run on padded messages, tags and commitments. Each
party makes its key for each pair from two encapsulations, which the network may change or cross. The win is that of `Model.bearing`, which no
command to reshare voids. The definitions restate those of `JoinedWhole`, `OneKey`, `MadeKeys` and `Active` for this scheme.

*Limits.* All that the headers of `MoulinUnaided/Statement/Active` and `MoulinUnaided/Refused/Active` list: a classical adversary, static corruption,
committees on a list that is fixed ahead with fewer than `T` corrupt parties each, one key from one try of key generation past the engine's final check, one attempt to a request, a message signed from round 1.
Each membership has one KEM key, whose encapsulations are laid out and capped ahead, and a run counts as lost if a party reads under a key that it has not
made (`Block/Active/Keyed` removes this clause). The engine's openings are bare.
All blocks take one parameter set, on the large ring at 164 bits, with no carries and no centred row. The limits in the headers of
`Block/Statement/Scheme`, `Block/Statement/Wire`, `Block/Engine/Statement` and `Block/Joined/Statement/Joined` on formats, copies and caps hold too.
*Ideal:* nonces, coins, the constants of the reference string, the passing of seeds, the pads of nonces and of the shares of `s₁`, and the store
of the engine's outputs.
*Rules for blocks,* which are devices of the game and no code of a party. A block is named by the number of the run of `i₀`, where the
specification hashes task and nonces, so its later digests do not take in the engine's digest. It enters only if some honest party that stores a
share took it up under this number, before the first reply to that run, be it refused. One command suffices for a block, where each signer tests
its share in the specification. The cap on blocks counts these commands, where the specification counts blocks that open toss 1. Other blocks may
run and toss, and their outputs are dropped. A session whose number is taken is dropped too, so the numbers of key sessions should lie above those of runs.
The claims take the rules as premises on the adversary (`Bounded`), and `Refusals` shows that refusals meet them for each adversary. `Block/Active/Free`
shows for the plain win that the command costs a forger nothing. `proofs/block-sessions-names.md` shows on paper that the bounds hold without the naming by
the run, at twice the moves. -/
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinTracked.Signer (Loss bound toLattices toForgery)
variable [p : Params]

/-! ## One PRF and one hash -/
section
variable (G : Engine.Setup)
/-- The inputs of the PRF in the engine's rounds (tags, ciphertexts and the pad) and in the later rounds. -/
abbrev Early := EngineWire.Input G Piece Piece ⊕ EngineWire.PadInput G
abbrev Late := Label (Octets 64) Bits (Octets 64) × ℕ × ℕ × Octets 64
/-- A stream, of which each label reads its own part. -/
abbrev Stream := ((Octets 32 × Engine.Dealt) × EngineWire.Pad) × Val × F × Octets 32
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
def Tools.later : Functions := ⟨fun y => T.bytes (T.hash (.inr y)), fun k x => (T.prf k (.inr x)).2⟩
/-- The channels of the later rounds. A key name is the number and the task of the session. -/
@[reducible] def Tools.suite : Suite rounds := { Block.Wire.suite T.later with KN := ℕ × Task, keyOf p := (p.sid, p.task) }
end
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}
/-- The membership in which party `i` acts: in the committee that computes, or in the one that receives if it is not in `S`. -/
def seat (t : Task) (i : ℕ) : Option (Fin Z.n) := Z.member ((Z.setup C R).on (match t with
  | .keygen c => c.label | .batch _ h .. => h.com.label | .reshare _ h S c => if i ∈ S then h.com.label else c.label)) i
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
@[reducible] def sessions : MoulinUnaided.KeyChain.Plan where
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
  (prf : Octets 32 → (Early (Z.setup C R) ⊕ Late) ⊕ (sessions T).Lab → Stream × Octets 32) (agrees : ∀ k x, (prf k (.inl x)).1 = T.prf k x)
instance : Inhabited Stream := ⟨(((default, 0), 0), 0, 0, default)⟩

/-! ## The protocol -/
/-- What the engine has handed over, with the sessions that were taken up, and the tosses. -/
abbrev Store (Z : Members) (C : Finset ℕ) (R : ℕ) := (Prep × Lives) × Tossed (Z.setup C R)
/-- What the engine's runs ask of the world around them: tosses, draws, and the hand-over of outputs. -/
def around (Z : Members) (C : Finset ℕ) (R : ℕ) : (x : Top (face Q Z C R)) → Store Z C R → Prog Oracle Oracle.Answer (x.Reply _ × Store Z C R)
  | .base (.inr (none, .toss ρ v)), w => if w.2.length < R then
      (fun g => (some g, w.1, (ρ, v, g) :: w.2)) <$> sample (unif Engine.Coin) else pure (none, w)
  | .draw exact l, w => (·, w) <$> sample (l.pmf exact)
  | .enter v e, w => let y := named v e.t; let t := taskOf y.key (coinOf e.told) e.t; let b := w.1.1
    if Taken b v e.t then
      if Takes Q false C b y.sid t then (fun f => (some (), ({ enrol Q false C b y.sid t with drawn := update b.drawn y.sid (some f) },
        update w.1.2 y.sid (Live e.t (opened e.told))), w.2)) <$> sample (handed y (Engine.honestPart e))
      else pure (some (), w)
    else pure (some (), w)
  | .base (.inl (.oracle z)), w => (·, w) <$> call z
  | .base (.inl (.step ..)), w | .base (.inl (.corrupt _)), w | .base (.inl (.ideal ..)), w
  | .base (.inr (some _, .toss ..)), w | .base (.inr (_, .final ..)), w => pure (none, w)
section
variable (Γ : EngineWire.Suite (Z.setup C R))
/-- The moves in the engine's network. -/
abbrev Asked := EngineWire.Move (face Q Z C R) Γ ⊕ EngineWire.Small Γ
/-- A party fetches its outputs, takes up a block and asks whether an attempt is live. The adversary reads the constants and moves in the engine. -/
inductive Want | fetch (sid : ℕ) (t : Task) (new : Bool) | live (sid : ℕ) (a : Slot) | crs | engine (y : Asked Q Γ) | join (sid : ℕ)
abbrev Want.Ans : Want Q Γ → Type
  | .fetch .. => Option Fetched | .live .. => Prop | .crs => Crs (Z.setup C R) | .engine y => Option (EngineWire.Asking _ Γ y) | .join _ => Unit
/-- The calls of the scheme's steps. No step names a session or asks for a coin. -/
def pass : (y : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → Prog ((Oracle ⊕ Want Q Γ) ⊕ Act rounds Val F)
    (Two (Two Oracle.Answer (Want.Ans Q Γ)) (Act.Ans rounds)) (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inr y) .ret
  | .inl (.inr (.fetch sid t new)) => .ask (.inl (.inr (.fetch sid t new))) .ret | .inl (.inr (.name ..)) => pure ()
  | .inl (.inr (.join sid)) => .ask (.inl (.inr (.join sid))) .ret | .inl (.inr (.coin _)) => pure none
def isBase : Asked Q Γ → Bool | .inl (.base _) => true | _ => false
end
/-- The attempt that a command asks for. -/
def asked : Command τ ⊕ In → Option (ℕ × Slot) | .inl (.sign ⟨_, _, _, .attempt sid a⟩) => some (sid, a) | _ => none
/-- A step of a party, which keeps the runs that it started and refuses a void attempt. -/
def stepping (Γ : EngineWire.Suite (Z.setup C R)) (i k : ℕ) (x : Command τ ⊕ In) (m : Machine × Set ℕ) :
    Prog ((Oracle ⊕ Want Q Γ) ⊕ Act rounds Val F) (Two (Two Oracle.Answer (Want.Ans Q Γ)) (Act.Ans rounds))
      ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × Machine × Set ℕ) :=
  if x.isRight ∧ k ∉ m.2 then pure ((none, []), m) else do
    if ← (asked x).elim (pure True) fun y => .ask (.inl (.inr (.live y.1 y.2))) .ret then
      (fun r => (r.1, r.2, insert k m.2)) <$> (m.1.step i k x).via (pass Q Γ)
    else pure ((none, []), m)

/-! ## Inputs, keys and sides -/
/-- The inputs of streams before the hash, in the engine's rounds and in the later rounds. -/
abbrev Plain := EngineWire.Plain (Z.setup C R) ⊕ T.suite.Input
def pairKey : Plain T → PairKey T | .inl x => .inl x.handle | .inr x => keyFor T (T.suite.handle x.2.1 x.2.2.1 x)
def flat : Plain T → Early (Z.setup C R) ⊕ Late := Sum.map T.engine.flat T.suite.hashed
/-- Sessions, origins and labels are those of `sessions`, and an input names its session through its key. -/
@[reducible] def plan : MoulinUnaided.KeyChain.Plan := { sessions T with H := Plain T, root := (sessions T).root ∘ pairKey T }
/-- Party `i` acts in the greater membership of the pair. -/
def second (i : Option ℕ) (h : T.suite.Handle) : Bool :=
  (keyFor T h).elim (fun k => i.bind (seat (C := C) (R := R) h.1.2) = some k.2.2) fun _ => false

/-! ## The game -/
/-- The oracles, two calls that no party makes (the solvers cut sides in the engine, and the proof asks whether a cut came late), and the engine's streams. -/
abbrev Ora (G : Engine.Setup) := Oracle ⊕ (EngineWire.Apart.Cut G ⊕ Unit) ⊕ Read G
abbrev Ora.Ans (G : Engine.Setup) : Ora G → Type :=
  Two Oracle.Answer (Two (Two (fun _ => Unit) fun _ => Prop) fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad)
def inner {G : Engine.Setup} {β : Type} (p : Prog Oracle Oracle.Answer β) : Prog (Ora G) (Ora.Ans G) β := p.via fun z => .ask (.inl z) .ret
def onStore : (x : Top (face Q Z C R) ⊕ Read (Z.setup C R)) → Store Z C R → Prog (Ora (Z.setup C R)) (Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × Store Z C R)
  | .inl x, w => inner (around Q Z C R x w)
  | .inr y, w => .ask (.inr (.inr y)) fun r => .ret (r, w)
/-- The protocol on the network whose streams name their reader. -/
@[reducible] def heard : Protocol τ (Ora (Z.setup C R)) (Ora.Ans _) rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => (.init, ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x _ m := (stepping Q T.engine i k x m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .join sid, z => pure ((), z.1, (if ∃ i ∈ c, ¬ bad i then z.2.1.1.join sid else z.2.1.1, z.2.1.2), z.2.2)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.Named.lines T.wider (rules n) L z.1.1 y z.1.2).serve (onStore Q) z.2
  verify p k m s := inner ((protocol Q).verify p k m s)
def board : Model (heard Q T L n).onBoard := capped _ Q
variable (κ : Capsule K₀) (σ : Slots)
/-- The same protocol on the oracles alone. Only the types of its moves are read, so that no move of the adversary reads a stream. -/
@[reducible] def closed (_ : Limits) (_ : ℕ) : Protocol τ Oracle Oracle.Answer rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := Unit
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := pure ((), fun _ => (.init, ∅), ())
  card _ i := i
  coins := .pure ()
  step i k x _ m := stepping Q T.engine i k x m
  ideal _ _ | .fetch .., z | .engine _, z => pure (none, z) | .live .., z => pure (False, z) | .crs, z => pure (⟨0, 0, 0, 0, 0, 0, 0⟩, z)
            | .join _, z => pure ((), z)
  verify := (protocol Q).verify
/-- An adversary makes the moves of this protocol on real messages, reads the public side of the exchange and hands ciphertexts to parties. -/
abbrev Player (X α : Type) := Beside (closed Q T L n) T.suite (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) α
variable {Q T L n κ σ}
def up : (x : Move (Real (closed Q T L n) T.suite)) → Prog (Move (Real (heard Q T L n) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def logged (win : Goal (heard Q T L n).onBoard α) : LogGoal (heard Q T L n) α :=
  onLog win (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
def upward (A : Player Q T L n κ σ X α) : Beside (heard Q T L n) T.suite (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) α := fun w => (A w).via fun
  | .inl x => (up x).via fun y => .ask (.inl y) .ret
  | .inr y => .ask (.inr y) .ret
/-- The real game with the exchange and all streams of honest pairs left open. A stream names its input and the party that reads it. -/
abbrev readers (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) := readGame (board Q T L n) C (logged win) (upward A)
/-- The same, where a stream names the side that reads it. -/
def game (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    MoulinUnaided.Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  (readers win A).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
def chance (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  MoulinUnaided.Crossed.chance party F₀ Ψ.prf (flat T) (game win A) (.random Oracle.law)
variable (A : Player Q T L n κ σ X (Forgery τ))
/-- **The chance of a forgery on real messages under an active network.** -/
def forgery : ℝ := chance party F₀ Ψ ((board Q T L n).bearing.unanswered 4) A

/-! ## The solvers -/
/-- What the keys cost: faults of the KEM, and the advantages against the KEM and the PRF. -/
def keyTerms : ℝ := MoulinUnaided.Crossed.faults κ σ + MoulinUnaided.Crossed.terms party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law)
variable (T) in
/-- The inputs of the hash that serve an input of a stream. -/
def Hashes (y : Hashed (Z.setup C R)) : Plain T → Prop
  | .inl (.inl x) => ∃ z, y = .inl z ∧ T.engine.Hashes z x
  | .inl (.inr (i, j, d)) => ∃ z, y = .inl z ∧ T.engine.Hashes z (.inl (.one, i, j, d, []))
  | .inr x => ∃ l ∈ (readView x.2.2.2).2.tails, y = .inr (lastInput T.later.hash (readView x.2.2.2).1 l)
/-- The solver against the hash. It runs the game on a random function and looks among the hashes of two inputs that clash. -/
def toHash : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes T y.1 x.1 ∧ Hashes T y.2 x.2 ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 then h.choose
    else (.inr (.inr (default, .inl .go)), .inr (.inr (default, .inl .go)))) <$>
  MoulinUnaided.Crossed.toClash (flat T) (MoulinUnaided.Crossed.apart (MoulinUnaided.Crossed.judged party F₀ (game ((board Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash party F₀ A)
/-- The sides of keys, in the engine and in the later rounds, that belong to the side `s` of a session. -/
def early (s : MoulinUnaided.Crossed.Side (plan T)) : EngineWire.Apart.Cut (Z.setup C R) :=
  fun i h => ∃ k ∈ (sessions T).root (.inl h), (k.1, decide (i = h.2.2)) = s
def later (s : MoulinUnaided.Crossed.Side (plan T)) : Apart.Cut (τ := τ) T.suite :=
  fun i h => ∃ k ∈ (sessions T).root (keyFor T h), (k.1, second T i h) = s
/-- Passes moves on, runs the ideal exchange on the drawn keys and ciphertexts `w`, and cuts a side as `MoulinUnaided.Crossed.judge` does. -/
def passing (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) :
    (y : Move (Real (closed Q T L n) T.suite) ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X) →
    Origins κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) (Octets 32) × (MoulinUnaided.Crossed.Side (plan T) → Option (MoulinUnaided.Crossed.Held κ σ)) →
    Prog (Move (Real (heard Q T L n) T.suite) ⊕ Apart.Cut (τ := τ) T.suite) (Two Move.Reply fun _ => Unit)
      (Two Move.Reply (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y ×
        Origins κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) (Octets 32) × (MoulinUnaided.Crossed.Side (plan T) → Option (MoulinUnaided.Crossed.Held κ σ)))
  | .inl x, U => (·, U) <$> (up x).via fun y => .ask (.inl y) .ret
  | .inr (.inl y), U => (fun r => (r.1, r.2, U.2)) <$> MoulinUnaided.KeyChain.publicSide F₀ w y U.1
  | .inr (.inr (s, a, u, c)), U => if MoulinUnaided.Crossed.Free party U.2 s a u then let p := MoulinUnaided.Crossed.held s a u (w.2 a).1 c
      (·, U.1, update U.2 s p) <$> if ∃ q ∈ U.2 s.peer, q.both ≠ p.both then
        .ask (.inl (.oracle (.inr (.inl (.inl (early s)))))) fun _ => .ask (.inr (later s)) .ret else pure () else pure ((), U)
def alone : Apart.Cutter (heard Q T L n) T.suite (Forgery τ) := fun x => do
  Prod.fst <$> (A x).serve (passing party F₀ (← sample drawAll)) (fun _ => none, fun _ => none)
variable (Q T L n) in
abbrev Book := Log (heard Q T L n).onBoard × (ℕ → Set ℕ)
abbrev Lower (Q : Caps) (T : Tools (Z.setup C R)) := Prog ((EngineWire.Move (face Q Z C R) T.engine ⊕ EngineWire.Small T.engine) ⊕
  EngineWire.Apart.Cut (Z.setup C R)) (Two (EngineWire.Asking _ T.engine) fun _ => Unit)
def below (x : Move (scheme Q)) : Lower Q T (Option x.Reply) := .ask (.inl (.inl (.base (.inl x)))) .ret
/-- Passes each move and cut on, keeps the log and answers where a party refuses. -/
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
      | .fetch .. => pure (some none, w) | .live .. => pure (some False, w) | .crs => pure (some s, w) | .join _ => pure (some (), w)
      | .engine y => if isBase Q T.engine y then pure (some none, w) else .ask (.inl y) fun r => .ret (some (some r), w)
    else pure (none, w)
/-- The adversary against the engine's network with cut sides, which simulates the channels of the later rounds. -/
def lower : EngineWire.Apart.Cutter (face Q Z C R) T.engine (Forgery τ) := fun i => Prod.fst <$>
  (Apart.simulator 2 (alone party F₀ A) ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The adversary against the network with no cuts, and the one against the scheme over ideal preprocessing. -/
def plainly : EngineWire.Asker (face Q Z C R) T.engine (Forgery τ) := EngineWire.Apart.guarded T.wider (lower party F₀ A)
def reduced : Adversary (scheme Q) (Forgery τ) := Active.reduce n (compileParts L (plainly party F₀ A))
/-- The bound, if `x` bounds the chance in the scheme's game, for `s` steps, `h` calls of the hash of commitments, `m` messages and `q` calls of `G` in the engine. -/
def total (s h m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainly party F₀ A)
  Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + x) +
    EngineWire.guesses T.engine m q + guesses (τ := τ) T.suite s h 2 + (s + 256 * m) / 2 ^ 256 + collisions party F₀ A + keyTerms party F₀ Ψ A

/-! ## Claims -/
def Want.isMessage {Γ : EngineWire.Suite (Z.setup C R)} : Want Q Γ → Bool
  | .engine (.inl (.begin ..)) | .engine (.inl (.reply ..)) | .engine (.inl (.pass ..)) => true | _ => false
def isWhole : Want Q T.engine → Bool | .engine (.inl (.G (.toss ..))) | .engine (.inl (.G (.crs _))) => true | _ => false
def isSmall : Want Q T.engine → Bool | .engine (.inr _) | .engine (.inl (.G (.commit ..))) => true | _ => false
/-- The marks of `Orderly` on the adversary's moves: the command to take up a block, a reply in the engine, and a last echo under a false number. -/
def onWire : Move (Real (closed Q T L n) T.suite) ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X → Mark
  | .inl (.step _ _ (.inl (.other (.coin c _)))) => .join c
  | .inl (.ideal _ (.inl (.engine (.inl (.reply c ..))))) => .reply c
  | .inl (.ideal _ (.inl (.engine (.inl (.pass c v _))))) => if v.1 = c then .other else .bad
  | _ => .other
/-- The adversary makes `k` calls of the oracles, `s` steps, `h` calls of the hash of commitments in the later rounds, and in the engine `m` messages,
`w` calls of `G` for a whole value and `p` small ones, at most. It makes the holder of one KEM key decapsulate `d` ciphertexts and gives
`Q.blocks` commands to take up a block at most, and it keeps the order of moves. -/
structure Bounded (A : Player Q T L n κ σ X α) (k s h m w p d : ℕ) : Prop where
  oracles : ∀ x, (A x).Calls (Sum.elim Move.isOracle fun _ => false) k
  steps : ∀ x, (A x).Calls (· matches .inl (.step ..)) s
  hashes : ∀ x, (A x).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) h
  messages : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false Want.isMessage) fun _ => false) m
  whole : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isWhole) fun _ => false) w
  parts : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isSmall) fun _ => false) p
  opens : ∀ j x, (A x).Calls (Sum.elim (fun _ => false) (MoulinUnaided.Crossed.Asks.opens j)) d
  blocks : ∀ x, (A x).Calls (fun y => (onWire y).isJoin) Q.blocks
  order : ∀ x, Orderly onWire (A x) ∅
  cap : m ≤ R
abbrev Always (P : ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (K₀ X : Type)
    (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin Z.n)
    (_ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (_ : Storing T) (_ : Player Q T L n κ σ X (Forgery τ)),
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Q Z C R T L n K₀ X κ σ [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ A k s h m w q d, Bounded A k s h m w q d →
    P Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s h m w q d

/-- **A forger under an active network is a forger against the scheme**, but for the terms of the keys, one term for the hash, the
engine's terms and the guesses. -/
def ToScheme : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A _ s h m w q _ => Z.Ok C → Injective party →
  forgery party F₀ Ψ A ≤ total party F₀ Ψ A s h m (w + q) (Block.Refused.forgery Q C (reduced party F₀ A))
/-- **Calls of the reduction.** It passes each call of an oracle on once. Calls of `G` make no move. -/
def Counted : Prop := Always fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ party F₀ _ A k s _ m _ _ _ =>
  (∀ i, Law.Calls Move.isOracle (reduced party F₀ A i) k) ∧ Sends Move.isOracle (reduced party F₀ A) (5 * s + 2 * m)
/-- **Whole values.** Behind the compiler a solver reads a whole toss or all matrices of a seed `w + 2 m` times at most, and it draws both afresh at
`m` late openings at most. -/
def Draws : Prop := Always fun Q Z C R _ L _ _ _ _ _ _ _ _ party F₀ _ A _ _ _ m w _ _ => ∀ x : (face Q Z C R).I × Crs (naming L (Z.setup C R)).N,
  let y := (EngineWire.wiredParts L (plainly party F₀ A) (x.1, (naming L _).str x.2 ⟨.make L.first⟩)).serve
    (EngineWire.compilingParts L x.2) (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  compileParts L (plainly party F₀ A) x = EngineWire.parted (Prod.fst <$> y) ∧
    y.Calls (· matches .inr (.whole _)) (w + 2 * m) ∧ y.Calls (· matches .inl (.coin ..)) m
/-- **Calls of the solvers for the KEM, the PRF and the hash.** They run the real game, in which a step calls the oracles 39 times, the last
test 5 times, and a step or a message in the engine reads 1,280 streams, at most. A solver against the KEM asks for `d` decapsulations. -/
def Solvers : Prop := Always fun Q _ _ _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s _ m _ _ d =>
  MoulinUnaided.Crossed.Counted party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) (k + 39 * s + 5) (1280 * (s + m)) d ∧
  (toHash party F₀ A).Calls (fun _ => true) (k + 39 * s + 5)
omit p in
/-- **The later rounds use the engine's keys.** In a block, or in the session that a number names, two honest computing parties, or one of them and an
honest receiver outside `S`, read their later streams under the key of their tags and ciphertexts in the engine. -/
def SameKey : Prop := ∀ [Params] (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) sid key coin (s : EngineWire.Name (Z.setup C R)) i j,
  Z.Ok C → (s.1.kind matches .batch .. ∨ s = T.name sid) → s.1.Ok → i ∈ s.1.old → (j ∈ s.1.old ∨ j ∈ s.1.new ∧ Z.card j ∉ s.1.old.image Z.card) →
  keyFor T ((sid, taskOf key coin s.1), min (Z.card i) (Z.card j), max (Z.card i) (Z.card j)) = .inl (EngineWire.keyOf s i j, min i j, max i j)
variable (T) in
/-- The side `b` of the key that serves `x` is that of the membership `i`. -/
def Owns (i : Option (Fin Z.n)) (b : Bool) (x : Plain T) : Prop := ∀ k ∈ (plan T).root x, i = some (MoulinUnaided.Crossed.Side.owner (k.1, b))
omit p in
/-- **Each stream is read under the key of its reader**, in the engine's rounds and in the later rounds, for all tasks. -/
def OwnSide : Prop := ∀ [Params] Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  (A : Player Q T L n κ σ X (Forgery τ)), (readers ((board Q T L n).bearing.unanswered 4) A).Calls (fun
    | .inl (.inl (.inr (.inr (i, x)))) => decide ¬ Owns T i (i = some x.handle.2.2) (.inl x)
    | .inr (i, h, x) => decide ¬ Owns T (i.bind (seat (C := C) (R := R) h.1.2)) (second T i h) (.inr x)
    | _ => false) 0

/-! ## The rules as refusals -/
/-- The network drops a command to take up a block after a reply to its run or past the cap, and it writes the number of the run into the entry. -/
def ruling : (y : Move (Real (closed Q T L n) T.suite) ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X) → Set ℕ × ℕ →
    Prog (Move (Real (closed Q T L n) T.suite) ⊕ MoulinUnaided.Crossed.Asks (plan T) κ σ X) (Two Move.Reply (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32)))
      (Two Move.Reply (MoulinUnaided.Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y × Set ℕ × ℕ)
  | .inl (.step i k (.inl (.other (.coin c old)))), u => if c ∉ u.1 ∧ u.2 < Q.blocks then
      .ask (.inl (.step i k (.inl (.other (.coin c old))))) fun r => .ret (r, u.1, u.2 + 1) else pure (none, u)
  | .inl (.ideal e (.inl (.engine (.inl (.reply c r h x t))))), u =>
      .ask (.inl (.ideal e (.inl (.engine (.inl (.reply c r h x t)))))) fun y => .ret (y, insert c u.1, u.2)
  | .inl (.ideal e (.inl (.engine (.inl (.pass c v t))))), u => .ask (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) fun y => .ret (y, u)
  | y, u => .ask y fun r => .ret (r, u)
def ruled (A : Player Q T L n κ σ X α) : Player Q T L n κ σ X α := fun x => Prod.fst <$> (A x).serve ruling (∅, 0)
omit p in
/-- **The order of moves restricts no adversary that plays under these refusals.** It then keeps the order and the cap, and it makes the moves that a
mark counts no more often, if the mark does not read the number in an entry. -/
def Refusals : Prop := ∀ [Params] Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X α : Type) (κ : Capsule K₀) σ (A : Player Q T L n κ σ X α) x,
  Orderly onWire (ruled A x) ∅ ∧ (ruled A x).Calls (fun y => (onWire y).isJoin) Q.blocks ∧ ∀ o m,
    (∀ e c v t, o (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) = o (.inl (.ideal e (.inl (.engine (.inl (.pass c v t))))))) →
    (A x).Calls o m → (ruled A x).Calls o m

/-! ## The bound -/
/-- The claim when the cap on commands to take up a block allows `N` attempts in all and at most `2^60` attempts are requested, for the loss `l` of
the rejection theorem and the order `α`, as in `Block.Joined.Secure`. -/
def Secure (N : ℕ) (l : Loss) : Prop := Always fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s h m w q _ => ∀ α, Z.Ok C → Injective party →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Q.names = 1 → 1 < α → α ≤ 2 ^ 16 → k + 510 * (5 * s + 2 * m) ≤ 2 ^ 256 →
  let D := reduction Q C (reduced party F₀ A); let M := 5 * s + 2 * m
  let sum (signer : ℝ) := total party F₀ Ψ A s h m (w + q) (signer + Q.extra k M)
  forgery party F₀ Ψ A ≤ sum (bound l Q.resharings α (toLattices Q.signer D)) ∧
  forgery party F₀ Ψ A ≤ sum (bound l Q.resharings α (toForgery Q.signer D + hashed k M / 2 ^ 512))
omit p in
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems**, at both parameter sets. -/
def Lines : Prop := (@Secure .small (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure .small (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure .large (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure .large (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
open Moulin.Engine (learning Q0) in
open MoulinBlock.Engine.Shared in
/-- Each solver of the engine has an advantage of at most `r` on ring-LWE and `μ` on module-LWE. -/
def Hard (A : Player Q T L n κ σ X (Forgery τ)) (r μ : ℝ) : Prop :=
  let ν := naming L (Z.setup C R); let ρ := rules n; let K := drawn Q Z C R; let B := compileParts L (plainly party F₀ A)
  (∀ j, learning 16 Q0 6 6 ((forTrapdoor ν ρ K j).run B) ≤ μ) ∧ ∀ i back, (∀ x, learning 16 Q0 6 38 ((solving ν ρ K i back (forRk ν x)).run B) ≤ μ) ∧
    learning 1 Engine.Q 1 3 ((solving ν ρ K i back (forCk ν)).run B) ≤ r ∧ learning 1 Engine.Q 1 1 ((solving ν ρ K i back (forUk ν)).run B) ≤ r ∧
    learning 1 Engine.Q 1 657 ((solving ν ρ K i back (forSk ν)).run B) ≤ r
/-- The caps of `proofs/block-sessions.md`, with `2^72` steps, `2^72` messages, `2^22` starts of key generation and resharing in the engine, `2^190` calls each of the
scheme's oracles and of the hash of commitments, and `2^196` calls of `G`. A block of cSHAKE256 counts as up to 544 calls of `G`, so this cap holds `2^186.9` blocks.
A call of `G` may ask for a whole toss, which a solver then draws (`Draws`). -/
def AtCaps (Q : Caps) (L : Limits) (n k s h m q : ℕ) : Prop := Q.names = 1 ∧ Q.resharings ≤ 2 ^ 22 ∧ Q.blocks ≤ 2 ^ 52 ∧ Q.attempts ≤ 2 ^ 60 ∧
  L.tries ≤ 2 ^ 22 ∧ n ≤ 2 ^ 64 ∧ k ≤ 2 ^ 190 ∧ s ≤ 2 ^ 72 ∧ h ≤ 2 ^ 190 ∧ m ≤ 2 ^ 72 ∧ q ≤ 2 ^ 196
/-- The bound at these caps, `2^38` encapsulations and the premises of `MoulinUnaided.Active.Figure` on the KEM. Here `ε` bounds each advantage
against the KEM and `ε'` each advantage against the PRF under one key. -/
def InNumbers (c e : ℝ) : Prop := Always fun Q Z C _ T L n _ _ κ σ _ _ _ party F₀ Ψ A k s h m w q _ => ∀ ε ε' r μ, Z.Ok C → Injective party →
  AtCaps Q L n k s h m (w + q) → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → MoulinUnaided.Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  MoulinUnaided.Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ε ε' → Hard party F₀ A r μ →
  let D := reduction Q C (reduced party F₀ A)
  ∀ Y ∈ [toLattices Q.signer D + 1 / 2 ^ 4000, toForgery Q.signer D + 1 / 2 ^ 300], forgery party F₀ Ψ A ≤
    c * Y ^ e + 2 ^ 38 * (ε + 3 * ε') + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * μ + collisions party F₀ A + 0.7 / 2 ^ 66
omit p in
/-- **In numbers**, at both parameter sets. All terms that are no advantages stay below `2^-66.5`. -/
def Figure : Prop := @InNumbers .small 1.062 0.9991 ∧ @InNumbers .large 1.092 0.999
omit p in
/-- **The caps hold together and leave room for the honest schedule** at 17 signers: a key generation and `2^22 - 1` resharings with 49 encapsulations to
each of 18 honest memberships, and `2^52` blocks on one command each with a request for each attempt. By reading, a run of the engine takes at most 64
messages and 8 later steps, and a request 6 steps. `Block.Sizes.Fits` has the committees. -/
def Room : Prop := let runs := 17 * 2 ^ 52 + 50 * 2 ^ 22
  AtCaps ⟨2 ^ 22, 2 ^ 52, 2 ^ 60, 1⟩ ⟨0, 2 ^ 22⟩ (2 ^ 64) (2 ^ 190) (2 ^ 72) (2 ^ 190) (2 ^ 72) (2 ^ 196) ∧ 238 * 2 ^ 52 ≤ 2 ^ 60 ∧
  runs ≤ 2 ^ 64 ∧ 64 * runs ≤ 2 ^ 72 ∧ 2 ^ 52 + 8 * runs + 6 * 17 * (238 * 2 ^ 52) ≤ 2 ^ 72 ∧ 18 * 49 * 2 ^ 22 ≤ 2 ^ 38
end MoulinBlock.Active
