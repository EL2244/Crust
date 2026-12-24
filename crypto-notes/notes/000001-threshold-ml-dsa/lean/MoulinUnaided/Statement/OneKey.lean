import MoulinUnaided.Statement.JoinedWhole
/-! # Unaided Moulin on real messages under one key for each pair

The game of `JoinedWhole`, where the engine's rounds and the later rounds share their keys, their PRF and their hash under labels. A
pair inside the computing set of a batch or resharing uses the key of the stored share in all rounds, and any other pair uses
the key of the session. The adversary is classical, corruption is static, and all committees are fixed before the game. There is
one key generation, a request names one attempt, and a message counts as signed from round 1.

*The number of a session.* The coordinator names it at the final check, and the claims hold for each number. The later rounds read
the session's name from it by the map `name`, and their digest starts at a hash that takes it in. A number that codes the name and
the digest after the final check thus carries both keys and digest into the later rounds.

*Ideal:* a uniform key for each key name of an honest pair (`MadeKeys` makes them), nonces, coins, the constants of the reference
string, the passing of seeds, the pads of nonces and of the shares of `s₁`, and the store of the engine's outputs.
*Left out:* the pads of the engine's openings, which go bare, and the step from byte streams to values. The bounds hold for any
pad in the key step, so they do not show what this pad protects.
*Differences from the specification,* beside those that `EngineWire`, `Wire` and `Joined` list for each half. A key name holds the nonces,
so two lists of nonces give two keys. Inputs in the later rounds carry the kind of an echo or pad and not its name. A stored
share is named by the number of its session and not by the last digest, and the echo of that name is absent. The later rounds
run by party and not by membership. So a party that is old and new in a resharing uses its stored keys there, and its new run
passes on the openings of its old run, where the specification gives the two runs separate indices.

*Counts.* A call of the engine's `G` asks for a whole toss or seed, or it is small: one part, or a commitment. A part of toss 1 has two
bits, and a block of cSHAKE256 holds 544 of them, so `2^180` blocks are fewer than `2^190` parts. These calls make no move in the
scheme's game. `Draws` counts the whole values that a solver draws behind the compiler, and `Joined` gives their size. Such a solver
also draws three tosses for each run, and a matrix and a trapdoor for each name at the start. The solvers for the PRF and the
hash run the real network, whose draws no claim counts. Neither the keys in use nor running time are counted. -/
noncomputable section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Piece)
open EngineWire (Limits Handle naming compileParts drawingParts)
open JoinedWhole (Want isBase Attacker)
open IdealSigner (Oracle)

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
@[reducible] def Tools.suite : Suite rounds := { MoulinUnaided.suite T.later with KN := ℕ × Task, keyOf p := (p.sid, p.task) }
end
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α : Type}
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

/-! ## The game -/
/-- The oracles, and the engine's streams as calls. -/
abbrev Ora (G : Engine.Setup) := Oracle ⊕ Handle G × Early G
abbrev Ora.Ans (G : Engine.Setup) : Ora G → Type := Two Oracle.Answer fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad
def inner {G : Engine.Setup} {β : Type} (p : Prog Oracle Oracle.Answer β) : Prog (Ora G) (Ora.Ans G) β := p.via fun z => .ask (.inl z) .ret
def onStore : (x : Top (rest Q Z C R).face ⊕ Handle (Z.setup C R) × Early (Z.setup C R)) → Store Z C R → Prog (Ora (Z.setup C R)) (Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × Store Z C R)
  | .inl x, w => inner (around Q Z C R x w)
  | .inr y, w => .ask (.inr y) fun r => .ret (r, w)
/-- The protocol as `JoinedWhole` has it. An adversary makes the moves of this protocol. -/
abbrev closed := JoinedWhole.joined Q T.wider L n
abbrev Player (α : Type) := Adversary (Real (closed Q T L n) T.suite) α
/-- The same protocol, where the engine's streams are left open. -/
@[reducible] def opened : Protocol τ (Ora (Z.setup C R)) (Ora.Ans _) rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => (.init, ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x c m := ((closed Q T L n).step i k x c m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.lines T.wider (rules n) L z.1.1 y z.1.2).serve (onStore Q) z.2
  verify p k m s := inner ((protocol Q).verify p k m s)
def board : Model (opened Q T L n).onBoard := capped _ Q
variable {Q T L n}
/-- The same move. No move of the adversary reads a stream. -/
def up : (x : Move (Real (closed Q T L n) T.suite)) → Prog (Move (Real (opened Q T L n) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def lifted (A : Player Q T L n α) : Adversary (Real (opened Q T L n) T.suite) α := fun w => (A w).via up
/-- A goal of the game that reads the log alone. -/
def logged (win : Goal (opened Q T L n).onBoard α) : LogGoal (opened Q T L n) α :=
  onLog win (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
variable (T) in
/-- Each stream of an honest pair is read under its key, on its label and hashed input. -/
def merged : (y : Ora (Z.setup C R) ⊕ T.suite.Handle × T.suite.Input) → Prog (Oracle ⊕ PairKey T × (Early (Z.setup C R) ⊕ Late))
    (Two Oracle.Answer fun _ => Stream) (Two (Ora.Ans _) (fun _ => T.suite.Stream) y)
  | .inl (.inl z) => .ask (.inl z) .ret
  | .inl (.inr y) => .ask (.inr (.inl y.1, .inl y.2)) fun r => .ret r.1
  | .inr y => .ask (.inr (keyFor T y.1, .inr (T.suite.hashed y.2))) fun r => .ret r.2
/-- The real game with all streams of honest pairs left open. This is the solver against the PRF. -/
def game (win : Goal (opened Q T L n).onBoard α) (A : Player Q T L n α) :=
  (openGame (board Q T L n) C (logged win) (lifted A)).via (merged T)
/-- The chance to reach the goal, under a uniform key for each key name. -/
def chance (win : Goal (opened Q T L n).onBoard α) (A : Player Q T L n α) : ℝ :=
  (Env.random Oracle.law).Pr (Prod.fst <$> (game win A).serve (underKeys T.prf) fun _ => none)
variable (A : Player Q T L n (Forgery τ))
/-- **The chance of a forgery on real messages in all rounds**, and the same with a random function in place of the PRF. -/
def forgery : ℝ := chance ((board Q T L n).unanswered 4) A
def random : ℝ := (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (game ((board Q T L n).unanswered 4) A))

/-! ## The solvers -/
variable (Q T L n) in
abbrev Book := Log (opened Q T L n).onBoard × (ℕ → Set ℕ)
/-- Passes each move on, keeps the log and answers where a party refuses, as in `JoinedWhole`. -/
def lowering (s : Crs (Z.setup C R)) : (x : Move (opened Q T L n).onBoard) → Book Q T L n →
    Prog (EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine) (EngineWire.Asking _ T.engine) (x.Reply × Book Q T L n)
  | .oracle (.inl z), w => (fun r => (r.getD (Oracle.law z).support_nonempty.some, w)) <$> JoinedWhole.below Q T.engine (.oracle z)
  | .oracle (.inr _), w => pure (((default, 0), 0), w)
  | .corrupt _, w => pure (none, w)
  | .step i k x, w => if ¬ w.1.Corrupt i ∧ (board Q T L n).allows w.1 i k x ∧ (x.isLeft → ∀ t, ¬ w.1.Started i k t) then
      let quiet := (some (none, []), w.1.add (.step i k x none []), w.2)
      if x.isRight ∧ k ∉ w.2 i then pure quiet else (fun r => r.join.elim quiet fun y =>
        (some y, w.1.add (.step i k x y.1 y.2), update w.2 i (insert k (w.2 i)))) <$> JoinedWhole.below Q T.engine (.step i k x)
    else pure (none, w)
  | .ideal c (.inr y), w => (fun r => (r.join, w)) <$> JoinedWhole.below Q T.engine (.ideal c (.inr y))
  | .ideal c (.inl y), w => if ∀ i ∈ c, w.1.Corrupt i then match y with
      | .fetch .. => pure (some none, w) | .live .. => pure (some False, w) | .crs => pure (some s, w)
      | .engine y => if isBase Q T.engine y then pure (some none, w) else (fun r => (some (some r), w)) <$> call y
    else pure (none, w)
/-- The adversary against the engine's network, which simulates the channels of the later rounds. -/
def lower : Attacker Q T.engine := fun i => Prod.fst <$>
  (simulator 2 (lifted A) ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The adversary against the scheme over ideal preprocessing. -/
def reduce : Adversary (scheme Q) (Forgery τ) := JoinedWhole.reduce T.wider L n (lower A)
/-- Two solvers against the hash: on the inputs of the engine's rounds, and on those of the later rounds. -/
def toHash : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) := Prod.map .inl .inl <$>
  EngineWire.toHash (after Q Z C R) (EngineWire.openParts (rules n) L (after Q Z C R) (drawingParts T.wider (lower A)))
def toHash' : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun p => Prod.map .inr .inr (parting T.later.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2)) <$>
    aside (fun _ => unif _) (toCollision (τ := τ) (Γ := T.suite)
      (openGame (board Q T L n) C (logged ((board Q T L n).unanswered 4)) (lifted A)) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisions : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash A) +
  collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHash' A)
/-- The bound on a random function, if `x` bounds the chance in the scheme's game, for `m` messages and `q` calls of `G` in the engine. -/
def total (m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (drawingParts T.wider (lower A))
  Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + x) +
    collisions A + EngineWire.guesses T.engine m q + 1 / 2 ^ 149
/-- The advantages against the engine's LWE problems alone. -/
def lattices : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (drawingParts T.wider (lower A))
  (Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B - n * 2 ^ (-135 : ℝ))

/-! ## Claims -/
def isWhole : Want Q T.engine → Bool | .engine (.inl (.G (.toss ..))) | .engine (.inl (.G (.crs _))) => true | _ => false
def isSmall : Want Q T.engine → Bool | .engine (.inr _) | .engine (.inl (.G (.commit ..))) => true | _ => false
/-- The adversary makes `k` calls of the oracles, `s` steps, `2^180` calls of the hash of commitments in the later rounds, and in the engine
`m` messages, `w` calls of `G` for a whole value and `p` small ones, at most. -/
structure Bounded {α : Type} (A : Player Q T L n α) (k s m w p : ℕ) : Prop where
  oracles : ∀ x, (A x).Calls Move.isOracle k
  steps : ∀ x, (A x).Calls (· matches .step ..) s
  hashes : ∀ x, (A x).Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 180)
  messages : ∀ x, (A x).Calls (realMoves (τ := τ) (fun _ => false) false Want.isMessage) m
  whole : ∀ x, (A x).Calls (realMoves (τ := τ) (fun _ => false) false isWhole) w
  parts : ∀ x, (A x).Calls (realMoves (τ := τ) (fun _ => false) false isSmall) p
  caps : s ≤ 2 ^ 72 ∧ m ≤ R
/-- The term for the PRF, under all keys of honest pairs in all rounds. -/
def prfTerm : ℝ := prfMany (.random Oracle.law) T.prf (game ((board Q T L n).unanswered 4) A)
abbrev Always (p : ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ),
    Player Q T L n (Forgery τ) → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Q Z C R T L n A k s m w q, Bounded A k s m w q → p Q Z C R T L n A k s m w q

/-- **On a random function, a forger on real messages is a forger against the scheme**, but for two terms for the hash, the engine's
terms and the guesses. By definition `forgery A` is `random A + prfTerm A`. -/
def ToScheme : Prop := Always fun Q Z C _ _ _ _ A _ _ m w p => Z.Ok C → random A ≤ total A m (w + p) (MoulinUnaided.forgery Q C (reduce A))
/-- **Calls of the reduction.** It passes each call of an oracle on once. Calls of `G` make no move. -/
def Counted : Prop := Always fun _ _ _ _ _ _ _ A k s m _ _ =>
  (∀ i, Law.Calls Move.isOracle (reduce A i) k) ∧ Sends Move.isOracle (reduce A) (5 * s + 2 * m)
/-- **Whole values.** Behind the compiler a solver reads a whole toss or all matrices of a seed `w + 2 m` times at most, and it draws both
afresh at `m` late openings at most, each of which moves `coin` in the network. -/
def Draws : Prop := Always fun Q Z C R T L _ A _ _ m w _ => ∀ x : (rest Q Z C R).face.I × Crs (naming L (Z.setup C R)).N,
  let p := (EngineWire.wiredParts L (drawingParts T.wider (lower A)) (x.1, (naming L _).str x.2 ⟨.make L.first⟩)).serve
    (EngineWire.compilingParts L x.2) (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  compileParts L (drawingParts T.wider (lower A)) x = EngineWire.parted (Prod.fst <$> p) ∧
    p.Calls (· matches .inr (.whole _)) (w + 2 * m) ∧ p.Calls (· matches .inl (.coin ..)) m
/-- **And so solvers for the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def Secure : Prop := Always fun Q Z C _ _ _ _ A k s m w p => ∀ α, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 → let D := reduction Q C (reduce A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := total A m (w + p) (signer + Q.extra k M) + prfTerm A
  forgery A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgery A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- The caps of the figure. The last two cap the calls for whole values and the memberships, and the bound does not need them. A small call draws
one ring element at most, and no claim counts these draws. -/
def AtCaps (Q : Caps) (Z : Members) (L : Limits) (n k m w p : ℕ) : Prop := Q.names = 1 ∧ Q.resharings ≤ 2 ^ 22 ∧ Q.batches ≤ 2 ^ 55 ∧
  Q.attempts ≤ 2 ^ 60 ∧ L.tries ≤ 2 ^ 22 ∧ n ≤ 2 ^ 62 + 2 ^ 55 ∧ k ≤ 2 ^ 180 ∧ m ≤ 2 ^ 72 ∧ w + p ≤ 2 ^ 190 ∧ w ≤ 2 ^ 72 ∧ Z.n ≤ 2 ^ 29
/-- **In numbers**, on a random function and at the order `2^12`. Outside the power, all terms that are no advantages, the ideal signer's own among them,
stay below `2^-68`, and `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := Always fun Q Z C R _ L n A k _ m w p => Z.Ok C → AtCaps Q Z L n k m w p → let D := reduction Q C (reduce A)
  let ν := naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  random A ≤ lattices A + collisions A + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + 1 / 2 ^ 68 ∧
  random A ≤ lattices A + collisions A + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ) + 1 / 2 ^ 68
/-- **The later rounds use the engine's keys.** In the session that a number names, two honest computing parties, or one of them and an honest
receiver outside `S`, read their later streams under the key of their tags and ciphertexts in the engine. -/
def SameKey : Prop := ∀ (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) sid key i j, Z.Ok C → let s := T.name sid
  s.1.Ok → i ∈ s.1.old → (j ∈ s.1.old ∨ j ∈ s.1.new ∧ Z.card j ∉ s.1.old.image Z.card) →
  keyFor T ((sid, taskOf key s.1), min (Z.card i) (Z.card j), max (Z.card i) (Z.card j)) = .inl (EngineWire.keyOf s i j, min i j, max i j)
/-- **One key for each input.** Two streams with one input of the PRF under two keys give a collision of the hash, in tags and
ciphertexts, in pads and in the later rounds. No bound uses this claim. -/
def OneHandle : Prop := ∀ (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)), let Γ := T.engine
  (∀ x x', Γ.hashed x = Γ.hashed x' → EngineWire.handle x = EngineWire.handle x' ∨
    ∃ y y', Γ.Hashes y x ∧ Γ.Hashes y' x' ∧ y ≠ y' ∧ Γ.hash y = Γ.hash y') ∧
  (∀ i j d d', let s := EngineWire.nameOf d; let s' := EngineWire.nameOf d'; let l := (Γ.marked i j d).2; let l' := (Γ.marked i j d').2
    chain (Γ.hash ∘ .inl) s l = chain (Γ.hash ∘ .inl) s' l' → s = s' ∨ let p := parting (Γ.hash ∘ .inl) s s' l l'
      p.1 ≠ p.2 ∧ Γ.hash (.inl p.1) = Γ.hash (.inl p.2)) ∧
  ∀ x x' : T.suite.Input, T.suite.hashed x = T.suite.hashed x' → x = x' ∨
    let v := readView x.2.2.2; let v' := readView x'.2.2.2; let p := parting T.later.hash v.1 v'.1 v.2 v'.2
    p.1 ≠ p.2 ∧ T.hash (.inr p.1) = T.hash (.inr p.2)
end MoulinUnaided.OneKey
