import MoulinUnaided.Carries.Statement.EngineApart
import MoulinUnaided.Carries.Statement.JoinedParts
import MoulinUnaided.Carries.Statement.OneKey
import MoulinUnaided.Statement.Active
/-! # `MoulinUnaided.Statement.Active`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. -/
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Early Late Stream Hashed PairKey keyFor seat closedC AtCaps isWhole isSmall)
open Moulin.Engine (Crs Top Piece)
open EngineWire (Limits Read naming compileParts)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α K₀ X : Type}

/-- The protocol `OneKey.opened` on the network whose streams name their reader. -/
@[reducible] def heardC : Protocol τ (Ora (Z.setup C R)) (Ora.Ans _) rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => (.init, ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x c m := ((closedC Q T L n).step i k x c m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.Named.linesC T.wider (rules n) L z.1.1 y z.1.2).serve (onStore Q) z.2
  verify p k m s := inner ((protocol Q).verify p k m s)
def boardC : Model (heardC Q T L n).onBoard := capped _ Q
variable (κ : Capsule K₀) (σ : Slots)
/-- An adversary makes the moves of `OneKey`, reads the public side of the exchange and hands ciphertexts to parties. -/
abbrev PlayerC (X α : Type) := Beside (closedC Q T L n) T.suite (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) α
variable {Q T L n κ σ}
def upC : (x : Move (Real (closedC Q T L n) T.suite)) → Prog (Move (Real (heardC Q T L n) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def loggedC (win : Goal (heardC Q T L n).onBoard α) : LogGoal (heardC Q T L n) α :=
  onLog win (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
def upwardC (A : PlayerC Q T L n κ σ X α) : Beside (heardC Q T L n) T.suite (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) α := fun w => (A w).via fun
  | .inl x => (upC x).via fun y => .ask (.inl y) .ret
  | .inr y => .ask (.inr y) .ret
/-- The real game with the exchange and all streams of honest pairs left open. A stream names its input and the party that reads it. -/
abbrev namedC (win : Goal (heardC Q T L n).onBoard α) (A : PlayerC Q T L n κ σ X α) := readGame (boardC Q T L n) C (loggedC win) (upwardC A)
/-- The same, where a stream names the side that reads it. -/
def gameC (win : Goal (heardC Q T L n).onBoard α) (A : PlayerC Q T L n κ σ X α) :
    Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  (namedC win A).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T)
def chanceC (win : Goal (heardC Q T L n).onBoard α) (A : PlayerC Q T L n κ σ X α) : ℝ :=
  Crossed.chance party F₀ Ψ.prf (flat T) (gameC win A) (.random Oracle.law)
variable (A : PlayerC Q T L n κ σ X (Forgery τ))
/-- **The chance of a forgery on real messages under an active network.** -/
def forgeryC : ℝ := chanceC party F₀ Ψ ((boardC Q T L n).unanswered 4) A

/-- What the keys cost: faults of the KEM, and the advantages against the KEM and the PRF. -/
def keyTermsC : ℝ := Crossed.faults κ σ + Crossed.terms party F₀ Ψ.prf (flat T) (gameC ((boardC Q T L n).unanswered 4) A) (.random Oracle.law)
/-- The solver against the hash. It runs the game on a random function and looks among the hashes of two inputs that clash. -/
def toHashC : Prog Oracle Oracle.Answer (Hashed (Z.setup C R) × Hashed (Z.setup C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes T y.1 x.1 ∧ Hashes T y.2 x.2 ∧ y.1 ≠ y.2 ∧ T.hash y.1 = T.hash y.2 then h.choose
    else (.inr (.inr (default, .inl .go)), .inr (.inr (default, .inl .go)))) <$>
  Crossed.toClash (flat T) (Crossed.apart (Crossed.judged party F₀ (gameC ((boardC Q T L n).unanswered 4) A)))
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
def collisionsC : ℝ := collision (.random Oracle.law) (fun y => pure (T.hash y)) (toHashC party F₀ A)
/-- Passes moves on, runs the ideal exchange on the drawn keys and ciphertexts `w`, and cuts a side as `Crossed.judge` does. -/
def passingC (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) :
    (y : Move (Real (closedC Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) →
    Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)) →
    Prog (Move (Real (heardC Q T L n) T.suite) ⊕ Apart.Cut (τ := τ) T.suite) (Two Move.Reply fun _ => Unit)
      (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y ×
        Origins κ σ (KeyChain.Context (plan T) κ σ X) (Octets 32) × (Crossed.Side (plan T) → Option (Crossed.Held κ σ)))
  | .inl x, U => (·, U) <$> (upC x).via fun y => .ask (.inl y) .ret
  | .inr (.inl y), U => (fun r => (r.1, r.2, U.2)) <$> KeyChain.publicSide F₀ w y U.1
  | .inr (.inr (s, a, u, c)), U => if Crossed.Free party U.2 s a u then let p := Crossed.held s a u (w.2 a).1 c
      (·, U.1, update U.2 s p) <$> if ∃ q ∈ U.2 s.peer, q.both ≠ p.both then
        .ask (.inl (.oracle (.inr (.inl (.inl (early s)))))) fun _ => .ask (.inr (later s)) .ret else pure () else pure ((), U)
def aloneC : Apart.Cutter (heardC Q T L n) T.suite (Forgery τ) := fun x => do
  Prod.fst <$> (A x).serve (passingC party F₀ (← sample drawAll)) (fun _ => none, fun _ => none)
variable (Q T L n) in
abbrev BookC := Log (heardC Q T L n).onBoard × (ℕ → Set ℕ)
/-- `OneKey.lowering`, which also passes cuts on. -/
def loweringC (s : Crs (Z.setup C R)) : (x : Move (heardC Q T L n).onBoard) → BookC Q T L n → Lower Q T (x.Reply × BookC Q T L n)
  | .oracle (.inl z), w => (fun r => (r.getD (Oracle.law z).support_nonempty.some, w)) <$> below (.oracle z)
  | .oracle (.inr (.inl (.inl p))), w => .ask (.inr p) fun r => .ret (r, w)
  | .oracle (.inr (.inl (.inr _))), w => pure (False, w)
  | .oracle (.inr (.inr _)), w => pure (((default, 0), 0), w)
  | .corrupt _, w => pure (none, w)
  | .step i k x, w => if ¬ w.1.Corrupt i ∧ (boardC Q T L n).allows w.1 i k x ∧ (x.isLeft → ∀ t, ¬ w.1.Started i k t) then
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
def lowerC : EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ) := fun i => Prod.fst <$>
  (Apart.simulator 2 (aloneC party F₀ A) ((), fun j => (i.1.2 j).map (·, ∅))).serve (loweringC i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The adversary against the network with no cuts, and the one against the scheme over ideal preprocessing. -/
def plainlyC : EngineWire.Asker (rest Q Z C R).face T.engine (Forgery τ) := EngineWire.Apart.guarded T.wider (lowerC party F₀ A)
def reduceC : Adversary (scheme Q) (Forgery τ) := JoinedReal.reducePartsC L n (plainlyC party F₀ A)
/-- The bound, if `x` bounds the chance in the scheme's game, for `s` steps, `m` messages and `q` calls of `G` in the engine. -/
def totalC (s m q : ℕ) (x : ℝ) : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainlyC party F₀ A)
  Engine.Shared.trapdoorTermsC ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n +
    Engine.factor n * (Engine.Shared.hidingTermsC ν (rules n) (drawn Q Z C R) B + x) +
    EngineWire.guesses T.engine m q + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 + collisionsC party F₀ A + keyTermsC party F₀ Ψ A
/-- The advantages against the engine's LWE problems alone. -/
def latticesC : ℝ := let ν := naming L (Z.setup C R); let B := compileParts L (plainlyC party F₀ A)
  (Engine.Shared.trapdoorTermsC ν (rules n) (drawn Q Z C R) B - 128 * ν.cover.card / 2 ^ 294) +
    Engine.factor n * (Engine.Shared.hidingTermsC ν (rules n) (drawn Q Z C R) B - n * 2 ^ (-135 : ℝ))

/-- The counts of `OneKey.Bounded`, and `d` ciphertexts at most that the adversary makes the holder of one KEM key decapsulate. -/
structure BoundedC (A : PlayerC Q T L n κ σ X α) (k s m w p d : ℕ) : Prop where
  oracles : ∀ x, (A x).Calls (Sum.elim Move.isOracle fun _ => false) k
  steps : ∀ x, (A x).Calls (· matches .inl (.step ..)) s
  hashes : ∀ x, (A x).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) (2 ^ 180)
  messages : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false Want.isMessage) fun _ => false) m
  whole : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isWhole) fun _ => false) w
  parts : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isSmall) fun _ => false) p
  opens : ∀ j x, (A x).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d
  caps : s ≤ 2 ^ 72 ∧ m ≤ R
abbrev AlwaysC (p : ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) (K₀ X : Type)
    (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin Z.n)
    (_ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (_ : MadeKeys.Storing T) (_ : PlayerC Q T L n κ σ X (Forgery τ)),
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Q Z C R T L n K₀ X κ σ [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] party F₀ Ψ A k s m w q d, BoundedC A k s m w q d →
    p Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q d

/-- **The game is that of `OneKey`.** Let any host `g` with a state answer the calls to the exchange. With the side dropped and the input hashed,
both games are one program, where the adversary of `OneKey` runs this host itself. -/
def TiesC : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X υ : Type) (κ : Capsule K₀) (σ : Slots)
  (g : (y : Crossed.Asks (plan T) κ σ X) → υ → PMF (y.Ans (plan T) κ σ X (Octets 32) × υ)) (u : υ) (A : PlayerC Q T L n κ σ X (Forgery τ)),
  Prod.fst <$> (gameC ((boardC Q T L n).unanswered 4) A).serve (fun
    | .inl (.inl z), u => .ask (.inl z) fun r => .ret (r, u) | .inl (.inr y), u => sample (g y u)
    | .inr y, u => .ask (.inr (pairKey T y.2, flat T y.2)) fun r => .ret (r, u)) u =
  OneKey.gameC ((OneKey.boardC Q T L n).unanswered 4) fun w => Prod.fst <$> (A w).serve (fun
    | .inl x, u => .ask x fun r => .ret (r, u) | .inr y, u => sample (g y u)) u
/-- **Each stream is read under the key of its reader.** The side that `game` names is that of the membership in which the reader acts, in
the engine's rounds and in the later rounds, for all tasks. -/
def OwnSideC : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  (A : PlayerC Q T L n κ σ X (Forgery τ)), (namedC ((boardC Q T L n).unanswered 4) A).Calls (fun
    | .inl (.inl (.inr (.inr (i, x)))) => decide ¬ Owns T i (i = some x.handle.2.2) (.inl x)
    | .inr (i, h, x) => decide ¬ Owns T (i.bind (seat (C := C) (R := R) h.1.2)) (second T i h) (.inr x)
    | _ => false) 0
/-- **A forger under an active network is a forger against the scheme**, but for the terms of the keys, one term for the hash, the
engine's terms and the guesses. -/
def ToSchemeC : Prop := AlwaysC fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A _ s m w p _ => Z.Ok C → Injective party →
  forgeryC party F₀ Ψ A ≤ totalC party F₀ Ψ A s m (w + p) (MoulinUnaided.forgery Q C (reduceC party F₀ A))
/-- **Calls of the reduction**, and the whole values that a solver draws behind the compiler, as in `OneKey`. -/
def CountedC : Prop := AlwaysC fun Q Z C R _ L _ _ _ _ _ _ _ _ party F₀ _ A k s m w _ _ =>
  (∀ i, Law.Calls Move.isOracle (reduceC party F₀ A i) k) ∧ Sends Move.isOracle (reduceC party F₀ A) (5 * s + 2 * m) ∧
  ∀ x : (rest Q Z C R).face.I × Crs (naming L (Z.setup C R)).N,
    let p := (EngineWire.wiredParts L (plainlyC party F₀ A) (x.1, (naming L _).str x.2 ⟨.make L.first⟩)).serve
      (EngineWire.compilingParts L x.2) (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
    compileParts L (plainlyC party F₀ A) x = EngineWire.parted (Prod.fst <$> p) ∧
      p.Calls (· matches .inr (.whole _)) (w + 2 * m) ∧ p.Calls (· matches .inl (.coin ..)) m
/-- **Calls of the solvers for the KEM, the PRF and the hash.** They run the real game, in which a step calls the oracles 39 times, the last
test 5 times, and a step or a message in the engine reads 1,280 streams, at most. A solver against the KEM asks for `d` decapsulations. -/
def SolversC : Prop := AlwaysC fun Q _ _ _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ d =>
  Crossed.Counted party F₀ Ψ.prf (flat T) (gameC ((boardC Q T L n).unanswered 4) A) (.random Oracle.law) (k + 39 * s + 5) (1280 * (s + m)) d ∧
  (toHashC party F₀ A).Calls (fun _ => true) (k + 39 * s + 5)
/-- **And so solvers for the KEM, the PRF, the hash, the engine's LWE problems and ML-DSA-65's own problems.** -/
def SecureC : Prop := AlwaysC fun Q Z C _ _ _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s m w p _ => ∀ α, Z.Ok C → Injective party → Q.names = 1 →
  IdealSigner.Range Q.signer α → k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256 → let D := reduction Q C (reduceC party F₀ A); let M := 5 * s + 2 * m
  let bound (signer : ℝ) := totalC party F₀ Ψ A s m (w + p) (signer + Q.extra k M)
  forgeryC party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D)) ∧
  forgeryC party F₀ Ψ A ≤ bound (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer D + hashed k M / 2 ^ 512))
/-- **In numbers**, at the caps of `OneKey.Figure` and `2^38` encapsulations, for a KEM that fails with a chance below `2^-174` and gives no secret with
a chance above `2^-240`. Here `ε` bounds each advantage against the KEM, and `ε'` each advantage against the PRF under one key, of solvers
with the calls of `Solvers`. The term `lattices` sums `2^93` advantages at most. -/
def FigureC : Prop := AlwaysC fun Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ ε ε', Z.Ok C → Injective party →
  AtCaps Q Z L n k m w p → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (flat T) (gameC ((boardC Q T L n).unanswered 4) A) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduceC party F₀ A); let rest := 2 ^ 38 * (ε + 3 * ε') + latticesC party F₀ A + collisionsC party F₀ A + 1 / 2 ^ 68
  let ν := naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((Finset.univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  forgeryC party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  forgeryC party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
end MoulinUnaided.Active
