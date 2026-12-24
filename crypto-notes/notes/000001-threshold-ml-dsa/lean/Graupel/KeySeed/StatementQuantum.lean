import Graupel.KeySeed.Statement
import Graupel.Statement.Release.Corollaries
/-! # The seeded key, against calls in superposition

The adversary calls the two oracles of the expansion in superposition, beside those of the game. Its q calls in d layers and
its h classical calls count all oracles together. The adversary for direct draws keeps the two oracles as private random
oracles, as the reductions do (see Reductions.Lifting), and no claim replaces them by functions that a program could hold.

The bound has a root form, so an advantage may lose a factor 2, where Theorem 1 of proofs/graupel-quantum.md adds one term. At d = q = 2 ^ 64 with
ε = 2 ^ (-130.91), all advantages at zero, 128 seeds and the proved rate 3 / 4 of the key test, it moves the bound at a true
release from 2 ^ (-123.8) to 2 ^ (-122.5), where Table 2 of that file has 2 ^ (-124.9), and it is void from about
d q = 2 ^ 249 (computed). A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth). A call in superposition reads one of these oracles once, and a forger on the bytes of H would take
two calls. There is one key, and one search serves all keys if several are dealt. The bound is joined to plain forgery at a
true release, on ciphertexts and in the clear, and Statement/Strong/Release/Seeded joins it to the strong forms there.
Adaptive/Quantum joins it to the bounds under adaptive corruption, and Turns/Request/Carried to the count at a pass
on request. The other quantum claims speak of shadows of programs with no private oracle, so they do not give p here as they stand. No
control shows that the term in d q is needed. -/
noncomputable section
namespace Graupel.KeySeed
open Classical Finset Function Common Common.Threshold

/-- Before it has met one, a caller names a seed or a value ρ' of the dealer with at most this chance. -/
def share : ℝ := 1 / 2 ^ 256 / keyTestRate
/-- The bound with at most D seeds, from the chance p with direct draws. The last term covers equal seeds and equal values
ρ' among the dealer's tries. It counts all D tries and is 2 ^ (-240) at D = 128. proofs/graupel-quantum.md counts the mean number of pairs, for 2 ^ (-256). -/
def raised (q d h D : ℕ) (p : ℝ) : ℝ := (√(p + (1 - keyTestRate) ^ D + h * share) + 2 * √(d * q * share)) ^ 2 + 4 * D ^ 2 / 2 ^ 256
/-- The step in each game that answers an oracle call, which o marks, by one call of its own oracles. -/
def QuantumTransfer : Prop := ∀ (O Q I α : Type) (RO : O → Type) (R : Q → Type) (G : Keyed RO R I α) (o : Q → Bool)
  (B : Quantum.Attacker I (Q ⊕ Expand) (Two R Expand.Ans) α) q d h D, Law.Pointwise o (fun _ => true) 1 G.answer →
  B.Caps (Sum.elim o fun _ => true) 1 q d h → G.seeded D B.shadow ≤ raised q d h D (G.chance (unseeded B.shadow))
/-- A quantum forger against Graupel that also calls the oracles of the expansion. -/
abbrev QuantumSearcher {E : Evaluator} (F : Primitives E) (T N : ℕ) :=
  Quantum.Attacker (Given E) (Move (scheme F T N) ⊕ Expand) (Two Move.Reply Expand.Ans) (Forgery types)
/-- With m for the terms on the evaluation and the lock and c for the term on the key, the quantum bound holds for the
adversary for direct draws, and with seeds it is raised. Both hold on ciphertexts and, at 2 ε, in the clear. -/
def Raised {E : Evaluator} {F : Primitives E} {T N : ℕ} (C : Finset Party) (ε : ℝ) (B : QuantumSearcher F T N) (q d h M D : ℕ)
    (m c : ℝ) : Prop :=
  let A := unseeded B.shadow
  let limit (ε : ℝ) := quantumBound (d * q + calls (q + h) M) ε (Release.advPrf F T N C A + advCollision F T N C A) m (2 ^ (1.21 : ℝ) * c)
  Release.forge F T N C A ≤ limit ε ∧ Release.forgeClear F T N C A ≤ limit (2 * ε) ∧
  (atRelease F T N C).seeded D B.shadow ≤ raised q d h D (limit ε) ∧
  (inClear F T N C).seeded D B.shadow ≤ raised q d h D (limit (2 * ε))
/-- This holds with the terms of the claim at a true release, and with each replacement of Release.FromStandard for the
generator's term and for key-only forgery. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumSearcher F T N) (q d h M D : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h →
  (∀ x, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B.shadow x) M) → let A := unseeded B.shadow
  Raised C ε B q d h M D (Release.machinery F T N C A) (Release.advForgery F T N C A) ∧
  ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms, Raised C ε B q d h M D (Release.advOpening F T N C A + Release.advCircular F T N C A +
    x ((Release.Solver.generator F T N C).run A ()) + Release.advLock F T N C A) (y ((Release.Solver.forger F T N C).run A))
/-- For d q ≤ 2 ^ 128, as for 2 ^ 64 calls in sequence, h ≤ 2 ^ 120 and 128 seeds, the bound is at most 2 p + 2 ^ (-124.4). The
cap on h keeps its term small beside the term in d q. At h = 2 ^ 128 the last figure is 2 ^ (-124.2) (computed). -/
def QuantumFigure : Prop := ∀ q d h p, d * q ≤ 2 ^ 128 → h ≤ 2 ^ 120 → 0 ≤ p → raised q d h 128 p ≤ 2 * p + 2 ^ (-124.4 : ℝ)
/-- An attacker with one slot, whose input holds all seeds with the same amplitude. Its one layer adds the first oracle's
answer on each seed, and it returns a. -/
def probe (I : Type) {Q α : Type} (R : Q → Type) (a : α) : Quantum.Attacker I (Q ⊕ Expand) (Two R Expand.Ans) α :=
  ⟨{ X := Key, V := Key × Digest, W := Unit, K := 1 }, fun z => if z.2.1 = 0 then 1 / 2 ^ 128 else 0,
    fun _ => .layer univ (fun ξ => call (Sum.inr (Expand.seed ξ))) (.ret a)⟩
/-- Each model and the two games at a true release answer their oracle calls in this way. In the interface of each game, the
probe meets the counts with one call in superposition, and neither with no slot nor with a routine that calls nothing. It
sends no message. -/
def QuantumMet : Prop := (∀ (O : Type) (RO : O → Type) τ (S : Scheme τ O RO) (M : Model S), Law.Pointwise Move.isOracle (fun _ => true) 1 M.answer) ∧
  (∀ (E : Evaluator) (F : Primitives E) T N C, Law.Pointwise Move.isOracle (fun _ => true) 1 (atRelease F T N C).answer ∧
    Law.Pointwise Move.isOracle (fun _ => true) 1 (inClear F T N C).answer) ∧
  ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) (i : I) (a : α),
    let Meets (j q : ℕ) := (probe I R a).Caps (Sum.elim o fun _ => true) j q 1 0
    Meets 1 1 ∧ ¬ Meets 1 0 ∧ ¬ Meets 0 1 ∧ Law.Calls (Sum.elim (!o ·) fun _ => false) ((probe I R a).shadow i) 0

/-! ## Quantum programs -/
open Graupel.Proof.Solver (Lifts capped served oracles)
open Graupel.Reductions Graupel.Release
/-- The answers of the two oracles, written in finite types. A key has coefficients from 0 to 8, and up takes 4 from each. -/
abbrev Box : Expand → Type | .seed _ => Key × Digest | .key _ => Vec 5 (Fin 9) × Vec 6 (Fin 9)
def Box.dist : (z : Expand) → PMF (Box z) | .seed _ => unif _ | .key _ => unif _
def Box.up : (z : Expand) → Box z → z.Ans
  | .seed _, y => y | .key _, y => (fun i => -4 + (y.1 i).val, fun i => -4 + (y.2 i).val)
/-- The adversary for direct draws, as a layer whose private oracles have these answers. -/
@[reducible] def privately (I α : Type) {Q : Type} (R : Q → Type) : Layer I (Two R Expand.Ans) α I R α :=
  ⟨Unit, Expand, Box, Box.dist, fun i => pure (i, ()),
    fun | .inl x, s => (·, s) <$> call (Sum.inl x) | .inr z, s => (·, s) <$> (Box.up z <$> call (Sum.inr z)), fun a _ => pure a⟩
/-- The answers to the calls that o marks have a one-to-one code in a finite group. The half of Lifts on the usual model
asks for such a code and holds for each, also for one that is onto a subgroup at each call, as the papers' model asks. -/
def Coded {Q : Type} (R : Q → Type) (o : Q → Bool) : Prop :=
  ∃ (n : ℕ) (enc : (x : Q) → R x → ZMod (n + 1)), ∀ x, o x → Injective (enc x)
/-- For each game, the layer runs as unseeded does, up to the way its draws are written (Alike), and a named quantum program
plays it with the counts of B. Its oracles have a code if those of the game have one. The claim asks for a cap m on
messages, which QuantumTransfer does not. It names no game, and Lifts gives the chance in each game that meets Host. -/
def TransferLifted : Prop := ∀ (Q I α : Type) (R : Q → Type) (o : Q → Bool) (B : Quantum.Attacker I (Q ⊕ Expand) (Two R Expand.Ans) α)
  (q d h m : ℕ), B.Caps (Sum.elim o fun _ => true) 1 q d h → (∀ i, Law.Calls (Sum.elim (!o ·) fun _ => false) (B.shadow i) m) →
  (∀ i, Alike ((privately I α R).run B.shadow i) (unseeded B.shadow i)) ∧ (Coded R o → Coded (Two R Box) (oracles o)) ∧
  ∀ a, Lifts (privately I α R) o B a 1 q d h m
/-- The layers f' and g' around A stand for the forger f and the reduction g to the generator around unseeded A. The terms
on MLWE, SelfTargetMSIS and LWE are the same for both, and the oracles of the further solvers below f' and g' have a code. -/
def Further {I Q α : Type} {R : Q → Type} (f : Layer I R α Standard.Instance Standard.Hash (Bytes × Sig))
    (g : Layer I R α Unit (fun _ : Unit => Streams × PlainBlock) Bool)
    (f' : Layer I (Two R Expand.Ans) α Standard.Instance Standard.Hash (Bytes × Sig))
    (g' : Layer I (Two R Expand.Ans) α Unit (fun _ : Unit => Streams × PlainBlock) Bool) (A : Searcher R I α) : Prop :=
  advLattices (f.run (unseeded A)) = advLattices (f'.run A) ∧ advLwe (g.run (unseeded A) ()) = advLwe (g'.run A ()) ∧
  Coded (Two Standard.Hash (f'.comp Standard.toMlwe).V) (oracles fun _ => true) ∧
  Coded (Two Standard.Hash (f'.comp Standard.toStmsis).V) (oracles fun _ => true) ∧
  ∀ r, Coded (Two Standard.Samples (g'.comp (Standard.toLwe r)).V) (oracles fun _ => false)
section
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The layers of Release.Solver.central, tableless, freshBlocks and forger, under this layer. -/
def central := (((((privately (Given E) (Forgery types) (Moves F T N)).comp (toWide F T N C)).comp
  (Reductions.control (rosters E T N C) (links F T N C) caps _)).comp (toHanded (rosters E T N C) (links F T N C) caps _)).comp
  (toHeld (rosters E T N C) _)).comp (Release.toSign (rosters E T N C) caps 0 _)
def tableless := (central F T N C).comp (toCore engine.toEngine)
def freshBlocks := (tableless F T N C).comp toInner
def forger := (freshBlocks F T N C).comp (LastMessage.toForger caps engine)
variable {F T N} (B : QuantumSearcher F T N) (q d h M : ℕ)
/-- L' runs as L does on unseeded, its oracles have a code, and a named quantum program plays it with the counts of
Release.Solver.Lifted. -/
def Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Moves F T N) (Forgery types) I R α)
    (L' : Layer (Given E) (Two (Moves F T N) Expand.Ans) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
  (∀ i, Alike (L'.run B.shadow i) (L.run (unseeded B.shadow) i)) ∧ Coded (Two R L'.V) (oracles fun _ => o) ∧
  ∀ a, Lifts L' (fun _ => o) B a k q d (2 ^ 23 * (M + 2) + k * h) m
end
/-- Each reduction at a true release has such a twin. Of the forger's two calls, at most one goes to the hash of FIPS 204,
before the routines are unrolled. The further solvers of MLWE, SelfTargetMSIS and LWE run the twins of the forger and of the
reduction to the generator, with the counts of StandardSolvers, and their terms are those of QuantumUnforgeable. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (B : QuantumSearcher F T N) (q d h M : ℕ),
  B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h →
  (∀ x, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B.shadow x) M) →
  Row B q d h M (Release.toPrf F T N C) ((privately ..).comp (Release.toPrf F T N C)) false 1 (2 ^ 14 * (M + 2)) ∧
  Row B q d h M (toCollision F T N C) ((privately ..).comp (toCollision F T N C)) false 1 0 ∧
  Row B q d h M (Release.Solver.opening F T N C) ((central F T N C).comp Release.toOpening) false 2 1 ∧
  Row B q d h M (Release.Solver.circular F T N C) ((central F T N C).comp Release.toCircular) false 2 1 ∧
  Row B q d h M (Release.Solver.generator F T N C) ((tableless F T N C).comp (Release.toBlocks caps engine)) false 2 (2 ^ 64) ∧
  (∀ m, Row B q d h M (Release.Solver.lock F T N C m)
    (((freshBlocks F T N C).comp (Release.toLock caps engine)).comp (Lock.reduction (Proof.Two.Sign.setup caps engine) m))
    false 2 (2 ^ 60 * 768 * 64)) ∧
  Row B q d h M (Release.Solver.forger F T N C) (forger F T N C) true 2 0 ∧
  (∀ a n m, (capped (served (forger F T N C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (forger F T N C) ((tableless F T N C).comp (Release.toBlocks caps engine)) B q d (2 ^ 23 * (M + 2) + 2 * h) ∧
  Further (Release.Solver.forger F T N C) (Release.Solver.generator F T N C) (forger F T N C)
    ((tableless F T N C).comp (Release.toBlocks caps engine)) B.shadow
end Graupel.KeySeed
