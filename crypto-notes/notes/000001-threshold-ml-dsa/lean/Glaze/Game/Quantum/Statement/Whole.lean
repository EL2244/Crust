import Glaze.Game.Quantum.Statement.Pool
import Glaze.Game.Statement.All

/-! # Glaze against calls in superposition: three layers, seeds and samplers

`Unforgeable` joins argument, pool and sessions for the game `scheme₃` over ideal coins. `Seeds` adds the dealer that reads its draws from seeds, beside any draws of
the signers, and `Sampled` the samplers. `Statement/Joined` joins these three claims, adds the engine and reads the joined bound in numbers, with classical calls of the engine's oracle `G`.
`Statement/OnNetwork` does so for ideal channels. `Statement/AllOracles` with `Statement/ShortAnswers` does so for calls of `G` in superposition, for commitments and tosses. The adversary calls all random
oracles in superposition, those of the deal among them. Its other moves are classical, and corruption is static. A classical adversary is a case with no query (`WholeMet`).
The engine and its channels are ideal in this file. All else that `Glaze/Game/Statement/Whole` and `All` list as ideal stays ideal, but for the classical calls.

**Terms.** A bound in root form reads `√p ≤ √(r + e) + x`, so `p ≤ r + e + 2 x √(r + e) + x²` (`Reading`). The figures are computed for `q` queries in `d` layers at the other
counts of `LayerSizes`.
* The argument is at 192 bits, with salts of 24 bytes and digests of 48. It adds about `d q 2^-189.3`, `1440 s³/2³⁸⁴` for `s` calls of either kind, and `2¹⁰ s² l/2³⁸⁴` for `l`
  measurements, which leads the cubic term below `s = 2^104.5`. So the bound is void from `d q = 2¹⁹⁰` on, and at each depth from about `2^124.5` calls on, classical ones too
  (`WholeVoid`), where the classical claims still have content. Where the terms meet, the void starts earlier: near `2^123.8` queries in `2⁶⁴` layers, and near `2^94.6` at full
  depth. The set for 228 bits (`Glaze/Game/Quantum/At228`) has content at `2¹²⁸` queries in `2⁶⁴` layers.
* Pool, sessions and seeds add about `d q 2^-243.6`, a term `2 s Qr/2²⁵⁶` with no depth, and `2^-66.7` for the check of links. The term with no depth stands under
  the root and beside it, so it is paid four times, `2⁻⁶¹` at `q = 2¹²⁸`. `LayerSizes` bounds them at counts where the whole bound is void.
* The key-only term is not bounded here. A search among the challenges of ML-DSA-65 has a chance near `d q 2⁻²²⁵`, by estimate.
* At `q = 2⁹⁶` and `d = 2⁶⁴` the three figures are `2^-29.3`, `2^-66.7` and `2⁻⁶⁵`, so the argument leads by 36 bits. At the solver's counts in the usual model the last reads
  `2⁻⁶³` to `2⁻⁶¹`. The figures leave out the cross terms, and the remainder `spill` of the heavy draws, which stands beside the key-only term with no cap.

**End problems.** SelfTargetMSIS has two calls of `H`, and the step to the form with one oracle is void from `2¹²⁷` queries on (`Quantum/Lift/Statement/Ladder`). At `q = 2⁹⁶` its
term `D/2¹⁵⁶` is `2⁻⁵¹` for `2¹⁰⁵` classical calls, and it takes a solver with no private oracle. MLWE has a Gaussian secret with the deviations 7.2 and 1.475, so it is not the instance of ML-DSA-65, and it stands beside a random oracle. On the eight rows with `T < N` the end is
grid MLWE, which is no published problem. Its links to MLWE (`Statement/Continuous`, `Integer`) are in no claim here, and their circuits are not counted.

**Costs of the solvers.** Gates, time and memory are not counted. The counts of this file leave out measurements and classical queries of the two databases. `d` counts layers
of oracle calls alone, and no claim bounds the depth of the measurements.
* For `M` moves the reductions make up to about `l = 2³³ M` measurements (`Measures`, `ClerkCosts`), and `Stores` counts the classical queries, for an adversary with one call a slot (`Statement/ShortCounts` has two). A database costs the time `O(s l + s²)` for `s` queries of either kind
  (`Quantum/Extract/Statement/Front`), which is `2²⁰⁴` and `2^198.6` steps at `q = h = 2⁹⁶` and `M = 2⁷²` by `Stores`, or `2²⁰²` and `2¹⁹⁴` by `digestReads`. By estimate this MLWE costs about
  193 bits and SelfTargetMSIS about 199. So at these counts the ends have content only if memory that is read in superposition is cheap. A solver keeps its state across some `2¹⁰⁵` classical calls.
* The solvers hold private random oracles on infinite domains, so the problems are assumed hard for quantum solvers with such oracles. Some are not uniform: twists, tries of
  work and, after `Seeds`, Gaussian pieces, noises and whole deals. So `Quantum.Unaided` does not apply, and a quantum PRF with exact samplers is assumed with no term.
* A slot of two calls is four queries in four layers of the usual model, where the answers have one-to-one codes in a finite group (`Quantum.Unrolls`). No claim shows such codes for
  the private oracles of these solvers, so the factor four is an estimate. -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open Finset hiding image
variable {Γ : Setting} {Z : Type} {V : Z → Type}

/-! ## The three layers -/
section Layers
variable (n : Numbers) (Qr : ℕ) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ) (ν : (z : Z) → PMF (V z)) (𝒜 : Quantal (scheme₃ Γ) V)
  (q d h M N m : ℕ)
/-- The adversary with both databases, and the laws of its oracles. -/
def stacked := clerked C (measuring C n.Qa n.Qs Qr 𝒜)
def stackedLaw := both (both ν (Apart.law (Γ := Γ))) (Mine₂.law (Γ := Γ))
/-- The numbers and the gains over the ideal check, for `h` classical calls and `M` other moves. -/
def lowered : Numbers := { n with qM := 2 ^ 6 * M }
def lowGains : Gains := overCheck q d (h + 2 ^ 21 * M) (2 ^ 5 * M)
/-- The key-only forger. -/
def wholeForger : Deal Γ.ρ → Public → P (Bytes × Sig) :=
  forger (lowered n M) C U j (realize C n.Qa n.Qs Qr ((stacked n Qr C 𝒜).plays (stackedLaw ν)))
/-- The terms of the three layers in root form, for `N` parties of whom `m` hold a piece, and the bound at the advantage `x` of the forger. -/
def wholeRoot : ℝ := proofRoot q d h (2 ^ 5 * M) (N * n.Qa) + poolRoot q d (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr +
  rootTerm (lowered n M) (lowGains q d h M) m
def wholePlain : ℝ := proofPlain q d h (2 ^ 5 * M) (N * n.Qa) + poolPlain q (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr +
  plainTerm (lowered n M) (lowGains q d h M) m + poolLoss { n with q := 2 ^ 25 * (2 ^ 5 * M + 1), qM := 2 ^ 5 * M } Qr N
def wholeBound (x : ℝ) : ℝ := (√(bound (lowered n M) (lowGains q d h M) m x + wholePlain n Qr q d h M N m) + wholeRoot n Qr q d h M N m) ^ 2
/-- The code of `realize`, and the layer that holds the adversary's own oracles. -/
def realizer : _root_.Quantum.Code ((types Γ).Pub × (Party Γ.ρ → Option (scheme₂ Γ).State)) (Move.Reply (S := scheme₂ Γ)) (Forgery (types Γ)) (Handed Γ)
    (Move.Reply (S := scheme Γ)) (Forgery (types Γ)) where
  σ := Public × Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ
  first x := let pair (i l) := if l ∈ C then (x.2 l).elim 0 (·.2.2.pair i) else 0
    pure ((x.1, fun i => (x.2 i).map (·, fun _ => none)), x.1.1, ⟨x.1, C.toList.map .corrupt⟩,
      fun i => ((x.1.1, {}, { key := ⟨0, 0⟩, pair := pair i }), fun _ => none), {})
  host x s := (fun r => (r.1, s.1, r.2)) <$> standing C n.Qa n.Qs Qr s.1 x s.2
  last f _ := pure f
def holding' {I Q α : Type} {R : Q → Type} : Layer I (Two R V) α I R α := ⟨Unit, Z, V, ν, fun i => pure (i, ()), fun x s => (·, s) <$> call x, fun a _ => pure a⟩
/-- The run of the circuit that `WholeSolvers` names, with its private oracles drawn aside. -/
def wholeCircuit (J β : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (i : J) : P β :=
  let L := (holding' (stackedLaw ν)).comp ((plain (realizer n Qr C)).comp (solver (lowered n M) C U j pre last))
  aside L.ν (((stacked n Qr C 𝒜).through L).shadow i)
open JointTest.Quantum (firstKnown firstMoved lastCheck lastTarget) in
/-- The advantages in `hardness`, for solvers that `run` makes from their first and last steps. -/
def hardnessBy (run : ∀ J β : Type, (J → PMF (Deal Γ.ρ × Public)) → (Bytes × Sig → Public → P β) → J → P β) : ℝ :=
  let target (known : PMF (Deal Γ.ρ)) := World.rom.stmsis65 (curry (run _ _ (firstKnown known) lastTarget))
  if Γ.ρ.T = Γ.ρ.N then
    let known := (shownDeal U).map (·.1)
    World.rom.mlwe (gauss₂ 7.2 1.475) (curry (run _ _ (firstMoved known Deal.secret) lastCheck)) + target known
  else
    let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
    let moved (y : Pair × Public) := (toOpen U y.1).map fun o => (o.1, y.2.1, y.2.2 + image y.2.1.2 o.2)
    (1 + 2⁻¹ ^ 16) * (gridMlwe σ (fun r a b => run _ _ moved lastCheck (r, a, b)) + target (do let x ← onGrid σ; (·.1) <$> toOpen U x.1))
end Layers
/-- A claim for all settings that fit, and all adversaries with `q` slots in `d` layers, `h` classical calls of oracles and `M` other moves. -/
def Stacked (claim : ∀ (Γ : Setting) (_ : Numbers) (_Qr : ℕ) (_ : Finset (Party Γ.ρ)) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ) (Z : Type) (V : Z → Type)
    (_ : (z : Z) → PMF (V z)) (_ : Quantal (scheme₃ Γ) V) (_q _d _h _M : ℕ), Prop) : Prop :=
  ∀ Γ n Qr C U j Z V [∀ z, Countable (V z)] ν 𝒜 q d h M, Γ.Fits n → Γ.R.Tame → C ⊆ U.1 → Quantal.Counts 𝒜 q d h M → claim Γ n Qr C U j Z V ν 𝒜 q d h M
/-- **Unforgeability over ideal coins**, down to key-only forgery, and to SelfTargetMSIS with MLWE, which is grid MLWE at `T < N`. -/
def Unforgeable : Prop := Stacked fun Γ n Qr C U j _ _ ν 𝒜 q d h M => let B := wholeForger n Qr C U j ν 𝒜 M
  advantage₃ C n Qr (𝒜.plays ν) ≤ wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m (keyOnly (shownDeal U) B) ∧
  advantage₃ C n Qr (𝒜.plays ν) ≤ wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m (hardness U B)
/-- **The solvers keep the adversary's slots and layers.** Around the adversary with both databases, a solver makes at most two calls a slot, of which at most one is a call
of `H`. The count of classical calls holds those of private oracles. `Statement/Born` reads the chances of these circuits. The claim holds for all first and last steps, so it speaks of cost only for named ones. -/
def WholeSolvers : Prop := Stacked fun Γ n Qr C U j _ _ ν 𝒜 q d h M => ∀ (J β : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (e : ℕ),
  (∀ r k, Law.Calls (fun _ => true) (last r k) e) → let ℬ := stacked n Qr C 𝒜
  let L := (holding' (stackedLaw ν)).comp ((plain (realizer n Qr C)).comp (solver (lowered n M) C U j pre last)); let all (_ : Bytes ⊕ L.Z) := true
  L.run ℬ.shadow = JointTest.Quantum.solver n.counts pre last (player (lowered n M) C U j (realize C n.Qa n.Qs Qr (ℬ.plays (stackedLaw ν)))) ∧
  (ℬ.through L).Within all (fun f => Law.Plain all f 2 ∧ Law.Calls Sum.isLeft f 1) q d (2 * h + 2 ^ 33 * (M + 1) + (64 * (n.L + 1) + 2) * n.Qa + e) ∧
  ∀ i, Same (L.run ℬ.shadow i) (aside L.ν ((ℬ.through L).shadow i))
open JointTest.Quantum (lastPair lastCheck lastTarget) in
/-- **The forger and the solvers in `hardness` are such circuits.** Their last steps make 0, 4 and 3 calls. -/
def WholeNamed : Prop := Stacked fun Γ n Qr C U j _ _ ν 𝒜 _ _ _ M => let B := wholeForger n Qr C U j ν 𝒜 M; let run := wholeCircuit n Qr C U j ν 𝒜 M
  keyOnly (shownDeal U) B = keyOnly (shownDeal U) (curry (run _ _ .pure lastPair)) ∧ hardness U B = hardnessBy U run ∧
  ∀ r k, let all (_ : Bytes) := true; Law.Calls all (lastPair r k) 0 ∧ Law.Calls all (lastCheck r k) 4 ∧ Law.Calls all (lastTarget r k) 3
/-- **Where the bound is void**: from `d q = 2¹⁹⁰` on, and at each depth from `2¹²⁵` calls of either kind on. There `Unforgeable` holds for no reason. -/
def WholeVoid : Prop := ∀ (Γ : Setting) (n : Numbers) (Qr q d h M : ℕ) (x : ℝ), Γ.Fits n → 0 ≤ x → 2 ^ 190 ≤ d * q ∨ 2 ^ 125 ≤ q + h →
  1 ≤ wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m x
/-- **Who is covered.** Each game of this file answers an oracle call by that one call, on tables that can be drawn whole, so the chance of the program is the chance by Born's
rule (`Quantum.Serve`, `Quantum.Born`). Each classical adversary is a quantum one with no query. -/
def WholeMet : Prop := ∀ Γ : Setting, Tabled (world₃ Γ).env (fun _ => true) ∧
  (∀ (D : Draws Γ.ρ Γ.R) oneKey k, Tabled (.random (All.protocol D oneKey k).ν) fun _ => true) ∧
  ∀ (O : Type) (RO : O → Type) (S : Scheme (types Γ) O RO), (∀ N : Model S, Law.Pointwise Move.isOracle (fun _ => true) 1 N.answer) ∧
    ∀ (A : Adversary S (Forgery (types Γ))) h M, (∀ x, Law.Calls Move.isOracle (A x) h ∧ Law.Calls (!·.isOracle) (A x) M) →
      ∃ 𝒜 : Quantal S Nothing, 𝒜.plays (fun _ => .pure ()) = A ∧ 𝒜.Counts 0 0 h M
/-- **How to read a bound in root form.** -/
def Reading : Prop := ∀ p r x e : ℝ, 0 ≤ p → 0 ≤ r + e → 0 ≤ x → (Near p r x e ↔ p ≤ r + e + 2 * x * √(r + e) + x ^ 2)

/-! ## Seeds and samplers -/
section Outer
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} (C : Finset (Party Γ.ρ))
/-- How the reduction answers: the oracles of the deal from the table `T` or from a private copy, and all else by passing it on. -/
def unseeding : (x : Move (All.protocol D oneKey k).scheme ⊕ Z) → ((z : Ora₄ Γ.ρ) → Option z.Ans) →
    Prog (Move D.scheme ⊕ Z ⊕ Ora₄ Γ.ρ) (Two Move.Reply (Two V Ora₄.Ans)) (Two Move.Reply V x × ((z : Ora₄ Γ.ρ) → Option z.Ans)) :=
  let move (x : Move D.scheme ⊕ Z ⊕ Ora₄ Γ.ρ) := call (R := Two Move.Reply (Two V Ora₄.Ans)) x
  fun
  | .inl (.oracle (.inl y)), T => (·, T) <$> move (.inl (.oracle y))
  | .inl (.oracle (.inr z)), T => (·, T) <$> (T z).elim (move (.inr (.inr z))) pure
  | .inl (.step i run x), T => (·, T) <$> move (.inl (.step i run x))
  | .inl (.corrupt _), T => pure (none, T)
  | .inl (.ideal c x), T => (·, T) <$> move (.inl (.ideal c x))
  | .inr z, T => (·, T) <$> move (.inr (.inl z))
/-- The adversary of the game with an ideal dealer. It makes up seeds and noise keys, as `All.unseeded` does. -/
def unseeded (𝒜 : Quantal (All.protocol D oneKey k).scheme V) : Quantal D.scheme (Two V (Ora₄.Ans (ρ := Γ.ρ))) :=
  ⟨𝒜.S, 𝒜.start, fun x => .draw (Common.unif ((PieceSet Γ.ρ → B32) × (Finset (Party Γ.ρ) → B32))) fun s =>
    (𝒜.tree (x.1, fun i => (x.2 i).map (·, handed oneKey s.1 i))).serve unseeding (fun a _ => pure a)
      (written oneKey C x.1.1.1 (fun i => (x.2 i).elim ⟨0, 0⟩ (·.1.1.1.2.2.key)) s.1 s.2)⟩
/-- The same adversary against `scheme₃`, move by move, as `Draws.recast`. -/
def recast (𝒜 : Quantal D.scheme V) : Quantal (scheme₃ Γ) V :=
  let move (x : Move (scheme₃ Γ) ⊕ Z) := (·, ()) <$> call (R := Two Move.Reply V) x
  ⟨𝒜.S, 𝒜.start, fun x => (𝒜.tree (x.1, fun i => (x.2 i).map (·, {}))).serve (fun
    | .inl (.oracle y), _ => move (.inl (.oracle y)) | .inl (.step i run y), _ => move (.inl (.step i run y))
    | .inl (.ideal c y), _ => move (.inl (.ideal c y)) | .inl (.corrupt _), _ => pure (none, ()) | .inr z, _ => move (.inr z)) (fun a _ => pure a) ()⟩
end Outer
/-- The two terms for seeds, with at most `k` deals. One step hides the seeds and keys of all deals. It pays for the cap `k`, where the classical loss pays for the mean `R`. -/
def seedRoot (q d k : ℕ) : ℝ := 2 * √(d * q * k / 2 ^ 256)
def seedPlain (R : ℝ) (h k N : ℕ) : ℝ := (h + k * 2 ^ (N + 2)) * k / 2 ^ 256 + (1 - 1 / R) ^ k
/-- **Seeds cost their search**, beside any draws of the signers. -/
def Seeds : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k C (n : Numbers) Qr (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] ν
  (𝒜 : Quantal (All.protocol D oneKey k).scheme V) (q d h M : ℕ), Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → 𝒜.Counts q d h M →
  Near (OnEngine.advantage (All.model D oneKey k n Qr) C (𝒜.plays ν)) (D.advantage C n Qr ((unseeded C 𝒜).plays (both ν Ora₄.law)))
    (seedRoot q d k) (seedPlain n.R h k Γ.ρ.N) ∧ (unseeded C 𝒜).Counts q d h M
/-- **Samplers cost what they cost against classical calls.** -/
def Sampled : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) e C (n : Numbers) Qr (Z : Type) (V : Z → Type) ν (𝒜 : Quantal P.draws.scheme V) (q d h M : ℕ),
  Γ.ρ ∈ rows → Γ.Δ.Sound n.R → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → 𝒜.Counts q d h M →
  P.draws.advantage C n Qr (𝒜.plays ν) ≤ redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (advantage₃ C n Qr ((recast 𝒜).plays ν)) ∧
    (recast 𝒜).Counts q d h M
/-- **Pool, sessions and seeds in numbers**, for `2¹²⁸` queries in `2⁶⁴` layers, `2⁹⁶` classical calls, `2⁷²` moves and attempts, `2⁶⁴` first steps of pools and 256
deals that pass at least a third of the time. The second bound holds the check of links, `2 Qr/P³`. In the join the factor and the power for samplers stand between the terms for seeds
and the others. -/
def LayerSizes : Prop := ∀ (n : Numbers), ∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 64, ∀ h ≤ 2 ^ 96, ∀ M ≤ 2 ^ 72, ∀ N ≤ 20, ∀ m ≤ 7, ∀ Qr ≤ 2 ^ 64, n.Qa ≤ 2 ^ 72 →
  1 ≤ n.R → n.R ≤ 3 → let v := lowGains q d h M; let n' := lowered n M
  (poolRoot q d (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr + rootTerm n' v m + seedRoot q d 256) ^ 2 ≤ 1 / 2 ^ (51.5 : ℝ) ∧
  poolPlain q (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr + plainTerm n' v m + seedPlain n.R h 256 N +
    poolLoss { n with q := 2 ^ 25 * (2 ^ 5 * M + 1), qM := 2 ^ 5 * M } Qr N ≤ 1 / 2 ^ 62

end Glaze.Game.Quantum
