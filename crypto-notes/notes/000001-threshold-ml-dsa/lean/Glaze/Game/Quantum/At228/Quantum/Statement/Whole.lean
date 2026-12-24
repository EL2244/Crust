import Glaze.Game.Quantum.Statement.Pool
import Glaze.Game.Quantum.At228.Quantum.Statement.Argument
import Glaze.Game.Quantum.At228.Statement.All
import Glaze.Game.Quantum.Statement.Whole

/-! # Glaze against calls in superposition: three layers, seeds and samplers, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Quantum/Statement/Whole`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here.

* The argument adds about `d q 2^-224.7`, and `1440 s³/2⁵¹²` for `s` calls of either kind. So the bound is void from `d q = 2²²⁵` on, and at each depth from `2¹⁶⁸` calls on (`WholeVoid`).
  This is near `2^112.4` queries at full depth and `2^160.7` in `2⁶⁴` layers. At `2¹²⁸` queries in `2⁹⁶` layers the term is `2^-0.7`.
* At `q = 2¹²⁸` and `d = 2⁶⁴` the argument costs `2^-32.7`, and pool, sessions and seeds cost `2^-51.5` (`LayerSizes`).
* The key-only term is not bounded here. A search among the challenges of ML-DSA-65 has a chance near `d q 2⁻²²⁵`, by estimate, which is `2⁻³³` at these counts.
  With its factor this term leads, and the solver's counts in the usual model raise it by 2 to 4 bits.
* SelfTargetMSIS has two calls of `H`. The step to the form with one oracle loses `2⁻³²` at `q = 2¹¹⁶`, is void from `2¹²⁷` on, and takes a solver with no private oracle.
* With no query and `2¹²⁸` classical calls the argument costs `2^-98.7` here, and the pool `2⁻⁶¹` at `Qr = 2⁶⁴`. The classical claims (`Statement/Whole`, `All`) are sharper there. -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Mine₂ Quantal both bound clerked forger hardnessBy holding' lowGains lowered plain plainTerm player poolPlain poolRoot realizer rootTerm seedPlain seedRoot solver)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Mine₂
export Glaze.Game.Quantum.Mine₂ (law)
end Glaze.Game.At228.Quantum.Mine₂
namespace Glaze.Game.At228.Quantum.Quantal
export Glaze.Game.Quantum.Quantal (Counts)
end Glaze.Game.At228.Quantum.Quantal
noncomputable section
namespace Glaze.Game.At228.Quantum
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
/-- The key-only forger. -/
def wholeForger : Deal Γ.ρ → Public → P (Bytes × Sig) :=
  forger (lowered n M) C U j (realize C n.Qa n.Qs Qr ((stacked n Qr C 𝒜).plays (stackedLaw ν)))
/-- The terms of the three layers in root form, for `N` parties of whom `m` hold a piece, and the bound at the advantage `x` of the forger. -/
def wholeRoot : ℝ := proofRoot q d h (2 ^ 5 * M) (N * n.Qa) + poolRoot q d (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr +
  rootTerm (lowered n M) (lowGains q d h M) m
def wholePlain : ℝ := proofPlain q d h (2 ^ 5 * M) (N * n.Qa) + poolPlain q (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr +
  plainTerm (lowered n M) (lowGains q d h M) m + poolLoss { n with q := 2 ^ 25 * (2 ^ 5 * M + 1), qM := 2 ^ 5 * M } Qr N
def wholeBound (x : ℝ) : ℝ := (√(bound (lowered n M) (lowGains q d h M) m x + wholePlain n Qr q d h M N m) + wholeRoot n Qr q d h M N m) ^ 2
/-- The run of the circuit that `WholeSolvers` names, with its private oracles drawn aside. -/
def wholeCircuit (J β : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (i : J) : P β :=
  let L := (holding' (stackedLaw ν)).comp ((plain (realizer n Qr C)).comp (solver (lowered n M) C U j pre last))
  aside L.ν (((stacked n Qr C 𝒜).through L).shadow i)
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
/-- **Where the bound is void**: from `d q = 2²²⁵` on, and at each depth from `2¹⁶⁸` calls of either kind on. There `Unforgeable` holds for no reason. -/
def WholeVoid : Prop := ∀ (Γ : Setting) (n : Numbers) (Qr q d h M : ℕ) (x : ℝ), Γ.Fits n → 0 ≤ x → 2 ^ 225 ≤ d * q ∨ 2 ^ 168 ≤ q + h →
  1 ≤ wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m x
/-- **Who is covered.** Each game of this file answers an oracle call by that one call, on tables that can be drawn whole, so the chance of the program is the chance by Born's
rule (`Quantum.Serve`, `Quantum.Born`). Each classical adversary is a quantum one with no query. -/
def WholeMet : Prop := ∀ Γ : Setting, Tabled (world₃ Γ).env (fun _ => true) ∧
  (∀ (D : Draws Γ.ρ Γ.R) oneKey k, Tabled (.random (All.protocol D oneKey k).ν) fun _ => true) ∧
  ∀ (O : Type) (RO : O → Type) (S : Scheme (types Γ) O RO), (∀ N : Model S, Law.Pointwise Move.isOracle (fun _ => true) 1 N.answer) ∧
    ∀ (A : Adversary S (Forgery (types Γ))) h M, (∀ x, Law.Calls Move.isOracle (A x) h ∧ Law.Calls (!·.isOracle) (A x) M) →
      ∃ 𝒜 : Quantal S Nothing, 𝒜.plays (fun _ => .pure ()) = A ∧ 𝒜.Counts 0 0 h M

/-! ## Seeds and samplers -/
section Outer
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} (C : Finset (Party Γ.ρ))
/-- How the reduction answers: the oracles of the deal from the table `T` or from a private copy, and all else by passing it on. -/
def unseeding : (x : Move (All.protocol D oneKey k).scheme ⊕ Z) → ((z : Ora₄ Γ.ρ) → Option z.Ans) →
    Prog (Move (Draws.scheme D) ⊕ Z ⊕ Ora₄ Γ.ρ) (Two Move.Reply (Two V Ora₄.Ans)) (Two Move.Reply V x × ((z : Ora₄ Γ.ρ) → Option z.Ans)) :=
  let move (x : Move (Draws.scheme D) ⊕ Z ⊕ Ora₄ Γ.ρ) := call (R := Two Move.Reply (Two V Ora₄.Ans)) x
  fun
  | .inl (.oracle (.inl y)), T => (·, T) <$> move (.inl (.oracle y))
  | .inl (.oracle (.inr z)), T => (·, T) <$> (T z).elim (move (.inr (.inr z))) pure
  | .inl (.step i run x), T => (·, T) <$> move (.inl (.step i run x))
  | .inl (.corrupt _), T => pure (none, T)
  | .inl (.ideal c x), T => (·, T) <$> move (.inl (.ideal c x))
  | .inr z, T => (·, T) <$> move (.inr (.inl z))
/-- The adversary of the game with an ideal dealer. It makes up seeds and noise keys, as `All.unseeded` does. -/
def unseeded (𝒜 : Quantal (All.protocol D oneKey k).scheme V) : Quantal (Draws.scheme D) (Two V (Ora₄.Ans (ρ := Γ.ρ))) :=
  ⟨𝒜.S, 𝒜.start, fun x => .draw (Common.unif ((PieceSet Γ.ρ → B32) × (Finset (Party Γ.ρ) → B32))) fun s =>
    (𝒜.tree (x.1, fun i => (x.2 i).map (·, handed oneKey s.1 i))).serve unseeding (fun a _ => pure a)
      (written oneKey C x.1.1.1 (fun i => (x.2 i).elim ⟨0, 0⟩ (·.1.1.1.2.2.key)) s.1 s.2)⟩
/-- The same adversary against `scheme₃`, move by move, as `Draws.recast`. -/
def recast (𝒜 : Quantal (Draws.scheme D) V) : Quantal (scheme₃ Γ) V :=
  let move (x : Move (scheme₃ Γ) ⊕ Z) := (·, ()) <$> call (R := Two Move.Reply V) x
  ⟨𝒜.S, 𝒜.start, fun x => (𝒜.tree (x.1, fun i => (x.2 i).map (·, {}))).serve (fun
    | .inl (.oracle y), _ => move (.inl (.oracle y)) | .inl (.step i run y), _ => move (.inl (.step i run y))
    | .inl (.ideal c y), _ => move (.inl (.ideal c y)) | .inl (.corrupt _), _ => pure (none, ()) | .inr z, _ => move (.inr z)) (fun a _ => pure a) ()⟩
end Outer
/-- **Seeds cost their search**, beside any draws of the signers. -/
def Seeds : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k C (n : Numbers) Qr (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] ν
  (𝒜 : Quantal (All.protocol D oneKey k).scheme V) (q d h M : ℕ), Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → 𝒜.Counts q d h M →
  Near (OnEngine.advantage (All.model D oneKey k n Qr) C (𝒜.plays ν)) ((Draws.advantage D) C n Qr ((unseeded C 𝒜).plays (both ν Ora₄.law)))
    (seedRoot q d k) (seedPlain n.R h k Γ.ρ.N) ∧ (unseeded C 𝒜).Counts q d h M
/-- **Samplers cost what they cost against classical calls.** -/
def Sampled : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) e C (n : Numbers) Qr (Z : Type) (V : Z → Type) ν (𝒜 : Quantal (Draws.scheme P.draws) V) (q d h M : ℕ),
  Γ.ρ ∈ rows → Γ.Δ.Sound n.R → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → 𝒜.Counts q d h M →
  (Draws.advantage P.draws) C n Qr (𝒜.plays ν) ≤ redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (advantage₃ C n Qr ((recast 𝒜).plays ν)) ∧
    (recast 𝒜).Counts q d h M

end Glaze.Game.At228.Quantum
