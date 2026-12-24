import QuantumEngine.DeciderBound
import QuantumEngine.RealisationIndependence
/-! decider_bound; main_bound with δ_W; off_set_unit; independence of the realisation; a second instance.
Definitions used: Dc, ΨD, priorD, findD, Decider, sure, dc, WD, AdvD, engK, Ex, NamedToy. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding QueryEngine Classical
noncomputable section
namespace EngineResults
variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- For a unit vector x off S. -/
theorem off_set_unit {B Y : Type} [Fintype B] [Fintype Y] [DecidableEq Y] [Nonempty Y] (ℓ : Lens B (Option Y)) (S : Finset Y)
    {O : Reg B ℂ →ₗ[ℂ] Reg B ℂ} (u : Uni O) (c : ∀ p : Option Y → Prop, Commute (pj fun b => p (ℓ.get b)) O) (x : Reg B ℂ)
    (hx : ‖x‖ ^ 2 = 1) (z : pj (fun b => ∃ y ∈ S, ℓ.get b = some y) x = 0) :
    ‖pj (fun b => ∃ y ∈ S, ℓ.get b = some y) ((ℓ.op sw * O * ℓ.op sw : Reg B ℂ →ₗ[ℂ] Reg B ℂ) x)‖ ^ 2
      ≤ 8 * (S.card / Fintype.card Y) := cell_set ℓ S u c x hx z
/-- Cut depends on the effect only, and Amp from any unit vector s with the good part cut ψ has the law of Entry. -/
theorem realisation {P : EP} (h : P.Hyp) {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (a : ι† ∘ₗ ι = 1) (b : Proj Y) :
    (∀ (ι' : E →ₗ[ℂ] G) Y', ι'† ∘ₗ ι' = 1 → Proj Y' → ι'† ∘ₗ Y' ∘ₗ ι' = ι† ∘ₗ Y ∘ₗ ι →
      cut ι' Y' P.θ1 P.θ2 P.N P.n = cut ι Y P.θ1 P.θ2 P.N P.n) ∧
    ∀ (ψ : E) (rest : ℂ) (s : G) (κ : E →ₗ[ℂ] G) (f : E → ℝ), ‖ψ‖ ^ 2 + ‖rest‖ ^ 2 = 1 → ‖s‖ = 1 → PIso κ →
      κ† s = cut ι Y P.θ1 P.θ2 P.N P.n ψ → (∀ (a : ℂ) x, f (a • x) = ‖a‖ ^ 2 * f x) → ∀ c,
      (ampP s κ P.m P.C).ex (fun _ x => f x) c = (P.entry ι Y ψ rest).ex (fun _ x => f x) c :=
  ⟨fun _ _ a' b' e => cut_indep a b a' b' e _ _ _ _, fun _ _ _ _ f u hs hκ e => entry_indep h a b u hs hκ e f⟩

variable {σ : Sig} {Key An : Type} [Fintype Key] [Fintype An] {π : Key → ℝ} {I : Key → Inst σ} {Φ : FPar}
  {n lb m r t : ℕ} {cm : ℕ → ℝ} (n0 : 0 < n) (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {B Cd Ch Cf X : ℝ}
  (f1 : ∀ k, (I k).P.F1 (I k).φ ≤ B) (a : AdvIn π I cm r n Cd Ch)
include n0 π0 π1 f1 a in
/-- main_bound when W fails on labels with E Σ⟨Π_u⟩ ≤ n δ_W. -/
theorem main_bound_delta_w {η eT ω0 δW : ℝ} (o : ∀ k, (I k).Ok cm Φ r n t lb η) (r0 : 0 < r) {Q : EP} (hQ : Q.Hyp)
    (hν : Q.ν = Φ.ν) (c0 : 0 < 1 - Q.e2 - (η + Φ.ζ)) (hC : 1 ≤ Q.C) (ω : 0 ≤ ω0)
    (hm : 1 ≤ 2 * ((1 - Q.δ) ^ 2 * (ω0 / n)) * Q.m ^ 2)
    (hδ : 4 * Q.C * Q.m ^ 2 * Q.ν * Q.δ ^ 2 ≤ (1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C) * ω0)
    (Θ bad : ∀ k, (I k).M.U → Prop) (he : ∑ k, π k * (I k).P.eT (I k).φ (Θ k) ≤ eT)
    (w : ∀ k u, pj ((I k).M.occ u) (I k).φ ≠ 0 → ¬ bad k u → (I k).M.W u) (hb : ∑ k, π k * ((I k).b (bad k) / n) ≤ δW)
    (c : AdvRun π I Φ lb (fun k => (I k).amp Φ Q n) Cf X) :
    ∑ k, π k * (I k).p (Θ k) ≤ (B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + eT) / Q.e1 + ω0
      + (ω0 + (Φ.J / 2 * (lb * Cf) + X + 4 * Q.C * Q.m ^ 2 * δW) / ((1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C))) :=
  main_amp_bound_bad o π0 π1 n0 f1 a hQ hν r0 c0 he w hb hC ω hm hδ c
variable {D : ∀ k, Decider G (I k).M An} (o : ∀ k, (I k).Ok cm Φ r n t lb 0) (hm : 0 < m)
include o n0 hm
theorem decider_programs (k : Key) :
    (grid Φ.J lb (((I k).engK Φ).game (((I k).engK Φ).priorD ((I k).dc (D k)) n m))).Valid (I k).M.h ∧
    ∀ c, (((I k).engK Φ).findD ((I k).dc (D k)) n m).wt c ≤ ‖c‖ ^ 2 :=
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  ⟨grid_valid (Eng.game_valid (o k).engK (Eng.priorD_le (M := (I k).engK Φ) _ n1 (o k).wt hm)),
    Eng.findD_wt (M := (I k).engK Φ) _ n1 (o k).wt hm (o k).engK⟩
variable (nv : ∀ k u, (I k).M.valid u = ∅) (w : ∀ k, (I k).WD (D k)) (c : AdvD π I D Φ n lb m Cf X)
include π0 π1 f1 a nv w c
/-- decider_bound, for Θ the labels on which the flag is raised surely.  B bounds the term of f1_bound_free, X the chance of a collision of h. -/
theorem decider_bound {α : ℝ} (e : α = (4 * m ^ 2 - 1) / (3 * n)) (a1 : α ≤ 1 / 4) :
    (1 - Φ.ζ) * (1 - 1.1 * α) * ∑ k, π k * (I k).p (D k).sure
      ≤ B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + (Φ.J / 2 * (lb * Cf) + 4 * X) / α :=
  decider_mean_signed o π0 π1 n0 f1 a nv w hm c e a1
/-- decider_bound with no key; it bounds b ≥ p. -/
theorem decider_bound_fixed [Unique Key] {ω0 : ℝ} (hω : n ≤ 2 * ω0 * m ^ 2)
    (c0 : 0 < 1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X)) :
    (I default).b (D default).sure
      ≤ max ω0 ((B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch)) / (1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X))) :=
  decider_mean_nokey o π0 π1 n0 f1 a nv w hm c hω c0
omit o n0 hm π0 π1 f1 a nv w c

/-- A use gives an instance and the bound B on the term of f1_bound_free for the theorems above. -/
theorem use_instance {W X Y Pt K Rs Pl : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
    [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
    [Nonempty Y] [LinearOrder X] [Nonempty Rs] {𝒯 : Two W X Y Pt (Vl K k Rs)} {pl : X → Pl} {Γ : ℕ} {β : Bg}
    {U : Use 𝒯 pl Γ β} {e cb η : ℝ} (o : U.Ok e cb η cm Φ r n t lb) : U.inst.Ok cm Φ r n t lb η ∧
      U.inst.P.F1 U.inst.φ ≤ 1.03 * (β.Lam ^ 2 * e + cb * β.res Γ (Fintype.card Y)) := ⟨o.inst, o.F1⟩
/-- Non-vacuity with a named label: a program asks a name, then the coin at the digest.  No witness exists, the bad
set S Z depends on the call Z that the point names, Θ is everything, and p is at least the density of S (some x)
less 31/N, even if all other S Z are empty. -/
theorem main_instance_named {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
    (x : X) {S : Option X → Finset (Vl K k Rs)} {ε : ℝ} (ε0 : 0 < ε)
    (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) : (NamedToy.Sl Y x S).Ok ε ∧
    ∃ (ν : QueryEngine.Num) (U : Unit → Use (toy (Y := Y) (Val := Vl K k Rs) x) (fun _ => ()) ν.Γ ν.β), ν.Γ = 1 ∧
    Full (𝒯 := fun _ => toy x) (fun _ => 1) ν U (fun _ _ => True) (fun _ _ => False) ∧
    ((S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y ≤ (U ()).inst.p fun _ => True) ∧
    ν.bound (Fintype.card Y) ≤ 1 / 4 + 103 * ε + 528 / Fintype.card Y := ⟨NamedToy.sealed x ε0 hS, NamedToy.works x ε0 hS⟩
/-- On the same run: the hypotheses of charged_bound with a charge that always passes, and of decider_bound. -/
theorem instance_second {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
    (x : X) {S : Option X → Finset (Vl K k Rs)} {ε : ℝ} (ε0 : 0 < ε)
    (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) :
    ∃ (ν' : QueryEngine.Num) (C : Charge (NamedToy.U Y x S ε)) (D : Decider ℂ (NamedToy.U Y x S ε).M Unit), C.Ok ν' ∧
    (ν'.r = 1 ∧ ν'.t = 1 ∧ ν'.lb = 1 ∧ 1.03 * (1 / 2) ≤ ν'.P.e1 ∧ ν'.second = 1 / 4 ∧ ∀ z Z b, C.N z Z b) ∧
    Second (fun _ : Unit => 1) ν' (fun _ => C.inst) (fun _ _ => False) ∧
    (NamedToy.U Y x S ε).inst.Ok ν'.cm ν'.Φ 1 4 1 1 0 ∧ (∀ u, D.sure u) ∧ (NamedToy.U Y x S ε).inst.WD D ∧
    AdvD (fun _ : Unit => 1) (fun _ => (NamedToy.U Y x S ε).inst) (fun _ => D) ν'.Φ 4 1 1 0 0 := NamedToy.works' x ε0 hS

end EngineResults
