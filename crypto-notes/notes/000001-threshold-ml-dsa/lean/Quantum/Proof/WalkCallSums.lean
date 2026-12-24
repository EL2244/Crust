import Quantum.Proof.WalkDefs
/-! # First classical calls: identities of sums

A first classical call at the cell j measures its value. Before the call the cell stands at the angle pi/2, and after it
at 0. These lemmas write the potentials before and after the call as sums over the rest E of the database, as the proof
of call_pot of Quantum.Proof.Compressed.LiftCall does, and give the two inequalities on finite sums that the calls' bounds use. -/
noncomputable section
open Classical Finset
open scoped ComplexConjugate
namespace Common.Walk
open Compressed
variable {C V B : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B]

/-- Minkowski's inequality for finite sums of squares. -/
theorem sum_sq_add_le {ι : Type} (s : Finset ι) (x y : ι → ℝ) :
    ∑ i ∈ s, (x i + y i) ^ 2 ≤ (√(∑ i ∈ s, x i ^ 2) + √(∑ i ∈ s, y i ^ 2)) ^ 2 := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt s x y
  have e : ∑ i ∈ s, (x i + y i) ^ 2 = ∑ i ∈ s, x i ^ 2 + 2 * ∑ i ∈ s, x i * y i + ∑ i ∈ s, y i ^ 2 := by
    simp only [add_sq, sum_add_distrib, mul_sum]; congr 1; congr 1; exact sum_congr rfl fun i _ => by ring
  have hx : 0 ≤ ∑ i ∈ s, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hy : 0 ≤ ∑ i ∈ s, y i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [e, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith

/-- Items of the form (sqrt a + c)^2 + t, with a + t at most R + e, add up in roots. -/
theorem sum_items {ι : Type} (s : Finset ι) (L R a t c e : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hc : ∀ i ∈ s, 0 ≤ c i) (h1 : ∀ i ∈ s, L i ≤ (√(a i) + c i) ^ 2 + t i) (h2 : ∀ i ∈ s, a i + t i ≤ R i + e i) :
    √(∑ i ∈ s, L i) ≤ √(∑ i ∈ s, R i + ∑ i ∈ s, e i) + √(∑ i ∈ s, c i ^ 2) := by
  have k1 : ∀ i ∈ s, L i ≤ (√(a i + t i) + c i) ^ 2 := fun i hi => by
    have h := h1 i hi
    have s1 : √(a i) ≤ √(a i + t i) := Real.sqrt_le_sqrt (by linarith [ht i hi])
    have s2 := Real.sq_sqrt (ha i hi)
    have s3 := Real.sq_sqrt (add_nonneg (ha i hi) (ht i hi))
    nlinarith [hc i hi, Real.sqrt_nonneg (a i), mul_le_mul_of_nonneg_left s1 (hc i hi)]
  have k2 := sum_sq_add_le s (fun i => √(a i + t i)) c
  have k3 : ∑ i ∈ s, √(a i + t i) ^ 2 ≤ ∑ i ∈ s, R i + ∑ i ∈ s, e i := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => by rw [Real.sq_sqrt (add_nonneg (ha i hi) (ht i hi))]; exact h2 i hi
  have k4 : √(∑ i ∈ s, √(a i + t i) ^ 2) ≤ √(∑ i ∈ s, R i + ∑ i ∈ s, e i) := Real.sqrt_le_sqrt k3
  have k5 : ∑ i ∈ s, L i ≤ (√(∑ i ∈ s, R i + ∑ i ∈ s, e i) + √(∑ i ∈ s, c i ^ 2)) ^ 2 := by
    refine (sum_le_sum k1).trans (k2.trans ?_)
    gcongr
  exact Real.sqrt_le_iff.mpr ⟨by positivity, k5⟩

/-- The amplitude of the value u at the cell j once the cell stands at the angle 0. -/
def turned (Rc : DB C V) (j : C) (Ψ : St B C V) (b : B) (E : DB C V) (u : V) : ℂ :=
  comp (Function.update (angle Rc) j 0) (Ψ b) (E.put j u)

omit [Nonempty V] [Fintype B] in
/-- The part on the empty symbol is the sum of the turned amplitudes over the root of the size of V. -/
theorem comp_empty (Rc : DB C V) (j : C) (hj : Rc j = none) (Ψ : St B C V) (b : B) (E : DB C V) (hE : E j = none) :
    comp (angle Rc) (Ψ b) E = (∑ u, turned Rc j Ψ b E u) / (√(Fintype.card V) : ℝ) := by
  have hθ : angle Rc j = Real.pi / 2 := by simp [angle, hj]
  have := comp_split (angle Rc) (Ψ b) E j none
  rw [← hE, Function.update_eq_self, hE] at this
  simp only [turned, this, hθ, cell, Real.sin_pi_div_two, sum_div]
  exact sum_congr rfl fun u _ => by push_cast; ring

omit [Nonempty V] [Fintype B] in
/-- A held value is the turned amplitude less its mean. -/
theorem comp_held (Rc : DB C V) (j : C) (hj : Rc j = none) (Ψ : St B C V) (b : B) (E : DB C V) (u : V) :
    comp (angle Rc) (Ψ b) (E.put j u) = turned Rc j Ψ b E u - (∑ u, turned Rc j Ψ b E u) / Fintype.card V := by
  have hθ : angle Rc j = Real.pi / 2 := by simp [angle, hj]
  have := comp_split (angle Rc) (Ψ b) E j (some u)
  simp only [turned, DB.put, this, hθ, cell, Real.cos_pi_div_two, sum_div] at this ⊢
  push_cast
  simp only [sub_mul, sum_sub_distrib, apply_ite Complex.ofReal]
  congr 1
  · simp
  · exact sum_congr rfl fun u _ => by ring

omit [Nonempty V] in
/-- The potential after the call. -/
theorem pot_after (om' : V → DB C V → ℝ) (Rc : DB C V) (j : C) (Ψ : St B C V) :
    ∑ v, pot (om' v) (Rc.put j v) (cut j v Ψ) =
      ∑ b, ∑ E : DB C V, if E j = none then ∑ u, om' u (E.put j u) * ‖turned Rc j Ψ b E u‖ ^ 2 else 0 := by
  have hput : ∀ (E : DB C V) u, E.put j u j = some u := fun E u => by simp [DB.put]
  simp only [pot, Compressed.rho, mul_sum, angle_put]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset V)) (t := (univ : Finset B))]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_split j]
  refine sum_congr rfl fun E _ => ?_
  have cc := fun v D => comp_cut (Function.update (angle Rc) j 0) (Ψ b) j v (by simp) D
  split_ifs with hE
  · simp only [show ∀ v, cut j v Ψ b = fun h => if h j = v then Ψ b h else 0 from fun _ => rfl, cc, hE, hput]
    simp only [reduceCtorEq, if_false, norm_zero, Option.some.injEq]
    rw [sum_eq_zero (fun _ _ => by simp), zero_add]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single u (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
    simp [turned]
  · rfl

omit [Nonempty V] in
/-- The potential before the call. -/
theorem pot_before (om : DB C V → ℝ) (Rc : DB C V) (j : C) (Ψ : St B C V) :
    pot om Rc Ψ = ∑ b, ∑ E : DB C V, if E j = none then om E * ‖comp (angle Rc) (Ψ b) E‖ ^ 2 +
      ∑ u, om (E.put j u) * ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 else 0 := by
  simp only [pot, Compressed.rho, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_split j _

omit [Nonempty V] in
/-- The weight of the held values in L, as a sum over the rest of the database. -/
theorem weight_eq (Rc : DB C V) (j : C) (L : DB C V → Set V) (Ψ : St B C V) :
    weight Rc j L Ψ = ∑ b, ∑ E : DB C V, if E j = none then
      ∑ u, (if u ∈ L E then ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 else 0) else 0 := by
  unfold weight
  refine sum_congr rfl fun b _ => sum_congr rfl fun E _ => ?_
  split_ifs with hE
  · exact sum_congr rfl fun u _ => by simp [hE]
  · exact sum_eq_zero fun u _ => by simp [hE]

/-- Where the turned amplitudes are not all zero, the rest of the database holds the record and is loose. -/
theorem rest_ok (Rc : DB C V) (j : C) (hj : Rc j = none) (U : ℕ) (Ψ : St B C V) (hA : Agrees Rc Ψ) (hT : Thin Rc U Ψ)
    (b : B) (E : DB C V) (hE : E j = none) (u0 : V) (hu0 : turned Rc j Ψ b E u0 ≠ 0) : Rc.Within E ∧ Loose Rc E U := by
  obtain ⟨D, d1, d2⟩ := comp_support (angle Rc) _ {j}
    (fun c hc => by rw [Function.update_of_ne (by simpa using hc)]) _ _ hu0
  have d3 : ∀ c, c ≠ j → D c = E c := fun c hc => by
    rw [d2 c (by simpa using hc), DB.put, Function.update_of_ne hc]
  refine ⟨fun c u hc => ?_, ?_⟩
  · rw [← d3 c (by rintro rfl; simp [hj] at hc)]
    refine within_of_rho hA D (fun h => d1 ?_) c u hc
    simpa using (sum_eq_zero_iff_of_nonneg fun b _ => by positivity).mp h b (mem_univ b)
  · refine le_trans (Set.encard_le_encard fun c hc => ?_) (hT.at b D d1)
    exact ⟨by rw [d3 c (by rintro rfl; exact hc.1 hE)]; exact hc.1, hc.2⟩
end Common.Walk
