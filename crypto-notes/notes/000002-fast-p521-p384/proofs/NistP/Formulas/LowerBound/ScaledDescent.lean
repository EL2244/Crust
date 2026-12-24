import NistP.Formulas.LowerBound.ScaledFlat
import NistP.Formulas.LowerBound.ScaledShallow
import NistP.Formulas.LowerBound.ScaledDeep

/-!
# One curve, a scale of positive weight: the descent

The result is in `NistP.Formulas.LowerBound.CurveSevenScales`.
-/
set_option maxHeartbeats 200000
namespace NistP.LowerBound.OnCurve

open Polynomial

variable {K : Type*} [Field K] {a b : K}

local notation "ι" => algebraMap K (Fn a b)
local notation "x" => fnX a b
local notation "n" => fnN a b
local notation "l" => fnL a b
local notation "f" => fnF a b
local notation "φ" => ofX a b (dX a b)
local notation "ν" => ofX a b (dN a b)
local notation "lam" => ofX a b (dL a b)
local notation "Pl" => Polynomial (Fn a b)

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hf : ∀ e : K, e ^ 3 + a * e + b ≠ 0)
variable {s : (Fn a b)[X]} (hδ : 5 ≤ s.natDegree) (hp : pole s.leadingCoeff + 4 ≤ s.natDegree) 
  (hm : InCone (C (fnN a b) * s))
include h2 h3 ha hb hf hδ hp hm

omit ha hb hf hδ hp in
theorem reach_gift_cone {k : ℕ} {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Gift s) k W) : ∀ y ∈ W, InCone y :=
  h.mem_subalgebra (B := {
    carrier := {g | InCone g}, mul_mem' := InCone.mul, add_mem' := InCone.add
    algebraMap_mem' := fun c => by
      simpa [Algebra.smul_def] using InCone.smul' (Low.cone h2 h3 (a := a) (b := b) one_mem_Low) c }) fun y hy => by
    obtain ⟨c, v, hv, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
    exact (InCone.smul' hm c).add (Low.cone h2 h3 (Low0.low hv))

theorem not_high_scaled {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Gift s) 2 W) {u₀ v₀ F : Pl} (hu₀ : u₀ ∈ W)
    (hv₀ : v₀ ∈ W) (hF : F ∈ W ⊔ Submodule.span K {u₀ * v₀}) : ¬HighS s F := by
  obtain ⟨u, hu, v, hv, w, hw, rfl, huv⟩ := step_form (reach_gift_cone h2 h3 hm h) hu₀ hv₀ hF
  clear hF hu₀ hv₀
  obtain ⟨W₁, u₂, v₂, h₁, hu₂, hv₂, rfl⟩ := h.succ_inv
  have cone₁ := reach_gift_cone h2 h3 hm h₁
  clear h
  obtain ⟨W₀, u₁, v₁, h₀, hu₁, hv₁, rfl⟩ := h₁.succ_inv
  obtain rfl := h₀.zero_inv
  have one : (1 : Pl) ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} := Submodule.mem_sup_left (one_mem_Gift s)
  by_cases both : u ∈ Gift s ⊔ Submodule.span K {u₁ * v₁} ∧ v ∈ Gift s ⊔ Submodule.span K {u₁ * v₁}
  · exact not_high_two_steps h2 h3 ha hb hf hδ hp hm (Submodule.mul_mem_mul hu₁ hv₁)
      (add_mem (Submodule.mul_mem_mul both.1 both.2) (step_le_mul one (Submodule.mul_mem_mul hu₂ hv₂) hw))
  wlog hn : u ∉ Gift s ⊔ Submodule.span K {u₁ * v₁} generalizing u v
  · rw [mul_comm u v]
    exact this v u (huv.imp (mul_comm u v ▸ ·) fun h => ⟨h.2.1, h.1, by rw [mul_comm v]; omega⟩) hv hu
      (fun h => both h.symm) fun h => both ⟨not_not.1 hn, h⟩
  by_cases low : u₂ ∈ Gift s ∧ v₂ ∈ Gift s
  · exact not_high_flat h2 h3 ha hb hf hδ hp hm (Submodule.mul_mem_mul hu₁ hv₁) (Submodule.mul_mem_mul low.1 low.2)
      hu hv hw huv
  have n₁ : u₁ * v₁ ∉ Gift s := fun m => by
    rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m)] at hu₂ hv₂
    exact low ⟨hu₂, hv₂⟩
  wlog n₂ : u₂ ∉ Gift s generalizing u₂ v₂
  · rw [mul_comm u₂ v₂] at hu hv hw
    exact this v₂ u₂ hv₂ hu₂ hw hu hv (fun h => low h.symm) fun h => low ⟨not_not.1 n₂, h⟩
  rcases Nat.lt_or_ge (u₁ * v₁).natDegree 5 with four | five
  · have z : ∀ {y y' : Pl}, y ∈ Gift s → y * y' ≠ 0 → (y * y').natDegree < 5 → y ∈ Low0 a b := fun {y y'} hy h0 hd => by
      obtain ⟨c, r, hr, rfl⟩ := (@mem_step K _ Pl _ _ _ _ _).1 hy
      by_cases hc : c = 0
      · rwa [hc, zero_smul, zero_add]
      · have d := (top_smul hc (C n * s)).1
        rw [natDegree_C_mul (fnN_ne_zero h2)] at d
        have := hr.1
        rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), (top_add (by omega)).1] at hd
        omega
    have p0 : u₁ * v₁ ≠ 0 := fun h0 => n₁ (h0 ▸ zero_mem _)
    exact not_high_shallow h2 h3 ha hb hf hδ hp hm (z hu₁ p0 four) (z hv₁ (mul_comm u₁ v₁ ▸ p0) (mul_comm u₁ v₁ ▸ four))
      (by omega) hu₂ hv₂ hu hv hw hn huv
  · refine not_high_deep h2 h3 ha hb hf hδ hp hm hu₁ hv₁ five n₁ hu₂ hv₂ n₂ ?_ hu hv hw hn huv
    by_contra g0
    have := mul_mem_of_const (cone₁ _ hv₂) (by omega) hu₂
    rw [mul_comm u₂, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 this)] at hu
    exact hn hu

omit hm in
theorem seven_le_scaled {k : ℕ} {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (curveInputs a b) k W)
    (hX : C φ * s ^ 2 ∈ W) (hN : C ν * s ^ 3 ∈ W) (hL : C lam * s ^ 4 ∈ W) (hZ : C n * s ∈ W) : 7 ≤ k := by
  have hm := h.reachSum.inCone h2 h3 _ hZ
  obtain ⟨j, V, rfl, hV, le⟩ := Reach.first (K := K) (A := Pl) (V₁ := Gift s) h
    (fun g hg => Submodule.mem_sup_left (isLow_inputs 0 g hg)) hZ
    (fun h₀ => by
      have := (isLow_inputs 0 _ h₀).1
      rw [natDegree_C_mul (fnN_ne_zero h2)] at this
      omega) (new_mem _ _)
  by_contra hk
  obtain ⟨W', h', le'⟩ := hV.pad (j := 3 + 2) (by omega)
  obtain ⟨W₃, h₃, r₃⟩ := h'.split
  obtain ⟨W₂, u, v, h₂, hu, hv, rfl⟩ := h₃.succ_inv
  obtain ⟨c, hc, m₃⟩ := r₃.reachSum.exists_relation (m := 3) (by omega) ![C φ * s ^ 2, C ν * s ^ 3, C lam * s ^ 4]
    fun i => by fin_cases i; exacts [le' (le hX), le' (le hN), le' (le hL)]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at m₃
  refine not_high_scaled h2 h3 ha hb hf hδ hp hm h₂ hu hv m₃ ?_
  have s0 : s ≠ 0 := by rintro rfl; simp at hδ
  have top : ∀ {c : K} {t : Fn a b} {i : ℕ} {r : Pl}, c ≠ 0 → t ≠ 0 → r.natDegree < i * s.natDegree →
      (r + c • (C t * s ^ i)).natDegree = i * s.natDegree ∧
        (r + c • (C t * s ^ i)).leadingCoeff = ι c * (t * s.leadingCoeff ^ i) := fun {c t i r} hc ht lt => by
    obtain ⟨d₀, e₀⟩ := top_smul hc (C t * s ^ i)
    rw [natDegree_C_mul ht, natDegree_pow] at d₀
    obtain ⟨d₁, e₁⟩ := top_add (u := c • (C t * s ^ i)) (v := r) (by omega)
    rw [add_comm, d₁, e₁, d₀, e₀, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
    exact ⟨rfl, rfl⟩
  have bd : ∀ (c : K) (t : Fn a b) (i : ℕ), (c • (C t * s ^ i)).natDegree ≤ i * s.natDegree := fun c t i =>
    (natDegree_smul_le _ _).trans ((natDegree_C_mul_le _ _).trans natDegree_pow_le)
  have d₂ := bd (c 0) φ 2
  have d₃ := bd (c 1) ν 3
  have := natDegree_add_le (c 0 • (C φ * s ^ 2)) (c 1 • (C ν * s ^ 3))
  by_cases c₂ : c 2 = 0
  swap
  · obtain ⟨d, e⟩ := top (i := 4) (r := c 0 • (C φ * s ^ 2) + c 1 • (C ν * s ^ 3)) c₂ (dL_ne_zero h3) (by omega)
    exact .inr (.inr ⟨d, _, c₂, e⟩)
  rw [c₂, zero_smul, add_zero]
  by_cases c₁ : c 1 = 0
  swap
  · obtain ⟨d, e⟩ := top (i := 3) (r := c 0 • (C φ * s ^ 2)) c₁ (dN_ne_zero h2) (by omega)
    exact .inr (.inl ⟨d, _, c₁, e⟩)
  have c₀ : c 0 ≠ 0 := fun h0 => hc (by ext i; fin_cases i; exacts [h0, c₁, c₂])
  obtain ⟨d, e⟩ := top (i := 2) (r := 0) c₀ dX_ne_zero (by simp; omega)
  rw [c₁, zero_smul, add_zero, ← zero_add (c 0 • _)]
  exact .inl ⟨d, _, c₀, e⟩

end NistP.LowerBound.OnCurve
