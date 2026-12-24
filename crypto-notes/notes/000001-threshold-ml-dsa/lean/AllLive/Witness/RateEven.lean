import AllLive.Witness.RateSum
/-! # The part that reads no sign, around its mean -/
noncomputable section
namespace AllLive.Witness.Pass
open Classical Function Finset
open AllLive.Proof.Rate (Pl lags mem_lags add_cases)
variable {m : J → ℝ}

/-- The weighed energy of the piece. -/
def A (c : J → ℝ) : ℝ := ∑ l, ∑ a, w l * c (l, a) ^ 2
def cnt (m : J → ℝ) (l : Fin 11) : ℝ := ∑ a, m (l, a)
/-- The drawn places at a lag from `a`. -/
def near (m : J → ℝ) (l : Fin 11) (a : Pl) : ℝ := ∑ d ∈ lags, (m (l, a + d) + m (l, a + -d))
def lin (m : J → ℝ) (α : J → ℝ) (c : J → ℝ) : ℝ := ∑ p, α p * U m p c
def quad (m : J → ℝ) (c : J → ℝ) : ℝ := ∑ d ∈ lags, ∑ l, ∑ a, w l ^ 2 * (U m (l, a) c * U m (l, a + d) c)
theorem U_update {p q : J} (h : q ≠ p) (c v) : U m q (update c p v) = U m q c := by simp only [U, update_of_ne h]
theorem split (κ ν t : ℝ) (c : J → ℝ) : κ * D c + ν * A c - t =
    (κ * s2 ^ 2 * ∑ d ∈ lags, ∑ l, w l ^ 2 * M m l d + ν * s2 * ∑ l, w l * cnt m l - t) +
      lin m (fun p => κ * s2 * w p.1 ^ 2 * near m p.1 p.2 + ν * w p.1) c + κ * quad m c := by
  have sq (p : J) : c p ^ 2 = U m p c + m p * s2 := by unfold U; ring
  have sh (l d) : ∑ a, m (l, a) * U m (l, a + d) c = ∑ a, m (l, a + -d) * U m (l, a) c := by
    rw [← Equiv.sum_comp (Equiv.addRight (-d))]
    exact sum_congr rfl fun a _ => by simp only [Equiv.coe_addRight, neg_add_cancel_right]
  have eD : D c = quad m c + s2 * ∑ l, w l ^ 2 * ∑ a, near m l a * U m (l, a) c + s2 ^ 2 * ∑ d ∈ lags, ∑ l, w l ^ 2 * M m l d := by
    have : ∑ l, w l ^ 2 * ∑ a, near m l a * U m (l, a) c =
        ∑ d ∈ lags, ∑ l, w l ^ 2 * (∑ a, m (l, a + d) * U m (l, a) c + ∑ a, m (l, a) * U m (l, a + d) c) := by
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      simp only [← mul_sum, sh, near, sum_mul, ← sum_add_distrib, ← add_mul]
      rw [sum_comm]
    rw [this]
    simp only [D, quad, M, mm, mul_sum, ← sum_add_distrib, sq]
    exact sum_congr rfl fun d _ => sum_congr rfl fun l _ => sum_congr rfl fun a _ => by ring
  have eA : A c = ∑ l, ∑ a, w l * U m (l, a) c + s2 * ∑ l, w l * cnt m l := by
    simp only [A, cnt, mul_sum, ← sum_add_distrib, sq]
    exact sum_congr rfl fun l _ => sum_congr rfl fun a _ => by ring
  have eL : lin m (fun p => κ * s2 * w p.1 ^ 2 * near m p.1 p.2 + ν * w p.1) c =
      κ * (s2 * ∑ l, w l ^ 2 * ∑ a, near m l a * U m (l, a) c) + ν * ∑ l, ∑ a, w l * U m (l, a) c := by
    simp only [lin, Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => sum_congr rfl fun a _ => by ring
  rw [eD, eA, eL]; ring
variable (hm : ∀ j, m j = 0 ∨ m j = 1)
include hm
theorem E_lin (α : J → ℝ) : E m (lin m α) = 0 := by
  unfold lin; rw [E_sum]
  refine sum_eq_zero fun p _ => ?_
  have := E_U hm p (f := fun _ => α p) fun _ _ => rfl
  rwa [E_congr fun c => mul_comm _ _] at this
theorem E_lin_sq (α : J → ℝ) : E m (fun c => lin m α c ^ 2) = ∑ p, α p ^ 2 * (m p * (s4 - s2 ^ 2)) := by
  simp only [lin, sq (∑ _, _), sum_mul_sum, E_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single p (fun q _ h => ?_) (by simp)]
  · rw [E_congr (g := fun c => U m p c ^ 2 * α p ^ 2) fun c => by ring, E_UU hm p fun _ _ => rfl, E_const]; ring
  · rw [E_congr (g := fun c => U m p c * (α p * α q * U m q c)) fun c => by ring]
    exact E_U hm p fun c v => by rw [U_update h]
theorem E_quad : E m (quad m) = 0 := by
  unfold quad; simp only [E_sum, E_mul]
  refine sum_eq_zero fun d hd => sum_eq_zero fun l _ => sum_eq_zero fun a _ => ?_
  have := mem_lags.1 hd; have := add_cases a d; have := a.2
  rw [E_U hm _ fun c v => U_update (ne_place (by omega)) c v, mul_zero]
theorem E_lin_quad (α : J → ℝ) : E m (fun c => lin m α c * quad m c) = 0 := by
  simp only [lin, quad, sum_mul, mul_sum, E_sum]
  refine sum_eq_zero fun d hd => sum_eq_zero fun l _ => sum_eq_zero fun a _ => sum_eq_zero fun p _ => ?_
  have := mem_lags.1 hd; have := add_cases a d; have := a.2
  have ne : (l, a + d) ≠ (l, a) := ne_place (by omega)
  by_cases h : p = (l, a)
  · rw [E_congr (g := fun c => U m (l, a + d) c * (α p * U m p c * w l ^ 2 * U m (l, a) c)) fun c => by ring]
    exact E_U hm _ fun c v => by rw [h, U_update ne.symm]
  · rw [E_congr (g := fun c => U m (l, a) c * (α p * U m p c * w l ^ 2 * U m (l, a + d) c)) fun c => by ring]
    exact E_U hm _ fun c v => by rw [U_update h, U_update ne]
theorem E_quad_sq : E m (fun c => quad m c ^ 2) = (s4 - s2 ^ 2) ^ 2 * ∑ d ∈ lags, ∑ l, w l ^ 4 * M m l d := by
  simp only [sq (quad m _)]
  conv_lhs => simp only [quad, sum_mul]
  simp only [quad, mul_sum, E_sum, M]
  refine sum_congr rfl fun d hd => sum_congr rfl fun l _ => sum_congr rfl fun a _ => ?_
  have := mem_lags.1 hd; have := add_cases a d; have := a.2
  have ne : (l, a + d) ≠ (l, a) := ne_place (by omega)
  have zero (d' : Pl) (hd' : d' ∈ lags) (l' : Fin 11) (a' : Pl) (h : ¬ (d' = d ∧ l' = l ∧ a' = a)) : E m (fun c =>
      w l ^ 2 * (U m (l, a) c * U m (l, a + d) c) * (w l' ^ 2 * (U m (l', a') c * U m (l', a' + d') c))) = 0 := by
    have := mem_lags.1 hd'; have := add_cases a' d'; have := a'.2
    by_cases k : (l', a') ≠ (l, a) ∧ (l', a' + d') ≠ (l, a)
    · rw [E_congr (g := fun c => U m (l, a) c * (w l ^ 2 * U m (l, a + d) c * (w l' ^ 2 * (U m (l', a') c * U m (l', a' + d') c))))
        fun c => by ring]
      exact E_U hm _ fun c v => by rw [U_update ne, U_update k.1, U_update k.2]
    · have k' : (l', a') ≠ (l, a + d) ∧ (l', a' + d') ≠ (l, a + d) := by
        simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff] at k h ⊢; omega
      rw [E_congr (g := fun c => U m (l, a + d) c * (w l ^ 2 * U m (l, a) c * (w l' ^ 2 * (U m (l', a') c * U m (l', a' + d') c))))
        fun c => by ring]
      exact E_U hm _ fun c v => by rw [U_update ne.symm, U_update k'.1, U_update k'.2]
  rw [sum_eq_single d (fun d' hd' h => sum_eq_zero fun l' _ => sum_eq_zero fun a' _ => zero d' hd' l' a' fun e => h e.1) (fun h => (h hd).elim),
    sum_eq_single l (fun l' _ h => sum_eq_zero fun a' _ => zero d hd l' a' fun e => h e.2.1) (by simp),
    sum_eq_single a (fun a' _ h => zero d hd l a' fun e => h e.2.2) (by simp),
    E_congr (g := fun c => U m (l, a) c ^ 2 * (U m (l, a + d) c ^ 2 * w l ^ 4)) fun c => by ring,
    E_UU hm _ fun c v => by rw [U_update ne], E_UU hm _ fun _ _ => rfl, E_const]
  unfold mm; ring
theorem near_mem (l : Fin 11) (a : Pl) : 0 ≤ near m l a ∧ near m l a ≤ cnt m l := by
  refine ⟨sum_nonneg fun d _ => add_nonneg (m_nonneg hm _) (m_nonneg hm _), ?_⟩
  have e : (univ : Finset Pl) = insert 0 (insert 128 (lags ∪ lags.map (Equiv.neg Pl).toEmbedding)) := by unfold lags; decide +kernel
  rw [cnt, ← Equiv.sum_comp (Equiv.addLeft a), e, sum_insert (by unfold lags; decide +kernel), sum_insert (by unfold lags; decide +kernel),
    sum_union (by unfold lags; decide +kernel), sum_map, near, sum_add_distrib]
  simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, Equiv.coe_addLeft]
  linarith [m_nonneg hm (l, a + 0), m_nonneg hm (l, a + 128)]
/-- The second moment of `κ G + ν A` around `t`. -/
theorem E_around (κ ν t : ℝ) : E m (fun c => (κ * G c + ν * A c - t) ^ 2) ≤
    (κ * s2 ^ 2 * ∑ d ∈ lags, ∑ l, w l ^ 2 * M m l d + ν * s2 * ∑ l, w l * cnt m l - t) ^ 2 +
      ∑ p : J, (κ * s2 * w p.1 ^ 2 * near m p.1 p.2 + ν * w p.1) ^ 2 * (m p * (s4 - s2 ^ 2)) +
      κ ^ 2 * ((s4 - s2 ^ 2) ^ 2 * ∑ d ∈ lags, ∑ l, w l ^ 4 * M m l d) +
      κ ^ 2 * ∑ d ∈ lags, (2 * s2 ^ 4 * ∑ l, w l ^ 4 * M m l d ^ 2 + 4 * (s4 * s2 ^ 2) * ∑ l, w l ^ 4 * M m l d +
        2 * s2 ^ 4 * (∑ l, w l ^ 2 * M m l d) ^ 2) := by
  have ev : Even fun c => ν * A c - t := fun p c => by simp only [A, flip_sq]
  have e (F : (J → ℝ) → ℝ) : E m (fun c => (κ * F c + ν * A c - t) ^ 2) =
      κ ^ 2 * E m (fun c => F c * F c) + 2 * κ * E m (fun c => (ν * A c - t) * F c) + E m (fun c => (ν * A c - t) ^ 2) := by
    rw [← E_mul, ← E_mul, ← E_add, ← E_add]; exact E_congr fun c => by ring
  have h1 := mul_le_mul_of_nonneg_left (E_G_sq hm) (sq_nonneg κ)
  have h2 := e D
  simp only [split (m := m) κ ν t] at h2
  generalize κ * s2 ^ 2 * ∑ d ∈ lags, ∑ l, w l ^ 2 * M m l d + ν * s2 * ∑ l, w l * cnt m l - t = h0 at h2 ⊢
  set α := fun p : J => κ * s2 * w p.1 ^ 2 * near m p.1 p.2 + ν * w p.1
  rw [E_congr (g := fun c => h0 ^ 2 + lin m α c ^ 2 + κ ^ 2 * quad m c ^ 2 + 2 * h0 * lin m α c + 2 * h0 * κ * quad m c +
    2 * κ * (lin m α c * quad m c)) fun c => by ring] at h2
  simp only [E_add, E_mul, E_const, E_lin_sq hm, E_quad_sq hm, E_lin hm, E_quad hm, E_lin_quad hm] at h2
  rw [e G, E_G_even ev]
  linarith
end AllLive.Witness.Pass
