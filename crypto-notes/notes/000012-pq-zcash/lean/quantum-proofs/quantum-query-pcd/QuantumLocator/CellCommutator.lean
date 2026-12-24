import Mathlib
/-! Lemma 12(i)-(iii). Σ = 1 - a a*, |a|² ≤ 2, |L a|² ≤ α; g is constant (= τ0) off L. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle.CellCommutator
variable {I T : Type*} [Fintype I] [Fintype T] (a χ : I → ℂ)
def ip (S : Finset I) : ℂ := ∑ i ∈ S, (starRingEnd ℂ) (a i) * χ i
def nn (v : I → ℂ) (S : Finset I) : ℝ := ∑ i ∈ S, ‖v i‖ ^ 2
def sig (v : I → ℂ) : I → ℂ := fun i => v i - a i * ip a v univ
def prj (S : Finset I) (v : I → ℂ) : I → ℂ := fun i => if i ∈ S then v i else 0
lemma nn0 (v : I → ℂ) (S) : 0 ≤ nn v S := sum_nonneg fun _ _ => by positivity
lemma nn_mono (v : I → ℂ) {S S'} (h : S ⊆ S') : nn v S ≤ nn v S' :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity
lemma cs (S : Finset I) : ‖ip a χ S‖ ^ 2 ≤ nn a S * nn χ S := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2)
    (sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) fun i => ‖χ i‖)
  simp
lemma comm (S : Finset I) (i) : sig a (prj S χ) i - prj S (sig a χ) i =
    a i * ((if i ∈ S then ip a χ univ else 0) - ip a χ S) := by
  have : ip a (prj S χ) univ = ip a χ S := by simp [ip, prj]
  simp only [sig, prj, this]; split_ifs <;> ring
lemma ip_split (S : Finset I) : ip a χ univ = ip a χ S + ip a χ Sᶜ := (sum_add_sum_compl _ _).symm
lemma nn_split (v : I → ℂ) (S : Finset I) : nn v univ = nn v S + nn v Sᶜ := (sum_add_sum_compl _ _).symm
lemma two (S : Finset I) (x y : ℝ) : ∑ i, ‖a i‖ ^ 2 * (if i ∈ S then x else y) = nn a S * x + nn a Sᶜ * y := by
  rw [← sum_add_sum_compl S, nn, nn, sum_mul, sum_mul]
  congr 1
  · exact sum_congr rfl fun i h => by rw [if_pos h]
  · exact sum_congr rfl fun i h => by rw [if_neg (mem_compl.1 h)]
variable {α : ℝ} {L : Finset I}
theorem cell_commutator (h2 : nn a univ ≤ 2) (hL : nn a L ≤ α) :
    nn (fun i => sig a (prj L χ) i - prj L (sig a χ) i) univ ≤ 2 * α * nn χ univ := by
  have e : nn (fun i => sig a (prj L χ) i - prj L (sig a χ) i) univ =
      nn a L * ‖ip a χ Lᶜ‖ ^ 2 + nn a Lᶜ * ‖ip a χ L‖ ^ 2 := by
    rw [← two]; refine sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [comm, norm_mul, mul_pow, ip_split a χ L]; split_ifs <;> simp
  have c : nn a L * nn a Lᶜ ≤ α * 2 :=
    mul_le_mul hL ((nn_mono a (subset_univ _)).trans h2) (nn0 _ _) ((nn0 _ _).trans hL)
  have := mul_le_mul_of_nonneg_left (cs a χ Lᶜ) (nn0 a L)
  have := mul_le_mul_of_nonneg_left (cs a χ L) (nn0 a Lᶜ)
  have := mul_le_mul_of_nonneg_right c (nn0 χ univ)
  rw [e]; rw [nn_split χ L] at *; nlinarith
variable (g : I → T) (τ0 : T)
def fib (τ : T) : Finset I := univ.filter fun i => g i = τ
lemma q_le : ∑ τ ∈ univ.erase τ0, ‖ip a χ (fib g τ)‖ ^ 2 ≤ nn a (fib g τ0)ᶜ * nn χ (fib g τ0)ᶜ := by
  refine (sum_le_sum fun τ h => (cs a χ _).trans (mul_le_mul_of_nonneg_right (nn_mono a (S' := (fib g τ0)ᶜ)
    fun i hi => by simp [fib] at hi h ⊢; rw [hi]; exact h) (nn0 _ _))).trans (le_of_eq ?_)
  rw [← mul_sum]; congr 1
  unfold nn
  rw [← sum_fiberwise_of_maps_to (s := (fib g τ0)ᶜ) (t := univ.erase τ0) (g := g) (by simp [fib])]
  refine sum_congr rfl fun τ h => sum_congr ?_ fun _ _ => rfl
  ext i; simp [fib] at h ⊢; rintro rfl; exact h
/-- with a = |+> -/
theorem cell_overlap_weight (hg : ∀ i ∉ L, g i = τ0) (hL : nn a L ≤ α) (h0 : ip a χ univ = 0) :
    ∑ τ, ‖ip a χ (fib g τ)‖ ^ 2 ≤ 2 * α * nn χ L := by
  have sub : (fib g τ0)ᶜ ⊆ L := fun i hi => by_contra fun n => by simp [fib, hg i n] at hi
  rw [← add_sum_erase _ _ (mem_univ τ0), eq_neg_of_add_eq_zero_left ((ip_split a χ (fib g τ0)).symm.trans h0), norm_neg]
  have := mul_le_mul ((nn_mono a sub).trans hL) (nn_mono χ sub) (nn0 _ _) ((nn0 _ _).trans hL)
  linarith [cs a χ (fib g τ0)ᶜ, q_le a χ g τ0]
/-- the constant of the bound over all fibres, for small α -/
theorem fibres_const (α : ℝ) (h0 : 0 ≤ α) (h : α ≤ 1/1000) : 2 * √α + 2 * α ≤ 2.1 * √α := by
  have s := Real.sq_sqrt h0
  have p := Real.sqrt_nonneg α
  have : √α ≤ 1/20 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  nlinarith
/-- the commutator bound over all fibres -/
theorem cell_commutator_fibres (hg : ∀ i ∉ L, g i = τ0) (h2 : nn a univ ≤ 2) (hL : nn a L ≤ α) :
    √(∑ τ, nn (fun i => sig a (prj (fib g τ) χ) i - prj (fib g τ) (sig a χ) i) univ)
      ≤ (2 * √α + 2 * α) * √(nn χ univ) := by
  have sub : (fib g τ0)ᶜ ⊆ L := fun i hi => by_contra fun n => by simp [fib, hg i n] at hi
  have hA := (nn_mono a sub).trans hL
  have α0 := (nn0 _ _).trans hL
  set s0 := ip a χ (fib g τ0) with hs0
  set t := ip a χ (fib g τ0)ᶜ with ht
  set q := ∑ τ ∈ univ.erase τ0, ‖ip a χ (fib g τ)‖ ^ 2 with hq
  let V : (T → I → ℂ) → EuclideanSpace ℂ (I × T) := fun c => WithLp.toLp 2 fun x => a x.1 * c x.2 x.1
  have nV : ∀ c x y, (∀ i, ∑ τ, ‖c τ i‖ ^ 2 = if i ∈ fib g τ0 then x else y) →
      ‖V c‖ = √(nn a (fib g τ0) * x + nn a (fib g τ0)ᶜ * y) := fun c x y h => by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, ← two]
    simp only [V, norm_mul, mul_pow, ← mul_sum, h]
  let c1 : T → I → ℂ := fun τ i => if g i = τ0 then (if τ = τ0 then t else -ip a χ (fib g τ))
    else if τ = τ0 then -s0 else if g i = τ then s0 else 0
  let c2 : T → I → ℂ := fun τ i => if g i = τ0 then 0 else if g i = τ then t else 0
  let c3 : T → I → ℂ := fun τ i => if g i = τ0 then 0 else if τ = τ0 then 0 else -ip a χ (fib g τ)
  have er : ∀ (x : ℂ) (y : T → ℂ), ∑ τ, ‖if τ = τ0 then x else y τ‖ ^ 2 = ‖x‖ ^ 2 + ∑ τ ∈ univ.erase τ0, ‖y τ‖ ^ 2 :=
    fun x y => by
      rw [← add_sum_erase _ _ (mem_univ τ0), if_pos rfl]
      exact congrArg _ (sum_congr rfl fun τ h => by rw [if_neg (ne_of_mem_erase h)])
  have n1 := nV c1 (‖t‖ ^ 2 + q) (2 * ‖s0‖ ^ 2) fun i => by
    by_cases c : g i = τ0
    · simp only [c1, c, if_true, er, norm_neg, fib, mem_filter, mem_univ, and_self]; rfl
    · simp only [c1, c, if_false, er, norm_neg, fib, mem_filter, and_false]
      rw [sum_eq_single (g i) (fun τ _ h => by simp [h.symm]) (by simp [c])]; simp; ring
  have n2 := nV c2 0 (‖t‖ ^ 2) fun i => by
    by_cases c : g i = τ0
    · simp [c2, c, fib]
    · simp only [c2, c, if_false, fib, mem_filter, and_false]
      rw [sum_eq_single (g i) (fun τ _ h => by simp [h.symm]) (by simp)]; simp
  have n3 := nV c3 0 q fun i => by
    by_cases c : g i = τ0
    · simp [c3, c, fib]
    · simp only [c3, c, if_false, er, norm_neg, fib, mem_filter, and_false, norm_zero]
      rw [zero_pow two_ne_zero, zero_add]; rfl
  have e : √(∑ τ, nn (fun i => sig a (prj (fib g τ) χ) i - prj (fib g τ) (sig a χ) i) univ) = ‖V c1 + V c2 + V c3‖ := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, sum_comm]
    congr 1
    refine sum_congr rfl fun τ _ => sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [comm, ip_split a χ (fib g τ0)]
    congr 2
    simp only [V, c1, c2, c3, PiLp.add_apply, ← mul_add, ← hs0, ← ht]
    congr 1
    by_cases x : τ = τ0
    · subst x; by_cases c : g i = τ <;> simp [fib, c, hs0]
    · by_cases c : g i = τ0
      · have : ¬ τ0 = τ := fun e => x e.symm
        simp [fib, c, x, this]
      · by_cases d : g i = τ <;> simp [fib, c, x, d, sub_eq_add_neg]
  have X := nn_split χ (fib g τ0)
  have x0 := nn0 χ (fib g τ0)
  have x1 := nn0 χ (fib g τ0)ᶜ
  have a0 := nn0 a (fib g τ0)
  have a1 := nn0 a (fib g τ0)ᶜ
  have a2 := (nn_mono a (subset_univ (fib g τ0))).trans h2
  have bt : ‖t‖ ^ 2 ≤ α * nn χ (fib g τ0)ᶜ := (cs a χ _).trans (mul_le_mul_of_nonneg_right hA x1)
  have bq : q ≤ α * nn χ (fib g τ0)ᶜ := (q_le a χ g τ0).trans (mul_le_mul_of_nonneg_right hA x1)
  have bs : ‖s0‖ ^ 2 ≤ 2 * nn χ (fib g τ0) := (cs a χ _).trans (mul_le_mul_of_nonneg_right a2 x0)
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => by positivity
  have sx := Real.sq_sqrt (nn0 χ univ)
  have sa := Real.sq_sqrt α0
  have k : ∀ z, 0 ≤ z → z ≤ α * nn χ (fib g τ0)ᶜ → √(nn a (fib g τ0) * 0 + nn a (fib g τ0)ᶜ * z) ≤ α * √(nn χ univ) :=
    fun z z0 hz => Real.sqrt_le_iff.2 ⟨by positivity, by
      have := mul_le_mul hA hz z0 α0
      rw [mul_pow, sx, X]; nlinarith [mul_nonneg (mul_nonneg α0 α0) x0]⟩
  have k1 : ‖V c1‖ ≤ 2 * √α * √(nn χ univ) := n1 ▸ Real.sqrt_le_iff.2 ⟨by positivity, by
    have := mul_le_mul a2 (add_le_add bt bq) (by positivity) zero_le_two
    have := mul_le_mul hA bs (by positivity) α0
    rw [mul_pow, mul_pow, sx, sa, X]; nlinarith⟩
  have k2 := k _ (by positivity) bt
  have k3 := k _ q0 bq
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [n2, n3]; linarith
end LowDegreeOracle.CellCommutator
