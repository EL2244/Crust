import Glaze.Game.Proof.Signing.ThinShift
import Common.Regularity.Proof.MeanIdeal
/-! # Sums over an ideal with places left out: windows

A place left out spoils one window of consecutive places. The product over whole windows is at most the mean of their powers, and consecutive
coefficients determine an element of the ideal. -/
noncomputable section
namespace Glaze.Game.Signing.Dropped
open Real Finset Common Common.Smoothing

/-- The places from `b` to `b + n - 1`. -/
def run (b n : ℕ) : Finset (Fin 256) := {i | b ≤ i.val ∧ i.val < b + n}
theorem mem_run {b n : ℕ} {i : Fin 256} : i ∈ run b n ↔ b ≤ i.val ∧ i.val < b + n := mem_flt
theorem card_run {b n : ℕ} (h : b + n ≤ 256) : #(run b n) = n := by
  have e : (run b n).map Fin.valEmbedding = Ico b (b + n) := by
    ext k
    simp only [mem_map, mem_run, Fin.valEmbedding_apply, mem_Ico]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico, Nat.add_sub_cancel_left]

attribute [local irreducible] Regularity.ideal in
theorem run_fixes {J : Finset (Fin 256)} {b : ℕ} (hb : b + (256 - #J) ≤ 256) :
    ∀ x ∈ WJ J, ∀ y ∈ WJ J, (∀ i ∈ run b (256 - #J), x i = y i) → x = y := fun x hx y hy h => by
  have hc : #Jᶜ = 256 - #J := by rw [card_compl, Fintype.card_fin]
  have hm := mem_IJ.1 ((IJ J).sub_mem ((mem_WJ J x).1 hx) ((mem_WJ J y).1 hy))
  have hi : x - y ∈ Regularity.ideal Jᶜ := Regularity.Slots.mem_ideal.2 fun i hi => hm i (notMem_compl.1 hi)
  refine sub_eq_zero.1 (Regularity.determined Jᶜ b (by omega) _ hi fun e h0 h1 => ?_)
  rw [Pi.sub_apply, h e (mem_run.2 ⟨h0, by omega⟩), sub_self]

theorem sum_le_prod {ι F : Type} [Fintype F] [DecidableEq ι] (W : Finset (ι → F)) (T : Finset ι)
    (h : ∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ T, x i = y i) → x = y) {g : ι → F → ℝ} (hg : ∀ i t, 0 ≤ g i t) :
    ∑ x ∈ W, ∏ i ∈ T, g i (x i) ≤ ∏ i ∈ T, ∑ t, g i t := by
  classical
  have inj : Set.InjOn (fun (x : ι → F) (i : T) => x i) W := fun x hx y hy e => h x hx y hy fun i hi => congrFun e ⟨i, hi⟩
  simp only [← prod_coe_sort T]
  rw [prod_univ_sum, Fintype.piFinset_univ, ← sum_image (f := fun u : T → F => ∏ i : T, g i (u i)) inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => prod_nonneg fun t _ => hg _ _

theorem prod_le_mean {S : Finset ℕ} {m : ℕ} (hm : 0 < m) (hS : #S = m) {B : ℕ → ℝ} (hB : ∀ b, 0 ≤ B b) :
    ∏ b ∈ S, B b ≤ (m : ℝ)⁻¹ * ∑ b ∈ S, B b ^ m := by
  have h := Real.geom_mean_le_arith_mean_weighted S (fun _ => (m : ℝ)⁻¹) (fun b => B b ^ m)
    (fun _ _ => by positivity) (by simp [hS, hm.ne']) fun b _ => pow_nonneg (hB b) m
  simp only [Real.pow_rpow_inv_natCast (hB _) hm.ne'] at h
  rwa [mul_sum]

variable {F : Type} {f : F → ℝ} {a W : ℝ} {w M m : ℕ}

theorem one_mul_card (s : Finset (Fin 256)) : 1 * #s ≤ 256 := (one_mul _).trans_le ((card_le_univ s).trans_eq (Fintype.card_fin _))

theorem prod_le_cap (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ a) (ha : 1 ≤ a) (hW : a ^ 256 ≤ W) (x : Fin 256 → F) {s : Finset (Fin 256)}
    (hs : m * #s ≤ 256) : ∏ i ∈ s, f (x i) ^ m ≤ W := by
  refine (prod_le_prod₀ (fun i _ => pow_nonneg (h0 _) m) fun i _ => pow_le_pow_left₀ (h0 _) (h1 _) m).trans ?_
  rw [prod_const, ← pow_mul]
  exact (pow_le_pow_right₀ ha hs).trans hW

theorem cover_windows (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ a) (ha : 1 ≤ a) (hW : a ^ 256 ≤ W) (hw : 0 < w) (hm : 0 < m) (x : Fin 256 → F)
    {D : Finset (Fin 256)} (hD : m + #D ≤ M) :
    ∏ i ∈ Dᶜ, f (x i) ≤ W * ((m : ℝ)⁻¹ * ∑ s ∈ range M, ∏ i ∈ run (s * w) w, f (x i) ^ m) := by
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (s := range M \ D.image fun i => i.val / w) (n := m) (by
    have := le_card_sdiff (D.image fun i => i.val / w) (range M)
    have := card_image_le (s := D) (f := fun i => i.val / w)
    rw [card_range] at *
    omega)
  have hT : ({i | i.val / w ∈ S} : Finset (Fin 256)) ⊆ Dᶜ := fun i hi =>
    mem_compl.2 fun h => (mem_sdiff.1 (hS (mem_filter.1 hi).2)).2 (mem_image_of_mem _ h)
  have fib (s : ℕ) : ({i | i.val / w = s} : Finset (Fin 256)) = run (s * w) w := by
    ext i
    rw [mem_run, mem_flt, Nat.div_eq_iff hw]
    omega
  have B0 (s : ℕ) : 0 ≤ ∏ i ∈ run (s * w) w, f (x i) := prod_nonneg fun _ _ => h0 _
  rw [← prod_sdiff hT, ← prod_fiberwise_eq_prod_filter]
  simp only [fib, prod_pow]
  refine mul_le_mul ?_ ((prod_le_mean hm hc B0).trans ?_) (prod_nonneg fun s _ => B0 s) (le_trans (by positivity) hW)
  · simpa only [pow_one] using prod_le_cap (m := 1) h0 h1 ha hW x (one_mul_card _)
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (hS.trans sdiff_subset) fun s _ _ => pow_nonneg (B0 s) m) (by positivity)

theorem sum_window [Fintype F] (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ a) (ha : 1 ≤ a) (hW : a ^ 256 ≤ W) {P : ℝ} (hP : ∑ t, f t ^ m ≤ P)
    (I : Finset (Fin 256 → F)) {d c : ℕ} (hd : d ≤ 256) (hc : c + w ≤ 256) (hm : m * w ≤ 256)
    (hI : ∀ b, b + d ≤ 256 → ∀ x ∈ I, ∀ y ∈ I, (∀ i ∈ run b d, x i = y i) → x = y) :
    ∑ x ∈ I, ∏ i ∈ run c w, f (x i) ^ m ≤ W * (P ^ min d w * Fintype.card F ^ (d - w)) := by
  set V := run c w
  set T := run (min c (256 - d)) d
  have cV : #V = w := card_run hc
  have cT : #T = d := card_run (by omega)
  have W0 : 0 ≤ W := le_trans (by positivity) hW
  have e1 : #{i ∈ T | i ∈ V} = min d w := by
    rcases le_total d w with h | h
    · rw [filter_true_of_mem fun i hi => mem_run.2 (by have := mem_run.1 hi; omega), cT, min_eq_left h]
    · rw [filter_mem_eq_inter, inter_eq_right.2 fun i hi => mem_run.2 (by have := mem_run.1 hi; omega), cV, min_eq_right h]
  have e2 : #{i ∈ T | i ∉ V} = d - w := by
    have := card_filter_add_card_filter_not (s := T) (· ∈ V)
    omega
  calc _ ≤ ∑ x ∈ I, W * ∏ i ∈ T, (if i ∈ V then f (x i) ^ m else 1) := sum_le_sum fun x _ => by
        rw [← prod_filter, filter_mem_eq_inter, ← prod_sdiff (inter_subset_right (s₁ := T) (s₂ := V))]
        refine mul_le_mul_of_nonneg_right (prod_le_cap h0 h1 ha hW x (le_trans (Nat.mul_le_mul_left m ?_) hm))
          (prod_nonneg fun _ _ => pow_nonneg (h0 _) m)
        exact (card_le_card sdiff_subset).trans_eq cV
    _ ≤ W * ∏ i ∈ T, ∑ t, (if i ∈ V then f t ^ m else 1) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_le_prod I T (hI _ (by omega)) (g := fun i t => if i ∈ V then f t ^ m else 1) fun i t => ?_) W0
        split_ifs
        exacts [pow_nonneg (h0 _) m, zero_le_one]
    _ ≤ _ := by
        simp only [sum_ite_irrel, prod_ite, prod_const, sum_const, card_univ, nsmul_eq_mul, mul_one, e1, e2]
        have : 0 ≤ ∑ t, f t ^ m := sum_nonneg fun t _ => pow_nonneg (h0 t) m
        gcongr

theorem held_window {f : Fq → ℝ} (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ a) (ha : 1 ≤ a) (hW : a ^ 256 ≤ W) {P : ℝ} (hP : ∑ t, f t ^ m ≤ P)
    (hw : M * w = 256) (hm : 0 < m) {j : ℕ} (hj : m + j ≤ M) (n j0 : ℕ) (J : Finset (Fin 256)) :
    Held n j0 j f J ((W * ((m : ℝ)⁻¹ * (M * (W * (P ^ min (256 - #J) w * q ^ (256 - #J - w)))))) ^ n) := by
  have w0 : 0 < w := Nat.pos_of_mul_pos_left (a := M) (by omega)
  have W0 : 0 ≤ W := le_trans (by positivity) hW
  have F0 (x : Rq) : 0 ≤ W * ((m : ℝ)⁻¹ * ∑ s ∈ range M, ∏ i ∈ run (s * w) w, f (x i) ^ m) :=
    mul_nonneg W0 (mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (h0 _) m))
  refine ⟨1, _, zero_le_one, F0, fun D v _ hD => ?_, ?_⟩ <;> rw [one_mul]
  · exact prod_le_prod₀ (fun k _ => prod_nonneg fun i _ => h0 _) fun k _ => cover_windows h0 h1 ha hW w0 hm (v k) (by have := hD k; omega)
  · refine pow_le_pow_left₀ (sum_nonneg fun x _ => F0 x) ?_ n
    rw [← mul_sum, ← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) W0
    refine (sum_le_card_nsmul _ _ (W * (P ^ min (256 - #J) w * q ^ (256 - #J - w))) fun s hs => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    have a1 := Nat.mul_le_mul_right w (Nat.succ_le_of_lt (mem_range.1 hs))
    have a2 := Nat.mul_le_mul_right w (show m ≤ M by omega)
    rw [Nat.succ_mul] at a1
    have := sum_window (d := 256 - #J) (c := s * w) (w := w) h0 h1 ha hW hP (WJ J) (by omega) (by omega) (by omega) fun b hb => run_fixes hb
    rwa [card_Fq] at this

end Glaze.Game.Signing.Dropped
