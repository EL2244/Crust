import OracleKit.Tree
/-! Families of states over pairs of oracles, the swap on a set of points, and the identity for a Close. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]

omit [Fintype X] [Fintype Y] in
theorem merge_same (Z : Finset X) (H : X → Y) : merge Z H H = H := funext fun _ => ite_self _
omit [Fintype X] [Fintype Y] in
theorem merge_empty (H' H : X → Y) : merge ∅ H' H = H := funext fun _ => by simp [merge]
omit [Fintype X] [Fintype Y] in
theorem merge_merge (Z : Finset X) (a b c d : X → Y) : merge Z (merge Z a b) (merge Z c d) = merge Z a d :=
  funext fun x => by unfold merge; split_ifs <;> rfl
theorem sum_sw {α : Type} [AddCommMonoid α] (Z : Finset X) (F : (X → Y) → (X → Y) → α) :
    ∑ H, ∑ H', F (merge Z H' H) (merge Z H H') = ∑ H, ∑ H', F H H' := by
  have inv : Function.Involutive fun b : (X → Y) × (X → Y) => (merge Z b.2 b.1, merge Z b.1 b.2) := fun b => by
    simp only [merge_merge, merge_same]
  have := Equiv.sum_comp inv.toPerm fun b : (X → Y) × (X → Y) => F b.1 b.2
  simpa only [Fintype.sum_prod_type, Function.Involutive.coe_toPerm] using this
theorem expect_sw (Z : Finset X) (F : (X → Y) → (X → Y) → ℝ) :
    𝔼 H, 𝔼 H', F (merge Z H' H) (merge Z H H') = 𝔼 H, 𝔼 H', F H H' := by
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
  rw [sum_sw]
theorem expect_merge [Nonempty Y] (Z : Finset X) (F : (X → Y) → ℝ) : 𝔼 H, 𝔼 H', F (merge Z H' H) = 𝔼 H, F H := by
  rw [expect_sw Z fun H _ => F H]; simp

/-- A state for each pair of oracles. -/
abbrev Fam (X Y W : Type) := (X → Y) → (X → Y) → W → ℂ
/-- The mean squared norm. -/
def nn (f : Fam X Y W) : ℝ := 𝔼 H, 𝔼 H', nm (f H H') ^ 2
/-- The swap of the two oracles on Z. -/
def sw (Z : Finset X) (f : Fam X Y W) : Fam X Y W := fun H H' => f (merge Z H' H) (merge Z H H')
/-- f reads H' only on U. -/
def Ind (U : Finset X) (f : Fam X Y W) : Prop := ∀ H H' G, (∀ x ∈ U, H' x = G x) → f H H' = f H G
/-- The compressed form of a family, as one vector. -/
def avec (f : Fam X Y W) (b : (X → Y) × W × DB X Y) : ℂ := amp (f · b.1) b.2.1 b.2.2 / (√(Fintype.card (X → Y)) : ℝ)
def rdot (a b : ℂ) : ℝ := ((starRingEnd ℂ) a * b).re

theorem nn_sw (Z : Finset X) (f : Fam X Y W) : nn (sw Z f) = nn f := expect_sw Z fun H H' => nm (f H H') ^ 2
omit [Fintype X] [Fintype Y] [Fintype W] in
theorem sw_sw (Z : Finset X) (f : Fam X Y W) : sw Z (sw Z f) = f := by
  funext H H'; simp only [sw, merge_merge, merge_same]
omit [Fintype X] [Fintype Y] [Fintype W] in
theorem sw_empty (f : Fam X Y W) : sw ∅ f = f := by funext H H'; simp only [sw, merge_empty]
theorem nn_nonneg (f : Fam X Y W) : 0 ≤ nn f := expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
theorem nn_zero : nn (0 : Fam X Y W) = 0 := by simp [nn, nm_zero]
theorem avec_wt (f : Fam X Y W) (E : W → DB X Y → Prop) :
    ∑ b, (if E b.2.1 b.2.2 then ‖avec f b‖ ^ 2 else 0) = 𝔼 H', compressed (f · H') E := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, compressed, sum_div, avec]
  refine sum_congr (by convert rfl) fun H' _ => sum_congr rfl fun w _ => sum_congr rfl fun Γ _ => ?_
  split_ifs
  · rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  · simp
theorem avec_add (f g : Fam X Y W) : avec (f + g) = avec f + avec g := by
  funext b; simp only [avec, amp, Pi.add_apply, mul_add, sum_add_distrib, add_div]
theorem avec_sub (f g : Fam X Y W) : avec (f - g) = avec f - avec g := by
  funext b; simp only [avec, amp, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_div]
theorem nm_add_sq {B : Type} [Fintype B] (a b : B → ℂ) : nm (a + b) ^ 2 = nm a ^ 2 + nm b ^ 2 + 2 * ∑ i, rdot (a i) (b i) := by
  simp only [nm_sq, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, rdot, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

variable [Nonempty Y]
theorem nn_avec (f : Fam X Y W) : nn f = nm (avec f) ^ 2 := by
  have := avec_wt f fun _ _ => True
  simp only [if_true, compressed, amp_view] at this
  rw [nm_sq, this, nn, expect_comm]
  refine expect_congr (by convert rfl) fun H' _ => ?_
  simp only [Fintype.expect_eq_sum_div_card, nm_sq, ← sum_div]
  rw [sum_comm]
theorem sqrt_nn (f : Fam X Y W) : √(nn f) = nm (avec f) := by rw [nn_avec, Real.sqrt_sq (nm_nonneg _)]
theorem nn_sum {ι : Type} (I : Finset ι) (y : ι → Fam X Y W) : √(nn (∑ i ∈ I, y i)) ≤ ∑ i ∈ I, √(nn (y i)) := by
  induction I using Finset.induction_on with
  | empty => simp [nn_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sqrt_nn, avec_add, sqrt_nn (y a)]
    exact (nm_add _ _).trans (by rw [← sqrt_nn (∑ i ∈ s, y i)]; linarith)
/-- The real part of the inner product. -/
def rip (u v : Fam X Y W) : ℝ := 𝔼 H, 𝔼 H', ∑ w, rdot (u H H' w) (v H H' w)
omit [Nonempty Y] in
theorem nn_add (u v : Fam X Y W) : nn (u + v) = nn u + nn v + 2 * rip u v := by
  simp only [nn, rip, Pi.add_apply, nm_add_sq, expect_add_distrib, mul_expect]
theorem rip_avec (u v : Fam X Y W) : rip u v = ∑ b, rdot (avec u b) (avec v b) := by
  have a := nn_add u v
  rw [nn_avec, nn_avec, nn_avec, avec_add, nm_add_sq] at a
  linarith
/-- The mean over the cells of H on Z. -/
def avg (Z : Finset X) (f : Fam X Y W) : Fam X Y W := fun H H' w =>
  (∑ G, f (merge Z G H) H' w) / Fintype.card (X → Y)
theorem swap_row (y : Y) : ∑ y', swap (some y) (some y') = (0 : ℂ) := by
  have : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  simp only [swap, alpha, Option.elim, Finset.sum_sub_distrib, Option.some.injEq, Finset.sum_ite_eq, mem_univ, if_true,
    Finset.sum_const, card_univ, nsmul_eq_mul]
  rw [div_mul_div_comm, Real.mul_self_sqrt this.le]
  push_cast; field_simp; simp
omit [Fintype W] in
theorem avec_avg (Z : Finset X) (f : Fam X Y W) (b) :
    avec (avg Z f) b = if ∃ x ∈ Z, b.2.2 x ≠ none then 0 else avec f b := by
  obtain ⟨H', w, Γ⟩ := b
  have c : (Fintype.card (X → Y) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∑ H : X → Y, (∏ x, swap (Γ x) (some (H x))) * avg Z f H H' w
      = (∑ H : X → Y, (∑ G : X → Y, ∏ x, swap (Γ x) (some (merge Z G H x))) * f H H' w) / Fintype.card (X → Y) := by
    have := sum_sw Z fun H G => (∏ x, swap (Γ x) (some (merge Z G H x))) * f H H' w
    simp only [merge_merge, merge_same] at this
    simp only [avg, sum_mul, ← this, ← mul_div_assoc, mul_sum, ← sum_div]
  simp only [avec, amp]
  rw [show (∑ H : X → Y, (∏ x, swap (Γ x) (some (H x))) * avg Z f H H' w) = _ from e]
  split_ifs with k
  · obtain ⟨x, hx, ne⟩ := k
    obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 ne
    have z : ∀ H : X → Y, ∑ G : X → Y, ∏ x, swap (Γ x) (some (merge Z G H x)) = 0 := fun H => by
      unfold merge
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ)
        fun x y => swap (Γ x) (some (if x ∈ Z then y else H x))]
      exact prod_eq_zero (mem_univ x) (by simpa only [hx, if_true, ey] using swap_row y)
    simp [z]
  · have z : ∀ H G : X → Y, ∏ x, swap (Γ x) (some (merge Z G H x)) = ∏ x, swap (Γ x) (some (H x)) := fun H G =>
      prod_congr rfl fun x _ => by
        by_cases m : x ∈ Z
        · rw [show Γ x = none from by_contra fun a => k ⟨x, m, a⟩]; simp [swap, alpha]
        · rw [merge, if_neg m]
    simp only [z, sum_const, card_univ, nsmul_eq_mul, mul_assoc, ← mul_sum]
    rw [mul_div_cancel_left₀ _ c]
theorem rip_sw {U Z : Finset X} (dj : Disjoint Z U) {u ψ : Fam X Y W} (hu : Ind U u) (hψ : Ind U ψ) :
    rip u (sw Z ψ) = rip u (avg Z ψ) := by
  have off : ∀ a b : X → Y, ∀ x ∈ U, merge Z a b x = b x := fun a b x hx => if_neg (disjoint_right.1 dj hx)
  refine expect_congr rfl fun H _ => ?_
  have e := expect_merge Z fun H' => ∑ w, rdot (u H H' w) (sw Z ψ H H' w)
  rw [← e]
  refine expect_congr rfl fun H' _ => ?_
  have e' : ∀ G, sw Z ψ H (merge Z G H') = ψ (merge Z G H) H' := fun G => by
    have : merge Z (merge Z G H') H = merge Z G H := funext fun x => by unfold merge; split_ifs <;> rfl
    rw [sw, this]
    exact hψ _ _ _ fun x hx => by rw [off _ _ x hx, off _ _ x hx]
  simp only [e', fun G => hu H _ _ (off G H'), Fintype.expect_eq_sum_div_card, avg, rdot]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_div_assoc, mul_sum, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
/-- The identity for a Close of Z, which is disjoint from the closed points U. -/
theorem close_eq {U Z : Finset X} (dj : Disjoint Z U) {u ψ : Fam X Y W} (hu : Ind U u) (hψ : Ind U ψ) :
    nn (sw Z u + (sw Z ψ - ψ)) = nn u + 2 * ∑ b, if ∃ x ∈ Z, b.2.2 x ≠ none then
      rdot (avec u b) (avec ψ b) + ‖avec ψ b‖ ^ 2 else 0 := by
  have i : Ind U (u + ψ) := fun H H' G k => by simp only [Pi.add_apply, hu H H' G k, hψ H H' G k]
  have e : sw Z (sw Z u + (sw Z ψ - ψ)) + sw Z ψ = u + ψ := by
    have : sw Z (sw Z u + (sw Z ψ - ψ)) = sw Z (sw Z u) + (sw Z (sw Z ψ) - sw Z ψ) := rfl
    rw [this, sw_sw, sw_sw]; abel
  have sub : ∀ a b : Fam X Y W, nn a = nn (a + b) + nn b - 2 * rip (a + b) b := fun a b => by
    simp only [nn_avec, rip_avec, avec_add, nm_sq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, rdot, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [← nn_sw Z, sub _ (sw Z ψ), e, nn_sw, rip_sw dj i hψ]
  simp only [nn_avec, rip_avec, avec_add, avec_avg, nm_sq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;>
  · simp only [Complex.sq_norm, Complex.normSq_apply, rdot, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im]
    ring
theorem close_uncoined {U Z : Finset X} (dj : Disjoint Z U) {ψ : Fam X Y W} (hψ : Ind U ψ) :
    nn (sw Z ψ - ψ) = 2 * 𝔼 H', compressed (ψ · H') fun _ Γ => ∃ x ∈ Z, Γ x ≠ none := by
  have := close_eq dj (u := 0) (fun _ _ _ _ => rfl) hψ
  rw [show sw Z (0 : Fam X Y W) = 0 from rfl, zero_add, nn_zero, zero_add] at this
  rw [this, ← avec_wt]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  have : avec (0 : Fam X Y W) b = 0 := by simp [avec, amp]
  simp [this, rdot]
theorem close_coined {E : Type} [Fintype E] (μ : Dist E) {U : Finset X} {Z : E → Finset X} (dj : ∀ e, Disjoint (Z e) U)
    {p : ℝ} (p0 : 0 ≤ p) (le : ∀ x, μ.pr (x ∈ Z ·) ≤ p) {T : ℕ} {u ψ : Fam X Y W} (hu : Ind U u) (hψ : Ind U ψ)
    (small : ∀ b, avec ψ b ≠ 0 → entries b.2.2 ≤ T) :
    ∑ e, μ.p e * nn (sw (Z e) u + (sw (Z e) ψ - ψ)) ≤ nn u + T * p * (nn u + 3 * nn ψ) := by
  simp only [fun e => close_eq (dj e) hu hψ, mul_add, sum_add_distrib, ← sum_mul, μ.total, one_mul]
  refine add_le_add le_rfl ?_
  simp only [nn_avec, nm_sq, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  set t := rdot (avec u b) (avec ψ b) + ‖avec ψ b‖ ^ 2 with ht
  have e : ∑ e, μ.p e * (2 * if ∃ x ∈ Z e, b.2.2 x ≠ none then t else 0)
      = μ.pr (fun e => ∃ x ∈ Z e, b.2.2 x ≠ none) * (2 * t) := by
    rw [Dist.pr, sum_mul]; exact sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [e]
  by_cases z : avec ψ b = 0
  · simp only [ht, z, rdot, mul_zero, Complex.zero_re, norm_zero]; norm_num; positivity
  have l0 : 0 ≤ μ.pr fun e => ∃ x ∈ Z e, b.2.2 x ≠ none :=
    sum_nonneg fun e _ => by split_ifs; exacts [μ.nonneg e, le_rfl]
  have l1 : (μ.pr fun e => ∃ x ∈ Z e, b.2.2 x ≠ none) ≤ T * p := by
    have : (μ.pr fun e => ∃ x ∈ Z e, b.2.2 x ≠ none) ≤ ∑ x with b.2.2 x ≠ none, μ.pr (x ∈ Z ·) := by
      simp only [Dist.pr]
      rw [sum_comm]
      refine sum_le_sum fun e _ => ?_
      split_ifs with k
      · obtain ⟨x, hx, ne⟩ := k
        refine le_trans ?_ (single_le_sum (fun x _ => ?_) (mem_filter.2 ⟨mem_univ x, ne⟩))
        · rw [if_pos hx]
        · split_ifs; exacts [μ.nonneg e, le_rfl]
      · exact sum_nonneg fun x _ => by split_ifs; exacts [μ.nonneg e, le_rfl]
    refine this.trans ((sum_le_card_nsmul _ _ p fun x _ => le x).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small b z) p0
  have r : 2 * t ≤ ‖avec u b‖ ^ 2 + 3 * ‖avec ψ b‖ ^ 2 := by
    simp only [ht, Complex.sq_norm, Complex.normSq_apply, rdot, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((avec u b).re - (avec ψ b).re), sq_nonneg ((avec u b).im - (avec ψ b).im)]
  have := (mul_le_mul_of_nonneg_left r l0).trans (mul_le_mul_of_nonneg_right l1 (by positivity))
  linarith

end OracleKit
