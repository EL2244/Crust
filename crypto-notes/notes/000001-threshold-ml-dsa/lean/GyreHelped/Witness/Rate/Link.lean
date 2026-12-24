import GyreHelped.Witness.Rate.Basic
import GyreHelped.Proof.Forward
import Nunatak.Proof.Rate.Energy
/-! # A nonce that fits gives a draw that passes

Fix the masks and the dither. If the nonce `y - m` and `A (y - m)` fit windows of 1,047,125 and 523,301 values, with at most 55
coefficients in the ends that may take a hint, then each of the `8^1280` wide nonces `ξ` with that nonce passes the public test,
whatever `D` is. So an attempt passes at least `κ = (2^23/q)^1280` times as often as a nonce of the stock signer's range fits. -/
noncomputable section
namespace GyreHelped.Witness.Rate
open Classical Common Common.Regularity
open Finset hiding image
open Gyre.Online (cOf nonceOf Short Bounds bounds scale_modq_apply kappa)
open Nunatak.Protocol.RateProof (Windows endSpan box)
open scoped BigOperators

/-- The windows of an attempt with the masks `e`. -/
def windows (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (e : Pair) : Windows where
  good _ := True
  z a i := -523580 - e.1 i - scale (cOf H mu a) s.1 i
  r a k := -261650 + e.2 k + scale (cOf H mu a) s.2 k
  m a k := (scale (cOf H mu a) (low (image A s)) k).natAbs
  up a k := 0 ≤ scale (cOf H mu a) (low (image A s)) k

variable {H : Bytes → Out} {A : Mat} {s e : Pair} {mu : Bytes} {d : Vec 6 Fq}

theorem windows_ends (hs : Short s) (a : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) : (windows H A s mu e).m a k ≤ 200704 := by
  have hb : Bounds (cOf H mu a) s (image A s) := bounds _ hs _
  have := abs_le.1 (hb.low k)
  simp only [windows]; omega
theorem windows_placed (hs : Short s) (he : InRange e) : (windows H A s mu e).Placed := by
  have hb (a : Vec 6 (ZMod 16)) : Bounds (cOf H mu a) s (image A s) := bounds _ hs _
  refine ⟨fun a i => ?_, fun a k => ?_, fun a k => (windows_ends hs a k).trans (by norm_num)⟩
  · have := he.1 i; have := abs_le.1 ((hb a).one i)
    simp only [windows]; omega
  · have := he.2 k; have := abs_le.1 ((hb a).two k)
    simp only [windows]; omega

/-- The low bits of a wide nonce. -/
def lowBits8 (xi : Vec 5 Fq) : Vec 5 (ZMod 8) := fun i => ((xi i).val : ZMod 8)

/-- For a challenge `c` and high bits `a` given in advance. -/
theorem draw_core {c : Fin 256 → ℤ} (hb : Bounds c s (image A s)) (u : Vec 6 (ZMod 16)) (l : Vec 5 (ZMod 8))
    {y : Vec 5 Fq} {a : Vec 6 (ZMod 16)} (hz : ∀ i, y i ∈ span (-523580 - e.1 i - scale c s.1 i) 1047125)
    (hr : ∀ k, A.app y k ∈ span (523776 * ((a k).val : ℤ) + (-261650 + e.2 k + scale c s.2 k)) 523301)
    {Z : Finset (Fin (6 * 256))} (hcount : #Z ≤ 55)
    (hZ : ∀ k, A.app y k ∈ endSpan (523776 * ((a k).val : ℤ) + (-261650 + e.2 k + scale c s.2 k))
      (scale c (low (image A s)) k).natAbs (decide (0 ≤ scale c (low (image A s)) k)) → k ∈ Z) :
    ∃ xi, lowBits8 xi = l ∧ modq (nonceOf xi e.1) = y ∧ rounded d (scaled A xi (image A e) u) u = a ∧
      Passes d (image A s) c (viewOf A s (image A e) d xi u c) := by
  choose j j0 j1 je using fun i => mem_span.1 (hz i)
  choose L L0 L1 Le using fun k => mem_span.1 (hr k)
  obtain rfl : y = modq j := funext je
  have hl (i) : (l i).val < 8 := ZMod.val_lt _
  have hu (k) : (u k).val < 16 := ZMod.val_lt _
  have ha (k) : (a k).val < 16 := ZMod.val_lt _
  let X : Vec 5 ℤ := fun i => 8 * (j i + e.1 i + 523776) + (l i).val
  have hX (i) : ((modq X i).val : ℤ) = X i := by
    have := j0 i; have := j1 i; have := abs_le.1 (hb.one i); have := hl i
    push_cast at *
    exact Regularity.val_of_int rfl (by simp only [X]; omega) (by simp only [X]; omega)
  have hn : nonceOf (modq X) e.1 = j := funext fun i => by
    have h : ((modq X i).val : ℤ) = 8 * (j i + e.1 i + 523776) + (l i).val := hX i
    have := hl i
    unfold nonceOf; omega
  let V : Vec 6 ℤ := fun k => L k - 523776 * (a k).val - e.2 k - scale c s.2 k
  have hV (k) : -261650 ≤ V k ∧ V k ≤ 261650 := by
    have := L0 k; have := L1 k
    push_cast at *
    simp only [V]; omega
  have hx (k) : scaled A (modq X) (image A e) u k =
      ((16 * (V k + scale c s.2 k + 261888) + (u k).val - (a k).val : ℤ) : Fq) := by
    rw [scaled_eq, hn, Le k]
    simp only [V]
    push_cast
    linear_combination ((a k).val : Fq) * Regularity.q_zero
  have hw : rounded d (scaled A (modq X) (image A e) u) u = a := funext fun k => by
    have := offset_range (d k); have := hV k; have := hu k; have := ha k; have := abs_le.1 (hb.two k)
    rw [rounded, lift_eq (hx k).symm (by omega) (by unfold q; omega), Int.cast_sub, Int.cast_add, Int.cast_mul,
      show ((16 : ℤ) : ZMod 16) = 0 from rfl, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have e1 : (viewOf A s (image A e) d (modq X) u c).1 = a := hw
  have e2 (k) : (((viewOf A s (image A e) d (modq X) u c).2.2 k).val : ℤ) = 16 * (V k + 261888) + (u k).val - (a k).val := by
    have := hV k; have := hu k; have := ha k
    refine Regularity.val_of_int ?_ (by omega) (by omega)
    simp only [viewOf, Pi.sub_apply, Pi.smul_apply, hx, scale_modq_apply]
    rw [nsmul_eq_mul]; push_cast; ring
  have e3 (i) : (((viewOf A s (image A e) d (modq X) u c).2.1 i).val : ℤ) = X i + 8 * scale c s.1 i := by
    have := j0 i; have := j1 i; have := abs_le.1 (hb.one i); have := hl i
    push_cast at *
    refine Regularity.val_of_int ?_ (by simp only [X]; omega) (by simp only [X]; omega)
    simp only [viewOf, modq, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul, scale_modq_apply]; push_cast; ring
  have hv (k) : vOf (viewOf A s (image A e) d (modq X) u c) k = V k := by
    have := e2 k; have := hu k; have := ha k; have := hV k
    unfold vOf; rw [e1]; omega
  refine ⟨modq X, funext fun i => ?_, by rw [hn], hw, fun k => ?_, fun k => ?_, le_trans (card_le_card fun k hk => ?_) hcount,
    fun i => ?_⟩
  · have h : ((modq X i).val : ℤ) = 8 * (j i + e.1 i + 523776) + (l i).val := hX i
    have := hl i
    have e8 : (modq X i).val % 8 = (l i).val := by omega
    rw [lowBits8, ← ZMod.natCast_mod _ 8, e8, ZMod.natCast_zmod_val]
  · have := e2 k; have := hV k; have := hu k; have := ha k; have := offset_range (d k)
    unfold q; omega
  · have := hv k; have := hV k
    change -261683 ≤ vOf _ k ∧ vOf _ k ≤ 261682
    omega
  · have h2 := (mem_filter.1 hk).2
    change 261888 < vOf _ k + 9 + _ ∨ vOf _ k - 8 + _ ≤ -261888 at h2
    rw [hv] at h2
    refine hZ k ?_
    have := hV k
    rw [Le k, endSpan]
    simp only [V] at h2 this
    split_ifs with hup
    · rw [decide_eq_true_eq] at hup
      exact mem_span.2 ⟨L k, by omega, by omega, rfl⟩
    · rw [decide_eq_true_eq] at hup
      exact mem_span.2 ⟨L k, by omega, by omega, rfl⟩
  · have := e3 i; have := j0 i; have := j1 i; have := hl i
    simp only [X] at *
    push_cast at *
    unfold q; omega

set_option linter.constructorNameAsVariable false in
/-- **A nonce that fits gives a draw that passes**, for all low bits of `ξ`. -/
theorem draw_of_fits (hs : Short s) (u : Vec 6 (ZMod 16)) (l : Vec 5 (ZMod 8)) {y : Vec 5 Fq}
    (hf : (windows H A s mu e).Fits y (A.app y)) :
    ∃ xi, lowBits8 xi = l ∧ modq (nonceOf xi e.1) = y ∧ (tryOut H A s d mu e xi u).2.isSome = true := by
  obtain ⟨Z, hcount, hZ⟩ := hf.ends
  obtain ⟨-, hz, hr, -⟩ := hf
  generalize highBits (A.app y) = a at hz hr hZ
  simp only [windows, Windows.start] at hz hr hZ
  obtain ⟨xi, h1, h2, h3, h4⟩ := draw_core (d := d) (c := cOf H mu a) (bounds _ hs _) u l hz hr hcount hZ
  refine ⟨xi, h1, h2, ?_⟩
  unfold tryOut
  dsimp only
  rw [h3, if_pos h4]
  rfl

theorem card_mul_le {α β γ : Type} [Fintype α] [Fintype β] (B : Finset γ) (F : γ → Prop) [DecidablePred F]
    (Gd : α → Prop) [DecidablePred Gd] (φ : α → β) (ψ : α → γ) (h : ∀ g y, F y → ∃ x, φ x = g ∧ ψ x = y ∧ Gd x) :
    Fintype.card β * #{y ∈ B | F y} ≤ #{x | Gd x} := by
  rw [← card_univ, ← card_product]
  refine card_le_card_of_surjOn (fun x => (φ x, ψ x)) ?_
  rintro ⟨g, y⟩ hy
  obtain ⟨x, h1, h2, h3⟩ := h g y (mem_filter.1 (mem_product.1 (mem_coe.1 hy)).2).2
  exact ⟨x, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h3⟩), by simp only [h1, h2]⟩

theorem ratio_le {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] (B : Finset γ) (F : γ → Prop) [DecidablePred F]
    (Gd : α → Prop) [DecidablePred Gd] (φ : α → β) (ψ : α → γ) (h : ∀ g y, F y → ∃ x, φ x = g ∧ ψ x = y ∧ Gd x) {k : ℝ}
    (hB : (0 : ℝ) < #B) (hk : k * Fintype.card α = Fintype.card β * #B) :
    k * (𝔼 y ∈ B, if F y then (1 : ℝ) else 0) ≤ 𝔼 x, if Gd x then (1 : ℝ) else 0 := by
  have key := (Nat.cast_le (α := ℝ)).2 (card_mul_le B F Gd φ ψ h)
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, sum_boole, sum_boole, card_univ, le_div_iff₀ hα]
  refine le_trans (le_of_eq ?_) key
  rw [Nat.cast_mul, mul_right_comm, hk]
  field_simp

theorem card_box : (#box : ℝ) = 1048576 ^ (5 * 256) := by
  rw [Fintype.card_piFinset, prod_const, card_span _ (by norm_num [q]), card_univ, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
theorem card_vec_real (n : ℕ) (α : Type) [Fintype α] : (Fintype.card (Vec n α) : ℝ) = (Fintype.card α : ℝ) ^ (n * 256) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
theorem kappa_pow (n : ℕ) : ((2 : ℝ) ^ 23 / q) ^ n * 8380417 ^ n = 8 ^ n * 1048576 ^ n := by
  rw [← mul_pow, ← mul_pow]; congr 1; norm_num [q]
theorem kappa_cards : kappa * Fintype.card (Vec 5 Fq) = Fintype.card (Vec 5 (ZMod 8)) * (#box : ℝ) := by
  have e8 : (Fintype.card (ZMod 8) : ℝ) = 8 := by rw [ZMod.card, Nat.cast_ofNat]
  rw [card_box, card_vec_real 5 Fq, card_vec_real 5 (ZMod 8), Nunatak.Band.RateProof.card_fq, e8]
  exact kappa_pow (5 * 256)

set_option linter.constructorNameAsVariable false in
/-- If each nonce with the property `Q` gives, for all low bits, a wide nonce with the property `G`, a uniform wide nonce has `G` at
least `κ` times as often as a nonce of the stock range has `Q`. -/
theorem count_of_draws (Q G : Vec 5 Fq → Prop) [DecidablePred Q] [DecidablePred G] (ψ : Vec 5 Fq → Vec 5 Fq)
    (h : ∀ l y, Q y → ∃ xi, lowBits8 xi = l ∧ ψ xi = y ∧ G xi) :
    kappa * (𝔼 y ∈ box, if Q y then (1 : ℝ) else 0) ≤ 𝔼 xi, if G xi then (1 : ℝ) else 0 :=
  ratio_le box Q G lowBits8 ψ h (by rw [card_box]; positivity) kappa_cards

set_option linter.constructorNameAsVariable false in
/-- **The count.** For fixed masks and dither, a uniform wide nonce passes at least `κ` times as often as a nonce of the stock
range fits. -/
theorem count_passes (hs : Short s) (u : Vec 6 (ZMod 16)) :
    kappa * (𝔼 y ∈ box, if (windows H A s mu e).Fits y (A.app y) then (1 : ℝ) else 0) ≤
      𝔼 xi, if (tryOut H A s d mu e xi u).2.isSome = true then (1 : ℝ) else 0 :=
  count_of_draws _ _ (fun xi => modq (nonceOf xi e.1)) fun l _ hy => draw_of_fits hs u l hy
end GyreHelped.Witness.Rate
