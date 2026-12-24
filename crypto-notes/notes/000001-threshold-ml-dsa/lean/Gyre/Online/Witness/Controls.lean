import Gyre.Online.Witness.Base
/-! # Controls: the test cannot be loosened

With the window on `v` wider by one value at either end, or with no count of hints, some accepted attempt gives a
signature that no pass of the stock signer gives, so a stock signing oracle could not supply it. With the true
constants no such attempt exists. -/
noncomputable section
namespace Gyre.Online
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The public test with other ends of the window and another limit on the hints. -/
def PassesWith (l h : ℤ) (ω : ℕ) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (view : View) : Prop :=
  (∀ i, 8 * 196 ≤ (view.2.1 i).val ∧ (view.2.1 i).val < q - 8 * 196) ∧ (∀ k, l ≤ vOf view k ∧ vOf view k ≤ h) ∧
  #{k | 261888 < vOf view k + 9 + scale c (low t) k ∨ vOf view k - 8 + scale c (low t) k ≤ -261888} ≤ ω
theorem passes_iff (t c v) : Passes t c v ↔ PassesWith (-261683) 261682 55 t c v := Iff.rfl
/-- Some draw passes the changed test and gives a signature that no stock pass gives. -/
def Strays (l h : ℤ) (ω : ℕ) : Prop := ∃ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (m : Pair)
    (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)), Short s ∧ m ∈ masks.support ∧
  let w1 := rounded d (scaled A xi (maskSample A m) u) u
  let v := viewOf A s (maskSample A m) d xi u (cOf H mu w1)
  PassesWith l h ω (image A s) (cOf H mu w1) v ∧
    pass H A s mu (some (signature A (image A s) (ctOf H mu w1) (cOf H mu w1) v m.1)) = 0

/-- The twin that passes: with the true constants no draw strays. -/
theorem none_strays : ¬ Strays (-261683) 261682 55 := by
  rintro ⟨H, A, s, d, mu, m, xi, u, hs, hm, ok, h⟩
  have hm' := inRange_of_mem hm
  refine (PMF.mem_support_iff _ _).1 ?_ h
  rw [pass_eq, PMF.mem_support_bind_iff]
  exact ⟨nonceOf xi m.1, mem_boxInt fun i => by have := nonce_range xi hm' i; omega,
    (PMF.mem_support_pure_iff _ _).2 (forward hs hm' (if_pos ok)).1.symm⟩

/-! ## The draws of the controls: a constant hash, a constant matrix, and multiples of the first unit vector -/
def flat (a : ℤ) : Mat := fun _ _ _ => a
def unit (n : ℤ) : Vec 5 ℤ := Pi.single 0 n
theorem abs_unit {n : ℤ} {b : ℤ} (h : |n| ≤ b) (i) : |unit n i| ≤ b := by
  unfold unit
  rcases eq_or_ne i 0 with rfl | e
  · rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne e, abs_zero]; exact (abs_nonneg n).trans h
theorem app_unit (a n : ℤ) (k) : (flat a).app (modq (unit n)) k = ((n * a : ℤ) : Fq) := by
  have e : modq (unit n) = (n : Fq) • Pi.single 0 1 := funext fun i => by
    unfold modq unit
    rcases eq_or_ne i 0 with rfl | e
    · simp
    · simp [Pi.single_eq_of_ne e]
  rw [e, app_smul, app_one, Pi.smul_apply, smul_eq_mul, Int.cast_mul]; rfl
/-- It suffices that the draw passes the changed test and that the stock signer refuses its nonce. -/
theorem strays {l h : ℤ} {ω : ℕ} (A : Mat) {s : Pair} (hs : Short s) {y : Vec 5 ℤ} (hy : ∀ i, |y i| ≤ 1000) {m' : Vec 6 ℤ}
    (hm : ∀ k, -9 ≤ m' k ∧ m' k ≤ 8)
    (ok : PassesWith l h ω (image A s) (sampleInBall fun _ => 0) (chosen A s 0 y m' (sampleInBall fun _ => 0)))
    (no : passOut (fun _ _ => 0) A s [] (modq y) = none) : Strays l h ω := by
  refine ⟨fun _ _ => 0, A, s, 0, [], (0, m'), wide y, 0, hs, mem_masks ⟨by simp, hm⟩, ok, ?_⟩
  rw [PMF.apply_eq_zero_iff, pass_eq, PMF.mem_support_bind_iff]
  rintro ⟨y', -, e⟩
  have e := ((PMF.mem_support_pure_iff _ _).1 e).symm
  have e' := nonce_eq e
  rw [show ∀ w, cOf (fun _ _ => 0) [] w = sampleInBall fun _ => 0 from fun _ => rfl,
    z_chosen hy (bounds _ hs (image A s))] at e'
  rw [e'.trans (add_sub_cancel_right _ _), no] at e
  cases e

/-- The stock signer refuses a nonce whose low part or count of hints fails its test. -/
theorem passOut_none {A : Mat} {s : Pair} {y : Vec 5 Fq} (h : let c := sampleInBall fun _ => 0
    let r := A.app y - scale c (modq s.2); let e := scale c (modq (low (image A s)))
    size (lowBits r) < 261888 - 196 → weight (makeHint (-e) (r + e)) ≤ 55 → False) :
    passOut (fun _ _ => 0) A s [] y = none := by
  unfold passOut
  dsimp only
  split_ifs with hc
  · exact (h hc.2.1 hc.2.2.2).elim
  · rfl
theorem short_zero : Short 0 := ⟨size_zero.trans_le (Nat.zero_le _), size_zero.trans_le (Nat.zero_le _)⟩
theorem low_zero : low 0 = 0 := funext fun _ => by simp [low_form, modpm]
/-- Under the zero key, a constant low part `r` of size `γ₂ - β` is refused by the stock signer. -/
theorem edge {l h r a : ℤ} (ha : -9 ≤ a ∧ a ≤ 8) (hr : r = -261692 ∨ r = 261692) (h1 : l ≤ r + a ∧ r + a ≤ h)
    (h2 : -261684 ≤ r + a ∧ r + a ≤ 261683) : Strays l h 55 := by
  have hb := bounds (fun _ => 0) short_zero (image (flat r) 0)
  have hy := abs_unit (n := 1) (b := 1000) (by norm_num)
  have hv := (low_chosen (A := flat r) (d := 0) (W := fun _ => 1 * r) (m' := fun _ => a) hy (app_unit r 1)
    (fun _ => by omega) hb).2
  simp only [Prod.snd_zero, scale_zero, Pi.zero_apply] at hv
  refine strays (flat r) short_zero hy (fun _ => ha) ⟨psi_window hy hb, fun k => by rw [hv]; omega, ?_⟩
    (passOut_none ?_)
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => ?_)).trans_le (Nat.zero_le _)
    rw [hv, image_zero, low_zero, scale_zero, Pi.zero_apply]; omega
  · dsimp only
    intro c2 _
    have := (size_lt_iff (by norm_num)).1 c2 0
    rw [Prod.snd_zero, modq_zero, scale_zero, sub_zero] at this
    have e : lowBits ((flat r).app (modq (unit 1))) 0 = r :=
      (lowBits_form ..).trans <| lo_of (w := 0) (by rw [app_unit]; simp) (by omega) (by omega)
    omega
theorem wider_below : Strays (-261684) 261682 55 := edge (r := -261692) (a := 8) (by omega) (.inl rfl) (by omega) (by omega)
theorem wider_above : Strays (-261683) 261683 55 := edge (r := 261692) (a := -9) (by omega) (.inr rfl) (by omega) (by omega)

/-- The challenge of the zero answer, with all its 49 signs. -/
def heavy (k : Fin 256) : ℤ := if k.val = 0 ∨ 208 ≤ k.val then 1 else 0
theorem ball_zero : ∀ k, sampleInBall (fun _ => 0) k = heavy k := by decide +kernel
theorem heavy_sum : ∀ j : Fin 256, j.val < 56 →
    (∑ e : Fin 256, if e ≤ j then heavy (j - e) else -heavy (j - e)) = -47 := by decide +kernel
/-- With `t = 1000` and `A y = -240000` at each place, `c t₀ = -47000` sets a hint at more than 55 places. -/
theorem no_count : Strays (-261683) 261682 1536 := by
  have hs : Short (unit 1, 0) := ⟨size_le_iff_abs.2 (abs_unit (by norm_num)), size_zero.trans_le (Nat.zero_le _)⟩
  have hb := bounds (fun _ => 0) hs (image (flat 1000) (unit 1, 0))
  have hy := abs_unit (n := -240) (b := 1000) (by norm_num)
  have hv := (low_chosen (A := flat 1000) (d := 0) (W := fun _ => -240 * 1000) (m' := 0) hy (app_unit 1000 (-240))
    (fun _ => by simp) hb).2
  simp only [scale_zero, Pi.zero_apply] at hv
  refine strays (m' := 0) (flat 1000) hs hy (by simp) ⟨psi_window hy hb, fun k => by rw [hv]; omega,
    (card_le_univ _).trans (by simp)⟩ (passOut_none ?_)
  dsimp only
  intro _ c4
  have hl : low (image (flat 1000) (unit 1, 0)) = fun _ => 1000 := funext fun k => by
    have e : ((image (flat 1000) (unit 1, 0) k).val : ℤ) = 1000 :=
      val_of_int (by rw [image, modq_zero, add_zero, app_unit, one_mul]) (by norm_num) (by norm_num)
    rw [low_form, e]; decide
  have hc (k : Fin (6 * 256)) (hk : k.val < 56) : scale (sampleInBall fun _ => 0) (fun _ => 1000 : Vec 6 ℤ) k = -47000 := by
    have := heavy_sum k.modNat (by rw [Fin.coe_modNat]; omega)
    simp only [scale, ringMul, ball_zero, Int.cast_id, ← sum_mul, this]; norm_num
  rw [hl, makeHint_eq, modq_zero, scale_zero, sub_zero, weight] at c4
  have sub : Iio (56 : Fin (6 * 256)) ⊆ univ.filter fun k => decide (highBits ((flat 1000).app (modq (unit (-240))) +
      scale (sampleInBall fun _ => 0) (modq fun _ => 1000)) k ≠ highBits ((flat 1000).app (modq (unit (-240)))) k) = true := by
    intro k hk
    have hk' : k.val < 56 := Fin.lt_def.1 (mem_Iio.1 hk)
    have e0 : highBits ((flat 1000).app (modq (unit (-240)))) k = 0 :=
      (highBits_form ..).trans <| hi_of (e := -240 * 1000) (by rw [app_unit]; simp) (by omega) (by omega)
    have e1 : highBits ((flat 1000).app (modq (unit (-240))) +
        scale (sampleInBall fun _ => 0) (modq fun _ => 1000)) k = 15 := by
      rewrite [highBits_form]; refine hi_of (e := 236777) ?_ (by omega) (by omega)
      rw [Pi.add_apply, app_unit, scale_modq_apply, hc k hk', show (15 : ZMod 16).val = 15 from rfl]
      push_cast; linear_combination -q_zero
    rw [mem_filter, e0, e1]
    exact ⟨mem_univ _, by decide⟩
  have := (card_le_card sub).trans c4
  rw [Fin.card_Iio] at this
  exact absurd this (by decide)
end Gyre.Online
