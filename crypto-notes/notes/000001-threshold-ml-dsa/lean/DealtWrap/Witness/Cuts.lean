import DealtWrap.Witness.Views
import Gyre.Online.Witness.Play
/-! # Controls: the test cannot be loosened -/
noncomputable section
namespace DealtWrap.Witness
open Classical
open Finset hiding image
open Common hiding law
open Common.Regularity (hi lo hi_of lo_of centred_of cast16 dvd_of_cast hi_lo lo_range hi_add)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (masks maskSample Short Bounds bounds scale_modq_apply InRange inRange_of_mem passOut pass cOf ctOf rest_eq
  rounded_key makeHint_eq law_bind law_sample law_pure law_map challengeOf_fixed)
open scoped BigOperators ENNReal
open Gyre.Online (flat unit abs_unit app_unit heavy heavy_sum mem_masks mem_boxInt pass_eq short_zero low_zero)

theorem noneStrays : NoneStrays := by
  refine ⟨fun _ _ _ _ _ => Iff.rfl, ?_⟩
  rintro ⟨H, A, s, k, mu, m, xi, u, h1, h2, hm, ok, h⟩
  have hm' := inRange_of_mem hm
  have ok' : Passes k A (image A s) (cOf H mu (Drawn.of A (maskSample A m) xi u).w1)
    ((Drawn.of A (maskSample A m) xi u).view k s (cOf H mu (Drawn.of A (maskSample A m) xi u).w1)) := ok
  refine (PMF.mem_support_iff (pass H A s mu) _).1 ?_ h
  rw [pass_eq, PMF.mem_support_bind_iff]
  exact ⟨nonceOf xi m.1, mem_boxInt fun i => by have := nonce_range xi hm' i; omega,
    (PMF.mem_support_pure_iff _ _).2 (forward (k := k) ⟨h1, h2⟩ hm' (if_pos ok')).1.symm⟩

/-- It suffices that a draw of kind V with no digit passes under the zero hash, and that its signature fails a test of the signer. -/
theorem strays {κ : Cuts} (A : Mat) {s m : Pair} (hs : Short s) (hm : InRange m) (xi : Vec 5 (ZMod M))
    (ok : PassesWith κ .V A (image A s) heavy ((Drawn.of A (maskSample A m) xi 0).view .V s heavy))
    (no : ∀ ct, let σ := signature A (image A s) ct heavy ((Drawn.of A (maskSample A m) xi 0).view .V s heavy) m.1
      size (centred σ.z) < 524288 - 196 → size (lowBits (A.app σ.z - scale heavy (image A s))) < 261888 - 196 →
        weight σ.h ≤ 55 → False) : Strays κ := by
  refine ⟨fun _ _ => 0, A, s, .V, [], m, xi, 0, hs.1, hs.2, mem_masks hm, ?_⟩
  dsimp only
  rw [ball_eq]
  refine ⟨ok, by_contra fun h => ?_⟩
  have := of_pass h
  rw [ball_eq] at this
  exact no _ this.1 this.2.1 this.2.2
theorem heavy_bounds {s : Pair} (hs : Short s) (t) : Bounds heavy s t := ball_eq ▸ bounds (fun _ => 0) hs t
theorem none_counted {p : Fin (6 * 256) → Prop} [DecidablePred p] {n : ℕ} (h : ∀ j, ¬ p j) : #{j | p j} ≤ n :=
  (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => h j)).trans_le (Nat.zero_le _)
theorem many {h : Vec 6 Bool} (hh : ∀ j : Fin (6 * 256), j.val < 56 → h j = true) : ¬ weight h ≤ 55 := fun c => by
  have sub : Iio (56 : Fin (6 * 256)) ⊆ univ.filter fun j => h j = true := fun j hj =>
    mem_filter.2 ⟨mem_univ _, hh j (Fin.lt_def.1 (mem_Iio.1 hj))⟩
  have := (card_le_card sub).trans c
  rw [Fin.card_Iio] at this
  exact absurd this (by decide)

/-! ## Draws with a small nonce, a constant matrix and constant masks on the low part -/
section Small
variable {a n e P X l w : ℤ} {s1 : Vec 5 ℤ}
/-- The view of such a draw. -/
abbrev plain (a n e : ℤ) (s1 : Vec 5 ℤ) : View :=
  (Drawn.of (flat a) (maskSample (flat a) (0, fun _ => e)) (wide (unit n)) 0).view .V (s1, 0) heavy
theorem fits_unit (hn : |n| ≤ 2000) : Fits (unit n) := fun i => by have := abs_le.1 (abs_unit hn i); omega
theorem plain_psi (hs : Short (s1, 0)) (hn : |n| ≤ 2000) (i) :
    (((plain a n e s1).2.1 i).val : ℤ) = unit n i + scale heavy s1 i + 524000 :=
  psi_small (fits_unit hn) (abs_unit hn i) ((heavy_bounds hs 0).one i)
theorem plain_window (hs : Short (s1, 0)) (hn : |n| ≤ 2000) (i) :
    196 ≤ ((plain a n e s1).2.1 i).val ∧ ((plain a n e s1).2.1 i).val < M - 196 := by
  have := plain_psi (a := a) (e := e) hs hn i
  have := abs_le.1 (abs_unit hn i); have := abs_le.1 ((heavy_bounds hs 0).one i)
  dsimp only at this; unfold M; omega
theorem plain_w1 (hn : |n| ≤ 2000) (hX : X % 8380417 = 16 * (n * a + e + 261880) % 8380417) (x0 : 0 ≤ X) (x1 : X < 8380417) (j) :
    (((plain a n e s1).1 j).val : ℤ) = (-X) % 16 :=
  w1_val ((x_const (fits_unit hn) (app_unit a n j) rfl).trans (cast_eq hX.symm)) x0 x1
theorem plain_v (hs : Short (s1, 0)) (hn : |n| ≤ 2000) (hP : P % 8380417 = 16 * e % 8380417) (p0 : 0 ≤ P) (p1 : P < 8380417)
    (hl : l % 8380417 = (16 * (n * a - 0 + 261880) + 16 * (P / 16)) % 8380417) (l0 : 0 ≤ l) (l1 : l < 8380417)
    (hw : ∀ j, (((plain a n e s1).1 j).val : ℤ) = w) (j) :
    vAt (flat a) (image (flat a) (s1, 0)) heavy (plain a n e s1).1 (plain a n e s1).2.1
      (stored .V (flat a) (image (flat a) (s1, 0)) heavy (plain a n e s1)) j = (l + w) / 16 - 261880 :=
  vAt_eq (s := (s1, 0)) (plain_psi hs hn) (congrFun (scale_zero _) j) (app_unit a n j)
    ((V_eq (m := (0, fun _ => e)) (xi := wide (unit n)) (by rw [modq_zero, app_zero]) j).trans (cast_eq hP.symm)) p0 p1 hl l0 l1 (hw j)
theorem plain_range (he : -9 ≤ e ∧ e ≤ 8) : InRange (0, fun _ => e) := ⟨by simp, fun _ => he⟩
end Small

/-- Under the zero key, a low part of size `γ₂ - β` is refused by the stock signer. -/
theorem edge {κ : Cuts} {r e P X l : ℤ} (he : -9 ≤ e ∧ e ≤ 8) (hr : r = -261692 ∨ r = 261692)
    (hX : X % 8380417 = 16 * (1 * r + e + 261880) % 8380417) (x0 : 0 ≤ X) (x1 : X < 8380417) (hw : (-X) % 16 = 0)
    (hP : P % 8380417 = 16 * e % 8380417) (p0 : 0 ≤ P) (p1 : P < 8380417)
    (hl : l % 8380417 = (16 * (1 * r - 0 + 261880) + 16 * (P / 16)) % 8380417) (l0 : 0 ≤ l) (l1 : l < 8380417)
    (hκ : κ.below = 196 ∧ κ.above = 196 ∧ κ.up = 10 ∧ κ.down = 8) (h1 : κ.least ≤ l / 16 - 261880 ∧ l / 16 - 261880 ≤ κ.most)
    (h2 : -261684 ≤ l / 16 - 261880 ∧ l / 16 - 261880 ≤ 261683) : Strays κ := by
  have hs : Short ((0 : Vec 5 ℤ), 0) := short_zero
  have hn : |(1 : ℤ)| ≤ 2000 := by norm_num
  have hv := plain_v hs hn hP p0 p1 hl l0 l1 fun j => (plain_w1 hn hX x0 x1 j).trans hw
  have ht : image (flat r) ((0 : Vec 5 ℤ), 0) = 0 := image_zero _
  refine strays (flat r) hs (plain_range he) (wide (unit 1)) (passesWith_iff.2 ⟨?_, fun j => ?_, none_counted fun j => ?_⟩)
    fun ct => ?_
  · rw [hκ.1, hκ.2.1]; exact plain_window hs hn
  · rw [hv, add_zero]; exact h1
  · rw [hv, ht, low_zero, scale_zero, hκ.2.2.1, hκ.2.2.2, Pi.zero_apply]; omega
  · intro σ _ c2 _
    have := (size_lt_iff (by norm_num)).1 c2 0
    rw [show σ.z = _ from z_eq (s := (0, 0)) (plain_psi hs hn), rest_eq, modq_zero, scale_zero, sub_zero] at this
    have e : lowBits ((flat r).app (modq (unit 1))) 0 = r :=
      (lowBits_form ..).trans <| lo_of (w := 0) (by rw [app_unit]; simp) (by omega) (by omega)
    omega
theorem low_below : Strays { own with least := -261684 } :=
  edge (r := -261692) (e := 8) (P := 128) (X := 3136) (l := 3136) (by norm_num) (.inl rfl) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [own]) (by norm_num)
theorem low_above : Strays { own with most := 261682 } :=
  edge (r := 261692) (e := -9) (P := 8380273) (X := 8377008) (l := 8377007) (by norm_num) (.inr rfl) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [own]) (by norm_num)

/-! ## The count of hints -/
theorem heavy_range : ∀ j : Fin 256, -47 ≤ (∑ e : Fin 256, if e ≤ j then heavy (j - e) else -heavy (j - e)) ∧
    (∑ e : Fin 256, if e ≤ j then heavy (j - e) else -heavy (j - e)) ≤ 49 := by decide +kernel
theorem scale_const (a : ℤ) (j : Fin (6 * 256)) : ∃ σ : ℤ, -47 ≤ σ ∧ σ ≤ 49 ∧ (j.val < 56 → σ = -47) ∧
    scale heavy (fun _ => a : Vec 6 ℤ) j = σ * a :=
  ⟨_, (heavy_range j.modNat).1, (heavy_range j.modNat).2, fun h => heavy_sum j.modNat (by rw [Fin.coe_modNat]; omega),
    by simp only [scale, ringMul, Int.cast_id, ← sum_mul]⟩
theorem low_flat {a v b : ℤ} (hv : v % 8380417 = 1 * a % 8380417) (v0 : 0 ≤ v) (v1 : v < 8380417) (hb : modpm v 8192 = b) :
    low (image (flat a) (unit 1, 0)) = fun _ => b := funext fun j => by
  have e : ((image (flat a) (unit 1, 0) j).val : ℤ) = v :=
    val_of_int (by rw [image, modq_zero, add_zero, app_unit]; exact cast_eq hv.symm) v0 v1
  rw [low_form, e, hb]
/-- With `t = -272` and `A y = 249152` at each place, `c t₀ = 12737` sets a hint at more than 55 places, on a value that carries. -/
theorem carried {κ : Cuts} (hκ : κ.below = 196 ∧ κ.above = 196 ∧ κ.least = -261683 ∧ κ.most = 261681 ∧ κ.down = 8)
    (h : κ.up = 9 ∨ κ.hints = 1536) : Strays κ := by
  have hn : |(-916 : ℤ)| ≤ 2000 := by norm_num
  have hw (j) : (((plain (-272) (-916) (-9) (unit 1)).1 j).val : ℤ) = 0 :=
    plain_w1 (X := 8176368) hn (by norm_num) (by norm_num) (by norm_num) j
  have hv := plain_v (P := 8380273) (l := 8176367) short_unit hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hw
  have hl := low_flat (a := -272) (v := 8380145) (b := -271) (by norm_num) (by norm_num) (by norm_num) (by decide)
  refine strays (flat (-272)) short_unit (plain_range (e := -9) (by norm_num)) (wide (unit (-916)))
    (passesWith_iff.2 ⟨?_, fun j => ?_, ?_⟩) fun ct => ?_
  · rw [hκ.1, hκ.2.1]; exact plain_window short_unit hn
  · rw [hv, hκ.2.2.1, hκ.2.2.2.1]; norm_num
  · rcases h with h | h
    · refine none_counted fun j => ?_
      obtain ⟨σ, s0, s1, -, e⟩ := scale_const (-271) j
      rw [hv, hl, e, h, hκ.2.2.2.2]; omega
    · rw [h]; exact (card_le_univ _).trans (by simp)
  · intro σ _ _
    refine many fun j hj => (h_eq (s := (unit 1, 0)) (plain_psi short_unit hn) j).2 fun e => ?_
    obtain ⟨x, -, -, hx, e'⟩ := scale_const (-271) j
    have := hw j
    rw [← e, hl, e', hx hj, app_unit, scale_zero, hi_of (w := 1) (e := -261887)
      (by rw [show (1 : ZMod 16).val = 1 from rfl]; simp; norm_num) (by norm_num) (by norm_num)] at this
    exact absurd this (by decide)
/-- With `t = 341` and `A y = 277915` at each place, `c t₀ = -16027` sets a hint at more than 55 places, at the lower end of a cell. -/
theorem lower_hint : Strays { own with down := 7 } := by
  have hn : |(815 : ℤ)| ≤ 2000 := by norm_num
  have hw (j) : (((plain 341 815 8 (unit 1)).1 j).val : ℤ) = 1 :=
    plain_w1 (X := 256431) hn (by norm_num) (by norm_num) (by norm_num) j
  have hv := plain_v (P := 128) (l := 256431) short_unit hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hw
  have hl := low_flat (a := 341) (v := 341) (b := 341) (by norm_num) (by norm_num) (by norm_num) (by decide)
  refine strays (flat 341) short_unit (plain_range (e := 8) (by norm_num)) (wide (unit 815))
    (passesWith_iff.2 ⟨plain_window short_unit hn, fun j => ?_, none_counted fun j => ?_⟩) fun ct => ?_
  · rw [hv]; norm_num [own]
  · obtain ⟨σ, s0, s1, -, e⟩ := scale_const 341 j
    rw [hv, hl, e]; simp only [own]; omega
  · intro σ _ _
    refine many fun j hj => (h_eq (s := (unit 1, 0)) (plain_psi short_unit hn) j).2 fun e => ?_
    obtain ⟨x, -, -, hx, e'⟩ := scale_const 341 j
    have := hw j
    rw [← e, hl, e', hx hj, app_unit, scale_zero, hi_of (w := 0) (e := 261888)
      (by simp; norm_num) (by norm_num) (by norm_num)] at this
    exact absurd this (by decide)
theorem uncounted : Uncounted :=
  ⟨carried ⟨rfl, rfl, rfl, rfl, rfl⟩ (.inl rfl), lower_hint, carried ⟨rfl, rfl, rfl, rfl, rfl⟩ (.inr rfl)⟩

/-! ## The window on the response -/
theorem app_flat_zero (v : Vec 5 Fq) : (flat 0).app v = 0 := by
  funext j; simp [Mat.app, ringMul, flat]
/-- At `ψ = 195` and `m = 287` the response has size `γ₁ - β`. -/
theorem psi_below : Strays { own with below := 195 } := by
  have hs : Short ((0 : Vec 5 ℤ), 0) := short_zero
  have fits : Fits fun _ => -523805 := fun _ => by norm_num
  set d := Drawn.of (flat 0) (maskSample (flat 0) (fun _ => 287, 0)) (wide fun _ => -523805) 0 with hd
  have hψ (i) : (((d.view .V (0, 0) heavy).2.1 i).val : ℤ) = -523805 + scale heavy (0 : Vec 5 ℤ) i + 524000 := by
    change ((wide (fun _ => -523805) i + ((scale heavy (0 : Vec 5 ℤ) i : ℤ) : ZMod M)).val : ℤ) = _
    rw [scale_zero, Pi.zero_apply, Int.cast_zero, add_zero, wide_val fits, add_zero]
  have hv (j) : vAt (flat 0) (image (flat 0) (0, 0)) heavy (d.view .V (0, 0) heavy).1 (d.view .V (0, 0) heavy).2.1
      (stored .V (flat 0) (image (flat 0) (0, 0)) heavy (d.view .V (0, 0) heavy)) j = 0 := by
    have lt : ((d.view .V (0, 0) heavy).1 j).val < 16 := ZMod.val_lt _
    refine (vAt_eq (s := (0, 0)) (n := fun _ => -523805) (W := 0) (S := 0) (P := 0) (l := 4190080) (V := d.V) hψ
      (congrFun (scale_zero _) j) (by rw [app_flat_zero]; simp)
      ((V_eq (m := (fun _ => 287, 0)) (app_flat_zero _) j).trans (by simp)) le_rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl).trans ?_
    omega
  have ht : image (flat 0) ((0 : Vec 5 ℤ), 0) = 0 := image_zero _
  refine strays (flat 0) hs (m := (fun _ => 287, 0)) ⟨fun _ => by norm_num, fun _ => by simp⟩ (wide fun _ => -523805)
    (passesWith_iff.2 ⟨fun i => ?_, fun j => ?_, none_counted fun j => ?_⟩) fun ct => ?_
  · have := hψ i
    rw [scale_zero, Pi.zero_apply] at this
    rw [← hd]; simp only [own, M]; omega
  · rw [hv]; norm_num [own]
  · rw [hv, ht, low_zero, scale_zero]; norm_num [own]
  · intro σ c1 _ _
    have := (size_lt_iff (by norm_num)).1 c1 0
    have h0 := hψ 0
    rw [scale_zero, Pi.zero_apply] at h0
    have e : centred σ.z 0 = -524092 := by
      refine centred_of ?_ (by norm_num) (by norm_num)
      change (((d.view .V (0, 0) heavy).2.1 0).val : Fq) - 524000 - ((287 : ℤ) : Fq) = _
      rw [← Int.cast_natCast, h0]; norm_num
    omega
/-- A key whose product with the challenge is `-β` at the first place. -/
def leaning : Vec 5 ℤ := fun i => if i.val = 0 then -4 else 4
theorem heavy_leaning : scale heavy leaning 0 = -196 := by decide +kernel
/-- At `ξ = 0` and `c s₁ = -β` the value `ψ = M - β` has wrapped, and the test reads another nonce than `w₁` does. -/
theorem psi_above : Strays { own with above := 195 } := by
  have hs : Short (leaning, 0) := ⟨size_le_iff_abs.2 fun i => by unfold leaning; dsimp only; split_ifs <;> norm_num,
    size_zero.trans_le (Nat.zero_le _)⟩
  have hb := heavy_bounds hs (image (flat 1569402) (leaning, 0))
  have fits : Fits (unit (-524000)) := fun i => by
    rcases eq_or_ne i 0 with rfl | e
    · rw [unit_zero]; norm_num
    · rw [unit_ne e]; norm_num
  set d := Drawn.of (flat 1569402) (maskSample (flat 1569402) (0, 0)) (wide (unit (-524000))) 0 with hd
  have hψ (i) : (((d.view .V (leaning, 0) heavy).2.1 i).val : ℤ) = unit 523997 i + scale heavy leaning i + 524000 := by
    change ((wide (unit (-524000)) i + ((scale heavy leaning i : ℤ) : ZMod M)).val : ℤ) = _
    rcases eq_or_ne i 0 with rfl | n
    · rw [add_val, wide_val fits, unit_zero, unit_zero, heavy_leaning]; norm_num
    · rw [psi_small fits (by rw [unit_ne n]; norm_num) (hb.one i), unit_ne n, unit_ne n]
  have hw (j) : (((d.view .V (leaning, 0) heavy).1 j).val : ℤ) = 7 :=
    w1_val (X := 4282521) ((x_const (a := 0) fits (app_unit _ _ j) rfl).trans (cast_eq (by norm_num))) (by norm_num) (by norm_num)
  have hA (j) : (flat 1569402).app (modq (unit 523997)) j = (1 : ℤ) := (app_unit _ _ j).trans (cast_eq (by norm_num))
  have hv (j) : vAt (flat 1569402) (image (flat 1569402) (leaning, 0)) heavy (d.view .V (leaning, 0) heavy).1
      (d.view .V (leaning, 0) heavy).2.1
      (stored .V (flat 1569402) (image (flat 1569402) (leaning, 0)) heavy (d.view .V (leaning, 0) heavy)) j = 1 :=
    vAt_eq (s := (leaning, 0)) (S := 0) (P := 0) (l := 4190096) (V := d.V) hψ (congrFun (scale_zero _) j) (hA j)
      ((V_eq (m := (0, 0)) (by rw [modq_zero, app_zero]) j).trans (by simp)) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (hw j)
  refine strays (flat 1569402) hs Gyre.Online.inRange_zero (wide (unit (-524000)))
    (passesWith_iff.2 ⟨fun i => ?_, fun j => ?_, none_counted fun j => ?_⟩) fun ct => ?_
  · have := hψ i
    have b := abs_le.1 (hb.one i)
    rw [← hd]; simp only [own, M]
    rcases eq_or_ne i 0 with rfl | n
    · rw [unit_zero, heavy_leaning] at this; omega
    · rw [unit_ne n] at this; dsimp only at b; omega
  · rw [hv]; norm_num [own]
  · have := abs_le.1 (hb.low j)
    rw [hv]; simp only [own]; omega
  · intro σ _ _
    refine many fun j _ => (h_eq (s := (leaning, 0)) hψ j).2 fun e => ?_
    have b := abs_le.1 (hb.low j)
    have := hw j
    rw [← e, hA, scale_zero, hi_of (w := 0) (e := 1 + scale heavy (low (image (flat 1569402) (leaning, 0))) j)
      (by simp) (by omega) (by omega)] at this
    exact absurd this (by decide)
theorem wider : Wider := ⟨psi_below, psi_above, low_below, low_above⟩
end DealtWrap.Witness
