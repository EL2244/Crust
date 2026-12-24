import DealtWrap.Witness.Base
/-! # Controls on uniform views -/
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
open Gyre.Online (flat unit abs_unit app_unit ball_zero heavy)

theorem wraps : Wraps := by
  intro A s c b xi u d v wrap
  refine ⟨funext fun j => ?_, fun i => ?_⟩
  · have h1 := raised_of (A := A) (s := s) (c := c) (psi := v.2.1) (n := fun i => ((v.2.1 i).val : ℤ) - scale c s.1 i - 524000)
      (fun i => by ring) j
    have h2 : v.2.2 j = raised A xi j + d.V j - 16 * (scale c s.2 j : ℤ) := low_part d j
    have h3 : modq wrap = modq (fun i => ((xi i).val : ℤ) - 524000) -
        modq fun i => ((v.2.1 i).val : ℤ) - scale c s.1 i - 524000 := by
      funext i; simp only [modq, wrap, Pi.sub_apply]; push_cast; ring
    change v.2.2 j - (raised A v.2.1 - 16 • scale c (image A s)) j - d.V j = _
    rw [h1, h2, h3, app_sub, raised_xi, Pi.smul_apply, nsmul_eq_mul, Pi.sub_apply]; push_cast; ring
  · have := add_val (xi i) (scale c s.1 i)
    change ((v.2.1 i).val : ℤ) = _ at this
    refine ⟨((xi i).val + scale c s.1 i) / 1047997, ?_⟩
    simp only [wrap, M, Nat.cast_ofNat]; omega

theorem mem_draw {A : Mat} {ν : PMF (Vec 6 Fq)} {d : Drawn} :
    d ∈ (ν.bind (draw A)).support ↔ ∃ b ∈ ν.support, ∃ xi u, d = .of A b xi u := by
  simp only [draw_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype, true_and]
theorem xi_of_psi {s : Pair} {c : Fin 256 → ℤ} {k : Kind} {d d' : Drawn} (h : (d.view k s c).2.1 = (d'.view k s c).2.1) :
    d.xi = d'.xi := funext fun i => add_right_cancel (congrFun h i)

theorem fourNotUniform : FourNotUniform := by
  intro A s c h
  have all (p : View × Vec 6 Fq) : ∃ b xi u, four s c (.of A b xi u) = p := by
    have : p ∈ (((unif (Vec 6 Fq)).bind (draw A)).map (four s c)).support := by
      rw [h]; exact PMF.mem_support_uniformOfFintype p
    obtain ⟨d, hd, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
    obtain ⟨b, -, xi, u, rfl⟩ := mem_draw.1 hd
    exact ⟨b, xi, u, e⟩
  obtain ⟨b, xi, u, e⟩ := all ((0, 0, 0), 0)
  obtain ⟨b', xi', u', e'⟩ := all ((0, 0, 1), 0)
  obtain rfl : xi = xi' := xi_of_psi (k := .L) ((congrArg (·.1.2.1) e).trans (congrArg (·.1.2.1) e').symm)
  have hV : (Drawn.of A b xi u).V = (Drawn.of A b' xi u').V := (congrArg (·.2) e).trans (congrArg (·.2) e').symm
  have hx : (Drawn.of A b xi u).x = (Drawn.of A b' xi u').x := congrArg (raised A xi + ·) hV
  have h0 : ((Drawn.of A b xi u).view .L s c).2.2 0 = 0 := congrFun (congrArg (·.1.2.2) e) 0
  have h1 : ((Drawn.of A b' xi u').view .L s c).2.2 0 = 1 := congrFun (congrArg (·.1.2.2) e') 0
  rw [low_part] at h0 h1
  rw [hx, h1] at h0
  exact absurd (val_of_int (m := 0) h0 le_rfl (by norm_num)) (by rw [val_of_int (m := 1) (by simp) (by norm_num) (by norm_num)]; norm_num)

theorem noDigit : NoDigit := by
  intro A s k c h
  have all (p : View) : ∃ b xi, (Drawn.of A b xi 0).view k s c = p := by
    have : p ∈ ((unif (Vec 6 Fq)).bind fun b => (unif (Vec 5 (ZMod M))).map fun xi => (Drawn.of A b xi 0).view k s c).support := by
      rw [h]; exact PMF.mem_support_uniformOfFintype p
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 this
    obtain ⟨xi, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    exact ⟨b, xi, e⟩
  obtain ⟨b, xi, e⟩ := all (0, 0, 0)
  obtain ⟨b', xi', e'⟩ := all (1, 0, 0)
  obtain rfl : xi = xi' := xi_of_psi (k := k) ((congrArg (·.2.1) e).trans (congrArg (·.2.1) e').symm)
  have h3 := (congrArg (·.2.2) e).trans (congrArg (·.2.2) e').symm
  have hx : (Drawn.of A b xi 0).x = (Drawn.of A b' xi 0).x := by
    cases k
    · exact congrArg (raised A xi + ·) h3
    · exact sub_left_injective h3
  have h0 : (0 : ZMod 16) - (((Drawn.of A b xi 0).x 0).val : ZMod 16) = 0 := congrFun (congrArg (·.1) e) 0
  have h1 : (0 : ZMod 16) - (((Drawn.of A b' xi 0).x 0).val : ZMod 16) = 1 := congrFun (congrArg (·.1) e') 0
  rw [hx, h1] at h0
  exact absurd h0 (by decide)

theorem ball_eq : sampleInBall (fun _ => 0) = heavy := funext ball_zero
theorem heavy_unit : scale heavy (unit 1) 0 = 1 := by decide +kernel
theorem unit_ne {n : ℤ} {i} (h : i ≠ 0) : unit n i = 0 := Pi.single_eq_of_ne h _
theorem unit_zero (n : ℤ) : unit n 0 = n := Pi.single_eq_same ..
theorem short_unit : Short (unit 1, 0) := ⟨size_le_iff_abs.2 (abs_unit (by norm_num)), size_zero.trans_le (Nat.zero_le _)⟩

theorem fourReadKey : FourReadKey := by
  have ht : image (flat 1) (unit 1, 0) = image (flat 1) (0, fun _ => 1) := funext fun j => by
    rw [image, image, modq_zero, modq_zero, app_zero, add_zero, zero_add, app_unit]; rfl
  refine ⟨flat 1, (unit 1, 0), (0, fun _ => 1), fun _ => 0, short_unit.1, short_unit.2, size_zero.trans_le (Nat.zero_le _),
    size_le_iff_abs.2 fun _ => by norm_num, ht, fun ν h => ?_⟩
  have hb := bounds (fun _ => 0) short_unit 0
  rw [ball_eq] at h hb
  obtain ⟨b, hb'⟩ := ν.support_nonempty
  have fits : Fits (unit 523996) := fun i => by
    rcases eq_or_ne i 0 with rfl | e
    · rw [unit_zero]; norm_num
    · rw [unit_ne e]; norm_num
  have : four (unit 1, 0) heavy (.of (flat 1) b (wide (unit 523996)) 0) ∈
      ((ν.bind (draw (flat 1))).map (four (0, fun _ => 1) heavy)).support := by
    rw [← h]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, mem_draw.2 ⟨b, hb', _, _, rfl⟩, rfl⟩
  obtain ⟨d, hd, e⟩ := (PMF.mem_support_map_iff _ _ _).1 this
  obtain ⟨b', -, xi, u, rfl⟩ := mem_draw.1 hd
  have w1 := congrFun (wraps (flat 1) (unit 1, 0) heavy b (wide (unit 523996)) 0).1 0
  have w2 : stored .L (flat 1) (image (flat 1) (0, fun _ => 1)) heavy ((Drawn.of (flat 1) b' xi u).view .L (0, fun _ => 1) heavy) =
      (Drawn.of (flat 1) b' xi u).V := stored_view fun i => by
    change ((xi i + ((scale heavy (0 : Vec 5 ℤ) i : ℤ) : ZMod M)).val : ℤ) = _
    simp [scale_zero]
  have e1 : (Drawn.of (flat 1) b' xi u).view .L (0, fun _ => 1) heavy =
      (Drawn.of (flat 1) b (wide (unit 523996)) 0).view .L (unit 1, 0) heavy := congrArg (·.1) e
  have e2 : (Drawn.of (flat 1) b' xi u).V = (Drawn.of (flat 1) b (wide (unit 523996)) 0).V := congrArg (·.2) e
  have wrap : (fun i => ((wide (unit 523996) i).val : ℤ) + scale heavy (unit 1) i -
      (((Drawn.of (flat 1) b (wide (unit 523996)) 0).view .L (unit 1, 0) heavy).2.1 i).val) = unit 1047997 := funext fun i => by
    change _ - ((wide (unit 523996) i + ((scale heavy (unit 1) i : ℤ) : ZMod M)).val : ℤ) = _
    rcases eq_or_ne i 0 with rfl | n
    · rw [add_val, wide_val fits, unit_zero, unit_zero, heavy_unit]; norm_num
    · rw [psi_small fits (by rw [unit_ne n]; norm_num) (hb.one i), wide_val fits, unit_ne n, unit_ne n]; ring
  dsimp only at w1
  rw [wrap, ht, ← e1, w2, e2, sub_self, Pi.smul_apply, app_unit, nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul] at w1
  obtain ⟨z, hz⟩ := dvd_of_cast (a := 0) (b := (16 : ℕ) * (1047997 * 1)) (by rw [← w1]; simp)
  omega
end DealtWrap.Witness
