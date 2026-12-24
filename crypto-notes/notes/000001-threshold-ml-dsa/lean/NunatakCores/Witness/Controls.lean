import NunatakCores.Witness.Attempt
/-! # One attempt: controls that fail where a condition is dropped -/
noncomputable section
namespace NunatakCores.Witness
open Classical Finset Function Common Common.KeyOnly Local
open scoped ENNReal

/-- The challenge of the answer whose bytes are all zero. -/
abbrev heavy : Chal := sampleInBall fun _ => 0
theorem heavy_eq : ∀ k : Fin 256, heavy k = if k.val = 0 ∨ 208 ≤ k.val then 1 else 0 := by decide +kernel
/-- At the last place of the first polynomial it multiplies a constant vector by 49. -/
theorem heavy_scale {n : ℕ} (τ : ℤ) (i : Fin (n * 256)) (hi : i.modNat = 255) : scale heavy (fun _ => τ : Vec n ℤ) i = 49 * τ := by
  simp only [scale, ringMul, hi, heavy_eq, Int.cast_id, ← sum_mul]
  exact congrArg (· * τ) (by decide +kernel)
theorem short_const {n : ℕ} {τ : ℤ} (h : |τ| ≤ 4) : size (fun _ => τ : Vec n ℤ) ≤ 4 := size_le_iff_abs.2 fun _ => h
theorem short_zero {n : ℕ} : size (0 : Vec n ℤ) ≤ 4 := size_zero.trans_le (Nat.zero_le _)

/-- `DitherShown` at the profile `row`, with the margin `a` in place of `16 β`. -/
def DitherShownWith (a : ℕ) : Prop := ∀ (σ : Setting row) (s : Pair) (ρ : Round row) (x : Draw row) (o : Out),
  Short s → row.OnGrid ρ.J → let ψ' := x.low s ρ.J (sampleInBall o)
  (∀ i, row.above' i + a ≤ (ψ' i).val ∧ (ψ' i).val + row.below' i + a < q) → x.dither = x.top σ ρ - ρ.turn + down 16 ψ'
theorem margin_holds : DitherShownWith (16 * 196) := fun σ s ρ x o => ditherShown row σ s ρ x o row_ok
/-- **Control.** With a margin of `16 β - 1` on (T1), a false lift passes. -/
theorem narrow_window : ¬ DitherShownWith (16 * 196 - 1) := fun h => by
  let x : Draw row := ⟨(⟨0, false, 0⟩, fun _ => ⟨fun i => if i = 255 then 223 else 4190208, true⟩), 0, 0⟩
  let s : Pair := (0, fun _ => -4)
  have hs : Short s := ⟨short_zero, short_const (τ := -4) (by decide)⟩
  have low (i) : x.low s 0 heavy i = (if i = 255 then 223 else 4190208) - 16 * ((scale heavy s.2 i : ℤ) : Fq) := by
    simp only [Draw.low, Draw.point, Draw.xi', moved_zero, x, smul_zero, add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scale_modq]
  have edge : x.low s 0 heavy 255 = 3359 := by
    rw [low, if_pos rfl, heavy_scale _ _ (by decide)]; norm_num
  have := congrFun (h ⟨⟨(), 0, 0⟩, fun _ => (), 0⟩ s ⟨0, 0, ()⟩ x (fun _ => 0) hs (fun _ => by simp) fun i => by
    by_cases e : i = 255
    · subst e; rw [edge]; decide
    · have a := abs_le.1 (abs_shift (fun _ => 0) hs.2 i)
      have := val_mid (x := x.low s 0 heavy i) (e := -16 * scale heavy s.2 i) (by rw [low, if_neg e]; push_cast; ring)
        (abs_le.2 (by simp only [heavy]; omega))
      simp only [heavy, q] at *; omega) 255
  simp only [Pi.add_apply, Pi.sub_apply, down, edge, Draw.top, x, Pi.zero_apply] at this
  rw [if_pos fun _ => by norm_num] at this
  exact absurd this (by decide)
/-- **Control.** For a `J` off the grid, a false lift passes the whole window. -/
theorem off_grid : ¬ ∀ (σ : Setting row) (s : Pair) (ρ : Round row) (x : Draw row) (o : Out), Short s →
    let ψ' := x.low s ρ.J (sampleInBall o)
    row.Window ψ' → x.dither = x.top σ ρ - ρ.turn + down 16 ψ' := fun h => by
  let x : Draw row := ⟨(⟨0, false, 0⟩, fun _ => ⟨fun _ => 4124736, false⟩), 0, 0⟩
  have point : x.point (fun _ => 1) = fun _ => 4190208 := funext fun i => by
    simp only [Draw.point, Draw.xi', x, Profile.moved, row_cell, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num
  have hs : Short 0 := ⟨short_zero, short_zero⟩
  have := congrFun (h ⟨⟨(), 0, 0⟩, fun _ => (), 0⟩ 0 ⟨fun _ => 1, 0, ()⟩ x (fun _ => 0) hs (window_mid hs _ point)) 0
  simp only [Pi.add_apply, down, Draw.low, point, Draw.top, x, Pi.zero_apply, Prod.snd_zero, modq_zero, scale_zero,
    smul_zero, sub_zero] at this
  rw [if_neg fun c => by have := (c 0).2; omega] at this
  exact absurd this (by decide)

/-- Test at the profile `row`, with the margin `a` in place of `8 β`. -/
def TestWith (a : ℕ) (v : View) : Prop :=
  row.Window v.2.1 ∧ ∀ i, row.above i + a ≤ (v.2.2 i).val ∧ (v.2.2 i).val + row.below i + a < q
/-- `OneLaw` under this test. -/
def OneLawWith (a : ℕ) : Prop := ∀ (σ : Setting row) (A : Mat) (s : Pair) (own : Vec 6 ℕ) (ρ : Round row) (o : Out),
  Short s → row.OnGrid ρ.J → let c := sampleInBall o
  (σ.real A own).map (fun x => if TestWith a (x.view s σ ρ c) then some (x.view s σ ρ c, x.release) else none) =
    (σ.pass A (image A s) own ρ c).map fun y => if TestWith a y.1 then some y else none
theorem law_holds : OneLawWith (8 * 196) := fun σ A s own ρ o => oneLaw row σ A s own ρ o row_ok
/-- **Control.** With a margin of `8 β - 1` on (T2), a real release shows a wrap that no simulated pass shows. -/
theorem narrow_response : ¬ OneLawWith (8 * 196 - 1) := fun h => by
  let x := flat 0 (fun i => if i = 255 then 55 else 4190208) true
  let σ := settingOf 0 0 x.items.1
  let s : Pair := (fun _ => 4, 0)
  have hs : Short s := ⟨short_const (by norm_num), short_zero⟩
  have resp (i) : x.resp s heavy i = (if i = 255 then 55 else 4190208) + 8 * ((scale heavy s.1 i : ℤ) : Fq) := by
    simp only [Draw.resp, x, flat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scale_modq]
  have edge : x.resp s heavy 255 = 1623 := by
    rw [resp, if_pos rfl, heavy_scale _ _ (by decide)]; norm_num
  have t : TestWith (8 * 196 - 1) (x.view s σ centre heavy) := ⟨window_mid hs _ (flat_point ..), fun i => by
    simp only [Draw.view]
    by_cases e : i = 255
    · subst e; rw [edge]; decide
    · have a := abs_le.1 (abs_shift (fun _ => 0) hs.1 i)
      have := val_mid (x := x.resp s heavy i) (e := 8 * scale heavy s.1 i) (by rw [resp, if_neg e]; push_cast; ring)
        (abs_le.2 (by simp only [heavy]; omega))
      simp only [heavy, q] at *; omega⟩
  have e := h σ 0 s 0 centre (fun _ => 0) hs centre_grid
  dsimp only at e
  have hx : x ∈ (σ.real 0 0).support := flat_real 0 0 (fun i => if i = 255 then 55 else 4190208) true
  have mem := (congrArg (some (x.view s σ centre heavy, x.release) ∈ ·.support) e).mp
    ((PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, by rw [if_pos t]⟩)
  simp only [Setting.pass, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at mem
  obtain ⟨y, ⟨ψ, -, e', -, m, -, u', -, rfl⟩, hy⟩ := mem
  split_ifs at hy
  obtain ⟨v, r⟩ := Prod.mk.inj (Option.some.inj hy)
  have v' : ψ 255 = 1623 := (congrFun (congrArg (·.2.2) v) 255).trans edge
  have r' := congrArg (Int.cast : ℤ → ZMod 8) (congrFun r 255)
  simp only [Draw.release, x, σ, settingOf, flat, down, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, v', if_true] at r'
  push_cast at r'
  rw [show (8 : ZMod 8) = 0 from rfl, zero_mul, zero_mul, zero_add, zero_add] at r'
  exact absurd r' (by decide)

/-- **Control.** With no dither the view on a uniform `b` is not uniform, since `ψ'` fixes `w₁` in the window. -/
theorem no_dither (σ : Setting row) (A : Mat) (own : Vec 6 ℕ) (o : Out) :
    ((unif _).bind (σ.probe A own)).map (fun x => Draw.view { x with dither := 0 } 0 σ centre (sampleInBall o)) ≠ unif View := fun h => by
  have mem := (congrArg (((1, fun _ => 4190208, 0) : View) ∈ ·.support) h).mpr (PMF.mem_support_uniformOfFintype _)
  obtain ⟨x, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
  have hs : Short 0 := ⟨short_zero, short_zero⟩
  have low : Draw.low { x with dither := 0 } 0 centre.J (sampleInBall o) = fun _ => 4190208 := congrArg (·.2.1) e
  have top : Draw.top { x with dither := 0 } σ centre = 1 := congrArg (·.1) e
  have := congrFun (top_eq row_ok hs o σ centre_grid { x with dither := 0 } (by rw [low]; exact fun _ => by dsimp only; decide)) 0
  rw [top, low] at this
  simp only [centre, down, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Pi.one_apply] at this
  exact absurd this (by decide)
end NunatakCores.Witness
