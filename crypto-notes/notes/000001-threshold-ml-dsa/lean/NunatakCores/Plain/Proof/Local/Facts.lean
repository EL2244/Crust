import NunatakCores.Plain.Proof.Local.Order
import Gyre.Online.Proof.LawCount
/-! # A pass, place by place: the response and the low bits of a stock pass -/
noncomputable section
namespace NunatakCores.Plain.Near
open Classical Finset Function Common Common.KeyOnly NunatakCores.Local
open Common.Regularity (hi lo hi_of lo_of centred_of)
open Gyre.Online (Bounds)
variable {p : Profile} {w : Widths}

/-- The view of a draw whose lifts are true. -/
def claimed (κ : Scene p) (x : Draw p) (s : Pair) (c : Chal) : View :=
  (fun i => x.dither i + κ.known.U' i - down 16 (κ.low x s c) i, κ.low x s c, x.resp s c)
/-- The masks lie in their ranges. -/
def InRange (w : Widths) (m : Pair) : Prop :=
  (∀ i, 0 ≤ m.1 i ∧ m.1 i ≤ w.W * w.I - 1) ∧ ∀ i, 0 ≤ m.2 i ∧ m.2 i ≤ w.W' * w.I' - 1
theorem inRange (ok : Ok p w) {m : Pair} (h : m ∈ w.masks.support) : InRange w m := by
  simp only [Widths.masks, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  obtain ⟨-, h1, h2, h3, h4⟩ := ok.sizes
  have e1 : ((w.W * w.I - 1 : ℕ) : ℤ) = w.W * w.I - 1 := by rw [Nat.cast_sub (Nat.mul_pos h1 h2)]; push_cast; rfl
  have e2 : ((w.W' * w.I' - 1 : ℕ) : ℤ) = w.W' * w.I' - 1 := by rw [Nat.cast_sub (Nat.mul_pos h3 h4)]; push_cast; rfl
  exact ⟨fun i => by have := boxInt_range ha i; rw [e1] at this; exact ⟨this.1, by linarith [this.2]⟩,
    fun i => by have := boxInt_range hb i; rw [e2] at this; exact ⟨this.1, by linarith [this.2]⟩⟩
/-- A draw behind `D°` whose bits `u` are those that a true lift of the nonce gives. -/
structure Fits (w : Widths) (κ : Scene p) (A : Mat) (s : Pair) (c : Chal) (x : Draw p) : Prop where
  xi' : x.xi' = planting A x.items.1 x.dither (image A (x.masks.1, -x.masks.2)) (κ.own w A)
  u : ∀ i, x.items.1.u i = κ.arc.g i - κ.arc.U i + down 8 (x.resp s c) i
  range : InRange w x.masks

variable {κ : Scene p} {A : Mat} {s : Pair} {c : Chal} {x : Draw p}
/-- `X' = 16 (A y + m' - c'₀) + U' + 8 G` modulo `q`. -/
theorem low_eq (h : x.xi' = planting A x.items.1 x.dither (image A (x.masks.1, -x.masks.2)) (κ.own w A)) (s : Pair) (c : Chal) :
    κ.low x s c = (16 : Fq) • (A.app (κ.nonce w x) - scale c (modq s.2) + modq (x.masks.2 + κ.known.m' - w.c₀' + fun _ => 261888)) +
      up x.dither + modq κ.known.U' := by
  simp only [Scene.low, h, planting, Scene.own, shift, Scene.nonce, image_neg_mask, modq_add, modq_sub, smul_add, smul_sub, app_add,
    app_sub, smul_inv16']
  abel

theorem z_coeff (F : Fits w κ A s c x) (hv : κ.Valid w) (i)
    (h4 : 8 * (G + w.R - w.c₀ i - 524091) + 7 * w.T ≤ ((x.resp s c i).val : ℤ) ∧ ((x.resp s c i).val : ℤ) < 8 * (G - w.c₀ i + 524091) - 6) :
    let a : ℤ := ((x.resp s c i).val + (κ.arc.g i).val - (x.release i + 8 * κ.known.m i + κ.arc.U i)) / 8 - G + w.c₀ i
    (-524091 ≤ a ∧ a ≤ 524091) ∧ (κ.nonce w x + scale c (modq s.1)) i = a ∧
      8 * (a + x.masks.1 i + κ.known.m i + G - w.c₀ i) + ((x.items.1.u i).val + κ.arc.U i) - (κ.arc.g i).val = (x.resp s c i).val := by
  obtain ⟨k, hk⟩ : (8 : ℤ) ∣ (x.resp s c i).val + (κ.arc.g i).val - (x.items.1.u i).val - κ.arc.U i := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 ?_
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, F.u, down]; ring
  have g0 := ZMod.val_lt (κ.arc.g i); have u0 := ZMod.val_lt (x.items.1.u i)
  have m0 := F.range.1 i; have m1 := hv.2.1 i; have U := hv.1 i
  have R : w.R = (w.T - 1) * (w.W - 1) + (w.W * w.I - 1) := by unfold Widths.R; ring
  have ea : ((x.resp s c i).val + (κ.arc.g i).val - (x.release i + 8 * κ.known.m i + κ.arc.U i) : ℤ) / 8 =
      k - x.masks.1 i - κ.known.m i := by unfold Draw.release; omega
  intro a
  have ha : a = k - x.masks.1 i - κ.known.m i - G + w.c₀ i := by simp only [a, ea]
  refine ⟨by omega, ?_, by omega⟩
  have e := congrArg (Int.cast : ℤ → Fq) hk
  have i8 := inv8
  rw [ha]
  push_cast at e ⊢
  simp only [ZMod.natCast_val, ZMod.cast_id', id, Draw.resp, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  simp only [Scene.nonce, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, modq, up, ZMod.natCast_val]
  push_cast
  linear_combination (8⁻¹ : Fq) * e + (k - scale c (modq s.1) i) * i8

theorem r_coeff (F : Fits w κ A s c x) (hv : κ.Valid w) (k) :
    let v := claimed κ x s c; let V : ℤ := (v.2.1 k).val + (v.1 k).val - 8 * G
    let r : ℤ := (V - ((x.dither k).val + κ.known.U' k)) / 16 - x.masks.2 k - κ.known.m' k + w.c₀' k
    (-((15 * w.T - V) / 16) - (w.R' - w.c₀' k) ≤ r ∧ r ≤ V / 16 + w.c₀' k) ∧
      (A.app (κ.nonce w x) - scale c (modq s.2)) k = 523776 * ((v.1 k).val : Fq) + r ∧
      16 * (r + x.masks.2 k + κ.known.m' k - w.c₀' k) + ((x.dither k).val + κ.known.U' k) + 8 * G - (v.1 k).val = (v.2.1 k).val := by
  intro v V r
  obtain ⟨j, hj⟩ : (16 : ℤ) ∣ (v.2.1 k).val + (v.1 k).val - (x.dither k).val - κ.known.U' k := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 ?_
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, v, claimed, down]; ring
  have u0 := ZMod.val_lt (x.dither k)
  have m0 := F.range.2 k; have m1 := hv.2.2.1 k; have U := hv.2.2.2 k
  have R : w.R' = (w.T - 1) * (w.W' - 1) + (w.W' * w.I' - 1) := by unfold Widths.R'; ring
  have hr : r = j - 261888 - x.masks.2 k - κ.known.m' k + w.c₀' k := by simp only [r, V, G]; omega
  refine ⟨by simp only [V, G] at *; omega, ?_, by simp only [G]; omega⟩
  have e := congrArg (Int.cast : ℤ → Fq) hj
  have l := congrFun (low_eq F.xi' s c) k
  rw [hr]
  push_cast at e ⊢
  rw [ZMod.natCast_zmod_val, show v.2.1 k = κ.low x s c k from rfl, l] at e
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, modq, up] at e ⊢
  push_cast at e
  linear_combination (-523776 : Fq) * e + ((A.app (κ.nonce w x) k - scale c (modq s.2) k) + x.masks.2 k + κ.known.m' k - w.c₀' k +
    261888 - j) * q_zero

/-- What a pass gives. -/
structure Facts (w : Widths) (κ : Scene p) (A : Mat) (s : Pair) (c : Chal) (x : Draw p) : Prop where
  read : (modq fun i => ((x.resp s c i).val + (κ.arc.g i).val - (x.release i + 8 * κ.known.m i + κ.arc.U i)) / 8 - G + w.c₀ i) =
    κ.nonce w x + scale c (modq s.1)
  short : size (centred (κ.nonce w x + scale c (modq s.1))) < 524288 - 196
  psi : ∀ i, 8 * (centred (κ.nonce w x + scale c (modq s.1)) i + x.masks.1 i + κ.known.m i + G - w.c₀ i) +
    ((x.items.1.u i).val + κ.arc.U i) - (κ.arc.g i).val = (x.resp s c i).val
  nonce : highBits (A.app (κ.nonce w x)) = (claimed κ x s c).1
  high : highBits (A.app (κ.nonce w x) - scale c (modq s.2)) = (claimed κ x s c).1
  small : size (lowBits (A.app (κ.nonce w x) - scale c (modq s.2))) < 261888 - 196
  psi' : ∀ k, 16 * (lowBits (A.app (κ.nonce w x) - scale c (modq s.2)) k + x.masks.2 k + κ.known.m' k - w.c₀' k) +
    ((x.dither k).val + κ.known.U' k) + 8 * G - ((claimed κ x s c).1 k).val = (κ.low x s c k).val
  carry : size (centred (scale c (modq (low (image A s))))) < 261888
  few : #{k | highBits (A.app (κ.nonce w x) - scale c (modq s.2) + scale c (modq (low (image A s)))) k ≠ (claimed κ x s c).1 k} ≤ 55
  box : size (centred (κ.nonce w x)) < 524288

theorem facts (hb : Bounds c s (image A s)) (F : Fits w κ A s c x) (hv : κ.Valid w) (ok : κ.Test w (image A s) c (claimed κ x s c)) :
    Facts w κ A s c x := by
  obtain ⟨-, t2, t3, t4, -⟩ := ok
  have hz (i) := z_coeff F hv i ⟨(max_le_iff.1 (t4 i).1).2, (lt_min_iff.1 (t4 i).2).2⟩
  have hr (k) := r_coeff F hv k
  dsimp only at hz hr t2 t3
  have hc (i) := centred_of (hz i).2.1 (by have := (hz i).1; omega) (by have := (hz i).1; omega)
  have hl (k) := lo_of (hr k).2.1 (by have := (hr k).1; have := t2 k; omega) (by have := (hr k).1; have := t2 k; omega)
  refine ⟨funext fun i => (hz i).2.1.symm, (size_lt_iff (by norm_num)).2 fun i => ?_, fun i => ?_, funext fun k => ?_,
    funext fun k => ?_, (size_lt_iff (by norm_num)).2 fun k => ?_, fun k => ?_, ?_, ?_, (size_lt_iff (by norm_num)).2 fun i => ?_⟩
  · have := (hz i).1
    rw [centred, hc]; omega
  · rw [centred, hc]; exact (hz i).2.2
  · have he := abs_le.1 (hb.two k)
    have := (hr k).1; have := t2 k
    have e := (hr k).2.1
    rw [Pi.sub_apply, scale_modq, sub_eq_iff_eq_add, add_assoc, ← Int.cast_add] at e
    rewrite [highBits_form]; exact hi_of e (by omega) (by omega)
  · have := (hr k).1; have := t2 k
    rewrite [highBits_form]; exact hi_of (hr k).2.1 (by omega) (by omega)
  · have := (hr k).1; have := t2 k
    rw [show lowBits _ k = lo _ from rfl, hl]; omega
  · rw [show lowBits _ k = lo _ from rfl, hl]; exact (hr k).2.2
  · rw [← modq_scale]
    refine (size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun k => ?_)
    have := abs_le.1 (hb.low k); omega
  · refine le_trans (card_le_card fun k hk => ?_) t3
    rw [mem_filter] at hk ⊢
    refine ⟨hk.1, by_contra fun no => hk.2 ?_⟩
    have := (hr k).1
    have e := congrArg (· + scale c (modq (low (image A s))) k) (hr k).2.1
    simp only [scale_modq _ (low _)] at e
    rw [add_assoc _ (Int.cast _), ← Int.cast_add, ← scale_modq] at e
    rewrite [highBits_form]; exact hi_of e (by omega) (by omega)
  · have he := abs_le.1 (hb.one i)
    have := (hz i).1
    have e := (hz i).2.1
    rw [Pi.add_apply, scale_modq, ← eq_sub_iff_add_eq, ← Int.cast_sub] at e
    rw [centred, centred_of e (by omega) (by omega)]; omega
end NunatakCores.Plain.Near
