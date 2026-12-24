import Refine.SeedEngineFirm.Proof.Dispute.Rings.Eight
/-! # Coordinates and calls modulo 2^22 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
namespace Two
variable {m : ℕ}
theorem wideL : (deadL m).Wide := rfl
theorem ofL (l : List ℕ) : (deadL m).ofCoords l = along (zetaL m 22) m (l[·]!) := rfl
theorem elZ_el (a : Array U64 8#usize) : (deadL m).ofCoords (nats a.val) = Gr.el m (zetaL m 22) a.val := Gr.along_el ..
theorem ofL_congr (l l' : List ℕ) (h : ∀ c < (deadL m).parts, l[c]! = l'[c]!) : (deadL m).ofCoords l = (deadL m).ofCoords l' :=
  along_congr _ fun c hc => by rw [h c hc]
theorem nearL {a y} : Near (deadL m) a y ↔ Gr.el m (zetaL m 22) a.val = y ∧ Gr.Tail m a.val := by
  rw [Near, Loose, if_pos wideL, elZ_el]
  exact and_congr_right fun _ => forall_congr' fun c => by rw [Gr.nats_at]; rfl
theorem word22 : (⟨.ofNat _ 22⟩ : Usize).val = 22 := by
  show 22 % 2 ^ System.Platform.numBits = 22
  rcases System.Platform.numBits_eq with e | e <;> rw [e]
variable (hm : Degree m)
include hm
theorem ptL {a y} : (deadL m).IsPt a y ↔ (∀ c < m, wd a c < 2 ^ 22) ∧ Near (deadL m) a y := by
  rw [pt_iff hm.bounds.2.1 ofL_congr, Near, Loose, if_pos wideL]
  exact and_congr_right fun _ => and_comm
theorem coordsL' (l y) (h : (deadL m).Coords l y) : (deadL m).coords y = l := by
  refine coords_of (fun l l' y ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩ => List.ext_getElem (h1.trans k1.symm) fun c a b => ?_) l y h
  have := alongZ_inj hm (by norm_num) (h3.trans k3.symm) (show c < m from a.trans_eq h1)
  rwa [getElem!_pos l c a, getElem!_pos l' c b, Nat.mod_eq_of_lt (b := 2 ^ 22) (h2 _ (List.getElem_mem a)),
    Nat.mod_eq_of_lt (b := 2 ^ 22) (k2 _ (List.getElem_mem b))] at this
theorem smallL (a : ℕ) : small (deadL m) a = a := by
  rw [small, ofL, ← along_const (zetaL m 22) (degree_pos hm) a]
  exact along_congr _ fun c _ => by rcases c with _ | c <;> simp
theorem rootL : Gr.Root m (zetaL m 22) := ⟨two_pow_L (by norm_num), (zetaL_spec hm (by norm_num)).1⟩
theorem embed_inverse (y : GR m 22) : embedL hm (by norm_num) (Ring.inverse y) = Ring.inverse (embedL hm (by norm_num) y) := by
  by_cases u : IsUnit y
  · exact map_unit_inverse _ u
  · rw [Ring.inverse_non_unit _ u, map_zero, Ring.inverse_non_unit]
    rwa [unit_L (by norm_num), red_embedL, ← unit_G hm]
theorem embed_el (l : List U64) : embedL hm (by norm_num) (Gr.el m (genG m 22) l) = Gr.el m (zetaL m 22) l := by
  rw [← Gr.along_el, embedL_along, Gr.along_el]
theorem pt_digits {a : U8} (h : a.val < 2 ^ m) : gr.lift a ⦃ r => (deadL m).IsPt r (digits (zetaL m 22) a.val) ⦄ :=
  spec_mono (Gr.spec_and (Gr.lift_words a) (Gr.lift_spec (z := zetaL m 22) a h hm.bounds.2.1)) fun r ⟨h1, h2⟩ =>
    (ptL hm).2 ⟨fun c hc => by
      rw [wd, Gr.nats_at, h1 c (hc.trans_le hm.bounds.2.1)]; cases a.val.testBit c <;> simp, nearL.2 h2.symm⟩

variable {b : field.Base} (hb : b.«class» = .Wide)
include hb
theorem cut_pt {a y} (h : Near (deadL m) a y) : field.Base.cut b a field.BITS ⦃ r => (deadL m).IsPt r y ⦄ :=
  spec_mono (cut_wide hb a _ (by rw [bits_val]; norm_num)) fun r hr => by
    rw [bits_val] at hr
    refine (ptL hm).2 ⟨fun c _ => hr c ▸ Nat.mod_lt _ (by norm_num), ?_, fun c hc => by
      have := h.2 c hc; rw [← wd] at this ⊢; rw [hr c, this, Nat.zero_mod]⟩
    have := h.1
    rw [Loose, if_pos wideL] at this ⊢
    rw [← this, ofL, ofL, ← along_mod (n := 22) (two_pow_L le_rfl) _ _ ((nats a.val)[·]!)]
    exact along_congr _ fun c _ => congrArg _ (hr c)
theorem subL {a a' x y} (h : Near (deadL m) a x) (h' : Near (deadL m) a' y) : field.Base.sub b a a' ⦃ r => (deadL m).IsPt r (x - y) ⦄ := by
  unfold field.Base.sub
  simp only [Gr.aget a 0#usize (by simp), Gr.aget a' 0#usize (by simp), lift, bind_tc_ok, hb]
  refine spec_bind (Gr.spec_and (Gr.sub_words a a') (Gr.sub_spec (z := zetaL m 22) (rootL hm).1 hm.bounds.2.1 a a')) fun r ⟨h1, h2⟩ => ?_
  rw [nearL] at h h'
  refine cut_pt hm hb (nearL.2 ⟨by rw [h2, h.1, h'.1], fun c hc => ?_⟩)
  by_cases c8 : c < 8
  · rw [h1 c c8, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, h.2 c hc, h'.2 c hc]; simp
  · exact Gr.past r (by simpa using c8)
theorem mulL (he : IsSmall b.e m) {a a' x y} (h : Loose (deadL m) a x) (h' : Loose (deadL m) a' y) :
    field.Base.mul b a a' ⦃ r => (deadL m).IsPt r (x * y) ⦄ := by
  unfold field.Base.mul
  simp only [Gr.aget a 0#usize (by simp), Gr.aget a' 0#usize (by simp), lift, bind_tc_ok, hb]
  rw [Loose, if_pos wideL, elZ_el] at h h'
  exact spec_bind (Gr.mul_spec (rootL hm) he a a') fun r ⟨h1, h2⟩ => cut_pt hm hb (nearL.2 ⟨by rw [h2, h, h'], h1⟩)
theorem inverseL (he : IsSmall b.e m) {a x} (h : Loose (deadL m) a x) :
    field.Base.inverse b a ⦃ r => (deadL m).IsPt r (Ring.inverse x) ⦄ := by
  unfold field.Base.inverse
  simp only [Gr.aget a 0#usize (by simp), lift, bind_tc_ok, hb]
  rw [Loose, if_pos wideL, elZ_el] at h
  exact spec_bind (Gr.inverse_spec (n := 22) (by norm_num) he a) fun r ⟨h1, h2⟩ => cut_pt hm hb (nearL.2 ⟨by
    rw [← embed_el hm, h2, embed_inverse, embed_el, h], h1⟩)
theorem holderL (j : Usize) (hj : j.val + 1 < 2 ^ m) (h32 : j.val < 32) : field.Base.holder b j ⦃ r => (deadL m).IsPt r (pointZ m 22 j.val) ⦄ := by
  unfold field.Base.holder
  simp only [is_wide hb, bind_tc_ok, if_true, lift]
  have e : (UScalar.cast .U8 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
  step as ⟨i, hi⟩
  exact spec_mono (pt_digits hm (by rw [hi, e]; exact hj)) fun r h => by rwa [hi, e] at h
theorem powerL (k : Usize) (hk : k.val < m) : field.Base.power b k ⦃ r => (deadL m).IsPt r (zetaL m 22 ^ k.val) ⦄ := by
  unfold field.Base.power
  simp only [is_wide hb, bind_tc_ok, if_true]
  have m8 := hm.bounds.2.1
  step as ⟨i, hi⟩
  have lt : 2 ^ k.val < 2 ^ m := Nat.pow_lt_pow_right one_lt_two hk
  have e : i.val = 1 * 2 ^ k.val := by
    rw [hi, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by have : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right two_pos m8; simp [U8.size, U8.numBits]; omega)
  exact spec_mono (pt_digits hm (by omega)) fun r h => by rwa [e, digits_shift, digits_one, one_mul] at h
theorem laneL {ring planes d v} (count i : Usize) (hr : (deadL m).narrow ring) (hp : planes = 1 ∨ planes = m)
    (hv : IsVec m planes ring count.val d v) (t : v.There) (hi : i.val < count.val) :
    field.Base.lane b d count i ⦃ r => (deadL m).IsPt r (((deadL m).lanes v).getD i.val 0) ⦄ := by
  obtain ⟨k, rfl, -⟩ := hr
  obtain ⟨l, h, rfl, rfl, ⟨k1, kh, -⟩, ll, u⟩ := hv.z t
  have pm : planes ≤ m := by have := hm.bounds; omega
  have m8 := hm.bounds.2.1
  unfold field.Base.lane field.Base.lane_loop0
  simp only [is_wide hb, bind_tc_ok, if_true]
  refine spec_bind (wide_spec _) fun s es => ?_
  step as ⟨n, en⟩
  have en : n.val = planes := by rw [en]; simp [es, wideOf, ll, Nat.mul_div_cancel _ (show 0 < count.val by omega)]
  refine spec_bind (fill_loop _ (fun c (x : U64) => x.val = (nats l.val)[c * count.val + i.val]!) _ _ _ (by simp) (by simp; omega) ?_ ?_)
    fun r hr => cut_pt hm hb ?_
  · intro c it it' x _ hc e _ _
    simp only [field.Base.lane_loop0.body, e, bind_tc_ok]
    refine spec_bind (wide_spec _) fun s es => ?_
    have b1 : (c.val + 1) * count.val ≤ s.val.length := by rw [es, wideOf, ll]; exact Nat.mul_le_mul_right _ (by omega)
    have := s.property
    rw [Nat.add_mul] at b1
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    refine ⟨y, ?_, by rw [ez]⟩
    rw [Gr.nats_at, ey, ← e1, ← e2, show l.val = s.val from es.symm, getElem!_pos s.val _ (by omega)]
  · intro it it' x e
    simp [field.Base.lane_loop0.body, e]
  · have w (c : ℕ) : wd r c = if c < planes then (nats l.val)[c * count.val + i.val]! else 0 := by
      rw [wd, Gr.nats_at]
      split
      · exact hr.1 c (by simp) (by omega)
      · rw [hr.2 c (.inr (by omega)), Gr.repeat_zero]
    refine ⟨?_, fun c hc => (w c).trans (if_neg (by have : m ≤ c := hc; omega))⟩
    rw [Loose, if_pos wideL, ofL]
    change _ = (lifted m 22 (.two h _)).getD _ _
    simp only [lifted, pointsZ, List.map_map, getD_range_map, if_pos hi, Function.comp]
    refine along_congr _ fun c hc => ?_
    rw [along_pad _ pm, coordsZ_along hm (k1.trans kh) _ hc, ← wd, w]
    split
    · rw [Nat.mod_eq_of_lt (under_get u _)]
    · rfl
end Two

end Refine.SeedEngineFirm.Dispute
