import Refine.MoulinMajorityFull.Proof.CheckSizes
import Refine.MoulinMajorityFull.Proof.FieldWeighSpec
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.WireBits
open Common Moulin MoulinMajority moulin_majority_full.field
open _root_.Rust moulin_majority_full.field.Ext.Insts moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Common (Bytes)
open MoulinMajority.Byte
open Moulin.Engine (nth)

theorem holdsP_tab {l : List U64} {n : ℕ} {z : Vals} : HoldsP l n z ↔ Tab IsP l n fun i => (z i).1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hl : l.length = n := by simpa [nats] using congrArg List.length h
    refine ⟨hl, fun i hi => ?_⟩
    have e : l[i].val = (z i).1.val := by simpa [nats, hi, hl ▸ hi] using congrArg (·[i]?) h
    exact ⟨by rw [FpOk, e]; exact ZMod.val_lt _, by rw [fpOf, e, ZMod.natCast_zmod_val]⟩
  · refine List.ext_getElem (by simp [h.1]) fun i h1 _ => ?_
    have := h.2 i (by simpa using h1)
    simp only [nats, List.getElem_map, List.getElem_range, ← this.2, fpOf]
    exact (ZMod.val_cast_of_lt this.1).symm
theorem holdsQ_tab {l : List U32} {n : ℕ} {z : Vals} : HoldsQ l n z ↔ Tab IsQ l n fun i => (z i).2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hl : l.length = n := by simpa [nats] using congrArg List.length h
    refine ⟨hl, fun i hi => ?_⟩
    have e : l[i].val = (z i).2.val := by simpa [nats, hi, hl ▸ hi] using congrArg (·[i]?) h
    exact ⟨by rw [FqOk, e]; exact ZMod.val_lt _, by rw [fqOf, e, ZMod.natCast_zmod_val]⟩
  · refine List.ext_getElem (by simp [h.1]) fun i h1 _ => ?_
    have := h.2 i (by simpa using h1)
    simp only [nats, List.getElem_map, List.getElem_range, ← this.2, fqOf]
    exact (ZMod.val_cast_of_lt this.1).symm
theorem write_p {s : Slice field.Fp} {n : ℕ} {f : ℕ → Moulin.Fp} (h : Tab IsP s.val n f) (hn : n ≤ 2 ^ 20) :
    wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s ⦃ r => bytes r.val = MoulinMajority.pack [(false, n)] (ofP f) ⦄ :=
  Bits.write_p (holdsP_tab.2 h) (by scalar_tac)
theorem write_q {s : Slice field.Fq} {n : ℕ} {f : ℕ → Common.Fq} (h : Tab IsQ s.val n f) (hn : n ≤ 2 ^ 20) :
    wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s ⦃ r => bytes r.val = MoulinMajority.pack [(true, n)] (ofQ f) ⦄ :=
  Bits.write_q (holdsQ_tab.2 h) (by scalar_tac)
theorem tab_map {α β : Type} {ok : α → Prop} {val : α → β} {l : List α} {n : ℕ} {f : ℕ → β}
    (h : Tab (fun x v => ok x ∧ val x = v) l n f) : (∀ x ∈ l, ok x) ∧ l.map val = (List.range n).map f :=
  ⟨fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (h.2 i hi).1,
    List.ext_getElem (by simp [h.1]) fun i h1 _ => by simpa using (h.2 i (by simpa using h1)).2⟩
theorem weighed_range {B K : Type} [_root_.Field B] [_root_.Field K] [Algebra B K] (r : K) (n : ℕ) (f : ℕ → B) :
    weighed r ((List.range n).map f) = ∑ k ∈ range n, f k • r ^ (k + 1) := by
  simp only [weighed, List.length_map, List.length_range]
  exact sum_congr rfl fun k hk => by simp [List.getD_eq_getElem?_getD, mem_range.1 hk]
theorem weigh_p {r : Kp} {ρ : E4} (hr : Is4 r ρ) {a b : Slice field.Fp} {n m : ℕ} {f : ℕ → Moulin.Fp} (ha : Tab IsP a.val n f)
    (hb : Tab IsP b.val m fun k => f (n + k)) : field.weigh field.Fp.Insts.Moulin_majority_fullFieldScalar
      (Moulin_majority_fullFieldElement 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) r a b
      ⦃ w => Is4 w (∑ k ∈ range (n + m), f k • ρ ^ (k + 1)) ⦄ := by
  refine spec_mono (weigh_spec fpLaws kpElemLaws (by decide) (by decide) r a b hr.1 (tab_map ha).1 (tab_map hb).1) fun w h => ⟨h.1, ?_⟩
  rw [← weighed_range, ← hr.2, ← (tab_map (ha.append hb)).2]; exact h.2
theorem weigh_q {r : field.Kq} {ρ : MoulinMajority.Kq} (hr : Is8 r ρ) {a b : Slice field.Fq} {n m : ℕ} {f : ℕ → Common.Fq} (ha : Tab IsQ a.val n f)
    (hb : Tab IsQ b.val m fun k => f (n + k)) : field.weigh field.Fq.Insts.Moulin_majority_fullFieldScalar
      (Moulin_majority_fullFieldElement 16#usize 5#usize field.Fq.Insts.Moulin_majority_fullFieldScalar) r a b
      ⦃ w => Is8 w (∑ k ∈ range (n + m), f k • ρ ^ (k + 1)) ⦄ := by
  refine spec_mono (weigh_spec fqLaws kqElemLaws (by decide) (by decide) r a b hr.1 (tab_map ha).1 (tab_map hb).1) fun w h => ⟨h.1, ?_⟩
  rw [← weighed_range, ← hr.2, ← (tab_map (ha.append hb)).2]; exact h.2
theorem kq_add {x y : field.Kq} {s t : MoulinMajority.Kq} (hx : Is8 x s) (hy : Is8 y t) :
    field.Ext.Insts.CoreOpsArithAddExtExt.add field.Fq.Insts.Moulin_majority_fullFieldScalar x y ⦃ r => Is8 r (s + t) ⦄ := hx.2 ▸ hy.2 ▸ kq_add_spec x y hx.1 hy.1
theorem kq_read {l : Slice field.Fq} {n : ℕ} {f : ℕ → Common.Fq} (hl : Tab IsQ l.val n f) (hn : 16 ≤ n) :
    (Moulin_majority_fullFieldElement 16#usize 5#usize field.Fq.Insts.Moulin_majority_fullFieldScalar).read l 0#usize ⦃ r => Is8 r (coordsq.symm fun c => f c) ⦄ := by
  have := hl.1
  refine spec_mono (kqElemLaws.read l 0#usize (by scalar_tac) (tab_map hl).1) fun r ⟨h, e⟩ => ⟨h, ?_⟩
  rw [LinearEquiv.eq_symm_apply]; funext c
  exact (e c).trans ((hl.2 _ _).2.trans (congrArg f (Nat.zero_add c)))
theorem is8_tab {x : field.Kq} {v : MoulinMajority.Kq} (h : Is8 x v) : Tab IsQ x.val 16 (nth (coordsq v)) := by
  have hl : x.val.length = 16 := by simp
  obtain ⟨h, rfl⟩ := h
  refine ⟨hl, fun i hi => ⟨h ⟨i, hl ▸ hi⟩, ?_⟩⟩
  rw [nth, dif_pos (hl ▸ hi), coordsq_kqOf]; rfl

theorem pack_p (n : ℕ) (v : Vals) : MoulinMajority.pack [(false, n)] (ofP fun k => (v k).1) = MoulinMajority.pack [(false, n)] v :=
  pack_congr _ _ _ (fun _ _ => rfl) fun i hi => absurd hi (by simp [Form.span, span])
theorem pack_q (n : ℕ) (v : Vals) : MoulinMajority.pack [(true, n)] (ofQ fun k => (v k).2) = MoulinMajority.pack [(true, n)] v :=
  pack_congr _ _ _ (fun i hi => absurd hi (by simp [Form.span, span])) fun _ _ => rfl
theorem length_of_pack {l : List U8} {f : Form} {v : Vals} (h : bytes l = MoulinMajority.pack f v) : l.length = Form.size f := by
  rw [← bytes_length, h]; exact pack_length f v
theorem fit_sum_p {r : Kp} {ρ : E4 × MoulinMajority.Kq} (hr : Is4 r ρ.1) {a b : Slice field.Fp} {n m m' : ℕ} {v : Vals}
    (ha : Tab IsP a.val n fun k => (v k).1) (hb : Tab IsP b.val (m + 8) fun k => (v (n + k)).1) :
    check.fit_sum field.Fp.Insts.Moulin_majority_fullFieldScalar (Moulin_majority_fullFieldElement 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) r a b
      ⦃ w => bytes w.val = MoulinMajority.pack [(false, 8)] (fitSum (n + m, m') ρ v) ⦄ := by
  have := hb.1
  unfold check.fit_sum
  simp only [Moulin_majority_fullFieldElement.DEGREE, Moulin_majority_fullFieldElement.read,
    Moulin_majority_fullFieldElement.values, bind_tc_ok]
  step as ⟨i, hi⟩; step as ⟨l, bl, _, _, e1, e2⟩
  have hi : i.val = m := by scalar_tac
  have h1 := hb.take (Nat.le_add_right m 8); have h2 := hb.drop m
  rw [← hi, ← e1, hi] at h1; rw [← hi, ← e2, hi] at h2
  step with kp_at h2 as ⟨x, hx⟩; step with weigh_p hr ha h1 as ⟨y, hy⟩; step as ⟨z, hz⟩
  step with write_p (s := z.to_slice) (n := 8) (Array.val_to_slice z ▸ is4_iff.1 hz) as ⟨w, hw⟩
  step as ⟨u, hu⟩
  rw [hu, hw, ← pack_p 8 (fitSum _ _ _)]
  congr 2; funext k
  simp [fitSum, narrow, wide, skip, part, quadAt, Nat.add_assoc]
theorem fit_sum_q {r : field.Kq} {ρ : E4 × MoulinMajority.Kq} (hr : Is8 r ρ.2) {a b : Slice field.Fq} {n m m' : ℕ} {v : Vals}
    (ha : Tab IsQ a.val n fun k => (v k).2) (hb : Tab IsQ b.val (m + 16) fun k => (v (n + k)).2) :
    check.fit_sum field.Fq.Insts.Moulin_majority_fullFieldScalar (Moulin_majority_fullFieldElement 16#usize 5#usize field.Fq.Insts.Moulin_majority_fullFieldScalar) r a b
      ⦃ w => bytes w.val = MoulinMajority.pack [(true, 16)] (fitSum (m', n + m) ρ v) ⦄ := by
  have := hb.1
  unfold check.fit_sum
  simp only [Moulin_majority_fullFieldElement.DEGREE, Moulin_majority_fullFieldElement.values, bind_tc_ok]
  step as ⟨i, hi⟩; step as ⟨l, bl, _, _, e1, e2⟩
  have hi : i.val = m := by scalar_tac
  have h1 := hb.take (Nat.le_add_right m 16); have h2 := hb.drop m
  rw [← hi, ← e1, hi] at h1; rw [← hi, ← e2, hi] at h2
  step with kq_read h2 as ⟨x, hx⟩; step with weigh_q hr ha h1 as ⟨y, hy⟩; step with kq_add hx hy as ⟨z, hz⟩
  step with write_q (s := z.to_slice) (n := 16) (Array.val_to_slice z ▸ is8_tab hz) as ⟨w, hw⟩
  step as ⟨u, hu⟩
  rw [hu, hw, ← pack_q 16 (fitSum _ _ _)]
  congr 2; funext k
  simp [fitSum, narrow, wide, skip, Nat.add_assoc]
theorem pack_pq (a b : ℕ) (v : Vals) : MoulinMajority.pack [(false, a), (true, b)] v = MoulinMajority.pack [(false, a)] v ++ MoulinMajority.pack [(true, b)] v := by
  simp [MoulinMajority.pack, skip, span]

theorem listed_other (c : check.Check) (h : c.points.plain.val = []) (k : Usize) : check.Check.listed c k ⦃ r => r.val = [] ⦄ := by
  unfold check.Check.listed
  step as ⟨v, hv⟩
  simp [alloc.vec.Vec.is_empty, hv, h]
theorem listed_coin (c : check.Check) {N : ℕ} {ch : ℕ → Moulin.Fp} (hc : Tab IsP c.points.plain.val N ch) (hN : 24 ≤ N) (k : Usize)
    (hk : k.val < 3) {m : ℕ} {g : ℕ → Common.Fq} (hq : k.val = 0 → Tab IsQ c.points.plain_q.val m g ∧ 16 ≤ m) :
    check.Check.listed c k ⦃ r => bytes r.val = MoulinMajority.pack (if k.val = 0 then [(false, 8), (true, 16)] else [(false, 8)])
      (narrow (quadAt ch (8 * k.val), coordsq.symm fun c => g c)) ⦄ := by
  have := hc.1
  have e4 (y : MoulinMajority.Kq) : MoulinMajority.pack [(false, 8)] (ofP fun i => ch (8 * k.val + i)) = MoulinMajority.pack [(false, 8)] (narrow (quadAt ch (8 * k.val), y)) :=
    pack_congr _ _ _ (fun i hi => by have : i < 8 := hi; simp [ofP, narrow, quadAt, nth, this])
      fun i hi => absurd hi (by simp [Form.span, span])
  unfold check.Check.listed check.PLAIN_Q
  step as ⟨v, hv⟩; subst hv
  have : c.points.plain.val.isEmpty = false := by rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
  simp only [alloc.vec.Vec.is_empty, this, bind_tc_ok, Bool.false_eq_true, if_false]
  step as ⟨v, hv⟩; subst hv
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨s, hs, _⟩
  have h1 := hc.slice (a := i.val) (b := i2.val) (by omega)
  rw [← hs, show i2.val - i.val = 8 by omega, hi] at h1
  step with write_p h1 as ⟨w, hw⟩; step as ⟨w1, e1⟩; subst e1
  have l1 : w1.val.length = 44 := length_of_pack hw
  split <;> rename_i h0
  · have h0 : k.val = 0 := by scalar_tac
    obtain ⟨hq, this⟩ := hq h0
    have := hq.1
    step as ⟨v, hv⟩; subst hv
    step as ⟨s, hs, _⟩
    have h2 : Tab IsQ s.val 16 g := by rw [hs]; exact hq.take ‹16 ≤ m›
    step with write_q h2 as ⟨w, hw'⟩; step as ⟨w2, e2⟩; step as ⟨v1, e3⟩; step as ⟨v2, e4'⟩; subst e2 e3 e4'
    have l2 : v2.val.length = 46 := length_of_pack hw'
    refine spec_mono (joined_spec _ _ (by simp only [deref_val]; scalar_tac)) fun r hr => ?_
    rw [hr, deref_val, deref_val, bytes_append, hw, hw', if_pos h0, pack_pq, e4 (coordsq.symm fun c => g c)]
    refine congrArg (List.append _) ?_
    exact pack_congr _ _ _ (fun i hi => absurd hi (by simp [Form.span, span]))
      fun i hi => by have : i < 16 := hi; simp [ofQ, narrow, nth, this]
  · have h0 : k.val ≠ 0 := by scalar_tac
    step as ⟨v, hv⟩; subst hv
    step as ⟨s, hs, _⟩
    have h2 : Tab IsQ s.val 0 g := by rw [hs]; exact Tab.nil g
    step with write_q h2 as ⟨w, hw'⟩; step as ⟨w2, e2⟩; step as ⟨v1, e3⟩; step as ⟨v2, e4'⟩; subst e2 e3 e4'
    have l2 : v2.val.length = 0 := length_of_pack hw'
    refine spec_mono (joined_spec _ _ (by simp only [deref_val]; scalar_tac)) fun r hr => ?_
    rw [hr, deref_val, deref_val, List.length_eq_zero_iff.1 l2, List.append_nil, hw, if_neg h0, e4]
end Refine.MoulinMajorityFull.Check
