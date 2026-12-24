import Refine.RangeKeys.Proof.Honest.Decodes
import Refine.RangeKeys.Proof.Game.Oracles
/-! # Rounds 6 and 7: the spares and the plan -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec Bridge Classical
open Refine.Nilas (byteList bodyBytes padBytes field)
variable {R : Run}

/-! ## Bytes -/
theorem cut_front {α : Type} (a b : List α) {p n : ℕ} (h : p + n ≤ a.length) : cut (a ++ b) p n = cut a p n := by
  rw [cut, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem number_join (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := by
  induction x with
  | nil => simp [number]
  | cons a x ih => rw [List.cons_append, number_cons, number_cons, ih, List.length_cons, pow_succ]; ring
theorem field_left (x y : Bytes) {b i : ℕ} (h : b * (i + 1) ≤ 8 * x.length) : field b (x ++ y) i = field b x i := by
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le h
  have p : 256 ^ x.length = 2 ^ (8 * x.length) := by rw [pow_mul]; norm_num
  rw [field, field, number_join, p, e, show b * (i + 1) + d = b + d + b * i by ring, pow_add,
    mul_right_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), pow_add, mul_assoc, Nat.add_mul_mod_self_left]
theorem body_length (v : Vec 6 Fq) : (bodyBytes v).length = 4416 := List.length_ofFn
theorem field_body (v : Vec 6 Fq) (y : Bytes) (i : Fin (6 * 256)) : field 23 (bodyBytes v ++ y) i = (v i).val := by
  have := i.isLt
  rw [field_left _ _ (by rw [body_length]; omega), bodyBytes]
  exact Code.field_bitPack _ (fun i => (ZMod.val_lt (v i)).trans (by decide)) (by decide) i
theorem numbers_list {S : List ℕ} (h : ∀ j ∈ S, j ≤ 128) : numbers (byteList S) = S := by
  rw [numbers, byteList, List.map_map]
  exact (List.map_congr_left fun j hj => Nat.mod_eq_of_lt (by have := h j hj; omega)).trans (List.map_id _)
theorem at_idxOf {L : List ℕ} {a : ℕ} (h : a ∈ L) : L[L.idxOf a]! = a := by
  rw [getElem!_pos L _ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

/-! ## The spares -/
theorem spot_curve (h : R.Fair) (i : ℕ) {r : ℕ → Vals} (c : Curve R.g.f (R.sh.values R.g) r) :
    Curve R.g.f (17 * R.sh.spares + 2) fun l => spotValues R.O R.g R.sh R.deal i (r l) := by
  obtain ⟨-, len, -, -, -, -, mem⟩ := sort_facts (O := R.O) h.ok h.fits R.deal i
  have lt : ∀ a ∈ (sort R.O R.g R.sh R.deal i).spare, 1314 * a + 1314 ≤ R.sh.values R.g := fun a ha => by
    have := ((mem a).1 ha).1
    rw [Shape.values]; omega
  unfold spotValues
  generalize (sort R.O R.g R.sh R.deal i).spare = L at len lt
  rw [← len]
  refine (Curve.flatMap fun a ha => c.cut (by have := lt a ha; omega)).append (Curve.range fun k _ => ?_)
  refine Low.sum _ fun j hj => Low.mul_left ?_ _
  have hj := Finset.mem_range.1 hj
  have d := c.cut (p := 1314 * L[j]! + 17) (n := 1314 - 17) (by
    have := lt L[j]! (by rw [getElem!_pos L j hj]; exact List.getElem_mem _); omega)
  simp only [Spec.inner, d.1]
  exact Low.sum _ fun m _ => (d.2 m).mul_right _
theorem lot_values (h : R.Fair) (i : ℕ) {a : ℕ} (ha : a < R.sh.lots R.g) :
    (R.lot i a).σ = cut (R.fresh i) (17 * a) 17 ∧ (R.lot i a).σ.length = 17 ∧ (R.lot i a).values.length = 1314 := by
  obtain ⟨e, o, -⟩ := form_lengths (O := R.O) h.ok R.sh R.sid i a (cut (R.fresh i) (17 * a) 17)
  have l : (R.lot i a).σ.length = 17 := by
    rw [Run.lot, e, cut_length, Run.fresh, vals, List.length_map, List.length_range]; omega
  exact ⟨e, l, by rw [Lot.values, List.length_append, List.length_append, l, show (R.lot i a).op.length = 17 from o, List.length_ofFn]⟩
theorem passes_spot (h : R.Fair) (I : R.Invites) (C : R.Checks) {i : ℕ} (hi : i ∈ R.S) :
    R.counted.Passes R.O R.g i (spotValues R.O R.g R.sh R.deal i (R.pts i 0)) := by
  obtain ⟨-, -, -, -, -, -, mem⟩ := sort_facts (O := R.O) h.ok h.fits R.deal i
  have lt : ∀ a ∈ (sort R.O R.g R.sh R.deal i).spare, a < R.sh.lots R.g := fun a ha => ((mem a).1 ha).1
  have pl := (I.curve i hi).1 0
  have same : ∀ a ∈ (sort R.O R.g R.sh R.deal i).spare, form R.O R.g R.sh R.sid i a (cut (spotValues R.O R.g R.sh R.deal i (R.pts i 0))
      (17 * (sort R.O R.g R.sh R.deal i).spare.idxOf a) 17) = R.lot i a := fun a ha => by
    have piece : ∀ b ∈ (sort R.O R.g R.sh R.deal i).spare, (cut (R.pts i 0) (1314 * b) 17).length = 17 := fun b hb => by
      have := lt b hb
      rw [cut_length, pl, Shape.values]; omega
    have ix := List.idxOf_lt_length_of_mem ha
    obtain ⟨e, l, -⟩ := lot_values h i (lt a ha)
    have := congrArg (List.take 17) (I.values i hi a (lt a ha)).1
    rw [cut, List.take_take, min_eq_left (by norm_num), Lot.values, List.append_assoc, List.take_left' l, e] at this
    rw [spotValues, cut_front _ _ (by rw [length_flatMap piece]; omega), cut_flatMap piece ix, at_idxOf ha, cut, this]
    rfl
  refine ⟨fun a ha => ?_, spot_congr fun a ha => ?_⟩
  · obtain ⟨p, q⟩ := C.parts i hi a (lt a ha)
    exact ⟨(congrArg (·.cm) (same a ha)).trans p.symm, (congrArg (·.body) (same a ha)).trans q.symm⟩
  · have ha' : a ∈ (sort R.O R.g R.sh R.deal i).spare := ha
    have la := lt a ha'
    refine (cut_flatMap (m := 1314) (fun b hb => ?_) (by rw [List.length_range]; exact la)).trans ?_
    · split
      · exact (congrArg (·.values.length) (same b ‹_›)).trans (lot_values h i (List.mem_range.1 hb)).2.2
      · exact List.length_replicate
    · have e : (List.range (R.counted.opened.shape.lots R.g))[a]! = a := by
        rw [getElem!_pos _ a (by rw [List.length_range]; exact la), List.getElem_range]
      rw [e, if_pos ha]
      exact (congrArg (·.values) (same a ha')).trans (I.values i hi a la).1.symm

/-! ## The plan -/
theorem plan_reads (h : R.Fair) (L : R.Lays) : readPlan R.g R.sh R.S R.planReq = .ok R.plan := by
  obtain ⟨s1, s2, s3⟩ := h.sizes
  obtain ⟨k1, k2, k3⟩ := L.makers
  have ol : R.order.length = R.S.length := L.order.length_eq
  have small : ∀ j ∈ R.S, j ≤ 128 := fun j hj => (h.rising.2 j hj).2.trans s3
  have bk : (byteList R.makers).length = R.g.f + 1 := by rw [byteList, List.length_map, k1]
  have bo : (byteList R.order).length = R.order.length := List.length_map _
  have head : (bodyBytes R.sum ++ byteList R.makers).length = 4416 + (R.g.f + 1) := by rw [List.length_append, body_length, bk]
  have p : R.planReq[4416 + (R.g.f + 1)]!.val = R.order.length := by
    rw [Run.planReq, List.append_assoc, List.append_assoc, append_get!, head, if_neg (lt_irrefl _), Nat.sub_self, le_succ]
    exact Nat.mod_eq_of_lt (by omega)
  have K : numbers (cut R.planReq 4416 (R.g.f + 1)) = R.makers := by
    rw [Run.planReq, List.append_assoc, List.append_assoc, cut_append _ _ _ (body_length _) bk]
    exact numbers_list fun j hj => small j (k3 j hj)
  have front : (bodyBytes R.sum ++ byteList R.makers ++ le 1 R.order.length).length = 4416 + (R.g.f + 1) + 1 := by
    rw [List.length_append, head, le_length]
  have P : numbers (cut R.planReq (4416 + (R.g.f + 1) + 1) R.order.length) = R.order := by
    rw [Run.planReq, cut_append _ _ _ front bo]
    exact numbers_list fun j hj => small j (L.order.subset hj)
  have D : R.planReq.drop (4416 + (R.g.f + 1) + 1 + R.order.length) = R.marks :=
    List.drop_left' (by rw [List.length_append, front, bo])
  have len : R.planReq.length = 4416 + (R.g.f + 1) + 1 + R.order.length + 32 * R.sh.usable R.g R.order.length := by
    rw [Run.planReq, List.length_append, List.length_append, front, bo, Run.marks,
      length_flatMap (m := 32) fun _ _ => by rw [short, Code.first_length], List.length_range]
    rfl
  have fld : ∀ i : Fin (6 * 256), field 23 R.planReq i = (R.sum i).val := fun i => by
    rw [Run.planReq, List.append_assoc, List.append_assoc, List.append_assoc, field_body]
  have sum : bodyOf R.planReq = R.sum := funext fun i => by rw [bodyOf, fld, ZMod.natCast_zmod_val]
  simp only [readPlan, p, K, P, D, sum]
  rw [if_neg (not_or.2 ⟨not_not.2 len, not_not.2 fun i hi => (fld ⟨i, hi⟩).trans_lt (ZMod.val_lt _)⟩),
    if_pos ⟨k2, L.order.nodup_iff.2 (rising_nodup h.rising),
      fun i hi => List.mem_of_mem_take (of_decide_eq_true (List.mem_filter.1 hi).2), fun i hi => L.order.subset hi⟩]
  rfl

theorem plans (h : R.Deals) (G : R.Greets) (I : R.Invites) (C : R.Checks) (D : R.Decodes) (L : R.Lays) : R.Plans := by
  have hf := h.toFair
  have on : ∀ l, (R.session l).on R.g = .ok () := fun l => if_pos rfl
  refine ⟨fun l hl => ?_, ?_, fun l _ => ?_⟩
  · have e : (R.S.flatMap fun i => spotValues R.O R.g R.sh R.deal i (R.held l).points[i - 1]!) = R.spot l :=
      List.flatMap_congr fun i hi => by
        rw [show (R.held l).points[i - 1]! = _ from parties_at _ (rising_mem hf.rising hi), if_pos hi]
    rw [← e, DealEchoed.spares, show (R.echoed l).session.on R.g = _ from on l,
      show (R.echoed l).session.links.hold R.O R.g (R.echoed l).deal _ = _ from G.hold R.deal l hl]
    rfl
  · obtain ⟨s1, -, -⟩ := hf.sizes
    have each := fun i hi => spot_curve hf i (I.curve i hi)
    have c : Curve R.g.f ((17 * R.sh.spares + 2) * R.S.length) R.spot := Curve.flatMap each
    have v := D.vectors R.S R.spot _ hf.rising (Nat.mul_pos (by omega) (by omega)) c.1
    have rb := D.robust R.spot _ ((own R.O (R.seed 0 6) (2 * ((17 * R.sh.spares + 2) * R.S.length) + R.g.n)).take
      (2 * ((17 * R.sh.spares + 2) * R.S.length))) c (by simp [own, vals])
    have good : ∀ i ∈ R.S, R.counted.Passes R.O R.g i
        (cut (R.spot 0) ((17 * R.sh.spares + 2) * R.S.idxOf i) (17 * R.sh.spares + 2)) := fun i hi => by
      rw [Run.spot, cut_flatMap (fun j hj => (each j hj).1 0) (List.idxOf_lt_length_of_mem hi), at_idxOf hi]
      exact passes_spot hf I C hi
    have f1 : (R.S.filter fun i => decide (R.counted.Passes R.O R.g i
        (cut (R.spot 0) ((17 * R.sh.spares + 2) * R.S.idxOf i) (17 * R.sh.spares + 2)))) = R.S :=
      List.filter_eq_self.2 fun i hi => decide_eq_true (good i hi)
    have f2 : (R.S.filter fun i => decide (¬ R.counted.Passes R.O R.g i
        (cut (R.spot 0) ((17 * R.sh.spares + 2) * R.S.idxOf i) (17 * R.sh.spares + 2)))) = [] :=
      List.filter_eq_nil_iff.2 fun i hi => by simpa using good i hi
    have sh : R.counted.opened.shape = R.sh := rfl
    have de : R.counted.dealers = R.S := rfl
    unfold Counted.plan
    simp only [sh, de, v, rb, f1, f2]
    rw [if_neg fun c => c.1 rfl, if_neg (by omega)]
    rfl
  · rw [DealEchoed.echo, show (R.echoed l).session.on R.g = _ from on l,
      show readPlan R.g (R.echoed l).session.shape (R.echoed l).counted R.planReq = _ from plan_reads hf L]
    rfl

end Refine.RangeKeys.Honest
