import Refine.MoulinMajorityFull.Proof.PackedCheckWeightsCode
open Moulin moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

def prodOther (ps : List Moulin.Fp) (a : Moulin.Fp) (g : Moulin.Fp → Moulin.Fp) (j : ℕ) : Moulin.Fp := (((ps.take j).filter (· ≠ a)).map g).prod

theorem prodOther_succ (ps : List Moulin.Fp) (a : Moulin.Fp) (g : Moulin.Fp → Moulin.Fp) {j : ℕ} (hj : j < ps.length) :
    prodOther ps a g (j + 1) = if ps[j] = a then prodOther ps a g j else prodOther ps a g j * g ps[j] := by
  unfold prodOther
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append]
  by_cases h : ps[j] = a <;> simp [h]

theorem fp_one : FpOk field.Fp.ONE ∧ fpOf field.Fp.ONE = 1 := by
  unfold field.Fp.ONE FpOk fpOf; simp

theorem fp_eq_ok (a b : U64) (ha : FpOk a) (hb : FpOk b) :
    field.Fp.Insts.CoreCmpPartialEqFp.eq a b ⦃ r => (r = true ↔ fpOf a = fpOf b) ⦄ := by
  unfold field.Fp.Insts.CoreCmpPartialEqFp.eq
  simp only [spec_ok, decide_eq_true_eq]
  exact ⟨fun h => h ▸ rfl, fun h => fpOf_inj ha hb h⟩

theorem fp_ne_ok (a b : U64) (ha : FpOk a) (hb : FpOk b) :
    core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp a b ⦃ r => (r = true ↔ fpOf a ≠ fpOf b) ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  refine spec_bind (fp_eq_ok a b ha hb) fun r hr => ?_
  simp only [spec_ok]
  cases r <;> simp_all
theorem at_slots_below {points : Slice field.Fp} {a : U64} (hp : ∀ x ∈ points.val, FpOk x) (ha : FpOk a) :
    packed.weights.at_slots_loop0 ⟨0#usize, points.len⟩ points a field.Fp.ONE false ⦃ r => FpOk r.1 ∧
      fpOf r.1 = prodOther (points.val.map fpOf) (fpOf a) (fpOf a - ·) points.val.length ∧
      (r.2 = true ↔ fpOf a ∈ points.val.map fpOf) ⦄ := by
  unfold packed.weights.at_slots_loop0
  have one := fp_one
  refine Check.span_loop _ (fun j (s : field.Fp × Bool) => FpOk s.1 ∧
      fpOf s.1 = prodOther (points.val.map fpOf) (fpOf a) (fpOf a - ·) j ∧
      (s.2 = true ↔ fpOf a ∈ (points.val.map fpOf).take j)) _ _ _ _ (by scalar_tac)
    ⟨one.1, by simp [prodOther, one.2], by simp⟩ ?_ ?_
  · rintro i it it' ⟨below, mem⟩ - hlt e ⟨h1, h2, h3⟩
    have hi : i.val < points.val.length := by simpa using hlt
    have hpi : FpOk points.val[i.val] := hp _ (List.getElem_mem _)
    simp only [packed.weights.at_slots_loop0.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    subst hf
    refine spec_bind (fp_eq_ok _ a hpi ha) fun b1 hb1 => ?_
    have hsucc := prodOther_succ (points.val.map fpOf) (fpOf a) (fpOf a - ·) (j := i.val) (by simpa using hi)
    have htake : fpOf a ∈ (points.val.map fpOf).take (i.val + 1) ↔ fpOf a ∈ (points.val.map fpOf).take i.val ∨
        fpOf points.val[i.val] = fpOf a := by
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hi]; simp [eq_comm, or_comm]
    simp only [List.getElem_map] at hsucc
    split
    · next hb =>
      have hq := hb1.1 hb
      refine (spec_ok _).2 ⟨_, rfl, h1, ?_, ?_⟩
      · rw [hsucc, if_pos hq, h2]
      · simp only [true_iff]; exact htake.2 (.inr hq)
    · next hb =>
      have hq : ¬ fpOf points.val[i.val] = fpOf a := fun q => hb (hb1.2 q)
      step as ⟨f1, hf1⟩
      subst hf1
      step as ⟨f2, hf2, ef2⟩
      step as ⟨b2, hb2, eb2⟩
      refine ⟨(b2, mem), rfl, hb2, ?_, ?_⟩
      · rw [eb2, ef2, hsucc, if_neg hq, h2]
      · rw [h3, htake]; simp [hq]
  · rintro it it' ⟨below, mem⟩ e ⟨h1, h2, h3⟩
    simp only [packed.weights.at_slots_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2, ?_⟩
    rw [h3]; simp only [Slice.len_val]; rw [List.take_of_length_le (by simp)]
theorem at_slots_above {points slots : Slice field.Fp} {a ov : U64} (hp : ∀ x ∈ points.val, FpOk x) (ha : FpOk a)
    (hs : ∀ x ∈ slots.val, FpOk x) (ho : FpOk ov) {s : Usize} (hsl : s.val < slots.val.length) :
    packed.weights.at_slots_loop1_loop0 ⟨0#usize, points.len⟩ points a slots s ov ⦃ r => FpOk r ∧
      fpOf r = fpOf ov * prodOther (points.val.map fpOf) (fpOf a) (fpOf slots.val[s.val] - ·) points.val.length ⦄ := by
  unfold packed.weights.at_slots_loop1_loop0
  have hss : FpOk slots.val[s.val] := hs _ (List.getElem_mem _)
  refine Check.span_loop _ (fun j (x : field.Fp) => FpOk x ∧
      fpOf x = fpOf ov * prodOther (points.val.map fpOf) (fpOf a) (fpOf slots.val[s.val] - ·) j) _ _ _ _
    (by scalar_tac) ⟨ho, by simp [prodOther]⟩ ?_ ?_
  · rintro i it it' x - hlt e ⟨h1, h2⟩
    have hi : i.val < points.val.length := by simpa using hlt
    have hpi : FpOk points.val[i.val] := hp _ (List.getElem_mem _)
    simp only [packed.weights.at_slots_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    subst hf
    refine spec_bind (fp_ne_ok _ a hpi ha) fun b1 hb1 => ?_
    have hsucc := prodOther_succ (points.val.map fpOf) (fpOf a) (fpOf slots.val[s.val] - ·) (j := i.val) (by simpa using hi)
    simp only [List.getElem_map] at hsucc
    split
    · next hb =>
      have hq := hb1.1 hb
      step as ⟨f1, hf1⟩
      subst hf1
      step as ⟨f2, hf2⟩
      subst hf2
      step as ⟨f3, hf3, ef3⟩
      step as ⟨y, hy, ey⟩
      refine ⟨y, rfl, hy, ?_⟩
      rw [ey, ef3, h2, hsucc, if_neg hq, mul_assoc]
    · next hb =>
      have hq : fpOf points.val[i.val] = fpOf a := by by_contra q; exact hb (hb1.2 q)
      refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
      rw [hsucc, if_pos hq, h2]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [packed.weights.at_slots_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2⟩
theorem prodOther_all (ps : List Moulin.Fp) (a : Moulin.Fp) (g : Moulin.Fp → Moulin.Fp) : prodOther ps a g ps.length = ((ps.filter (· ≠ a)).map g).prod := by
  unfold prodOther; rw [List.take_of_length_le le_rfl]

theorem at_slots_spec {points slots : Slice field.Fp} {a : U64} (hp : ∀ x ∈ points.val, FpOk x) (ha : FpOk a)
    (hs : ∀ x ∈ slots.val, FpOk x) :
    packed.weights.at_slots points a slots ⦃ r => Check.Tab Check.IsP r.val slots.val.length fun s =>
      if fpOf a ∈ points.val.map fpOf then wtL (points.val.map fpOf) (fpOf a) ((slots.val.map fpOf).getD s 0) else 0 ⦄ := by
  unfold packed.weights.at_slots
  obtain ⟨⟨below, mem⟩, e0, hb1, hb2, hb3⟩ := spec_imp_exists (at_slots_below hp ha)
  simp only [e0, bind_tc_ok]
  obtain ⟨ov, eov, hov, fov⟩ : ∃ ov, (if mem = true then field.Fp.inv below else ok field.Fp.ZERO) = ok ov ∧ FpOk ov ∧
      fpOf ov = if fpOf a ∈ points.val.map fpOf then (fpOf below)⁻¹ else 0 := by
    by_cases hm : mem = true
    · obtain ⟨o, e, h1, h2⟩ := spec_imp_exists (fp_inv_spec below hb1)
      exact ⟨o, by simp [hm, e], h1, by rw [h2, if_pos (hb3.1 hm)]⟩
    · exact ⟨_, by simp [hm], fp_zero.1, by rw [fp_zero.2, if_neg (fun h => hm (hb3.2 h))]⟩
  show ((if mem = true then field.Fp.inv below else ok field.Fp.ZERO) >>= fun ov =>
    packed.weights.at_slots_loop1 ⟨0#usize, slots.len⟩ points a slots ov (alloc.vec.Vec.with_capacity field.Fp slots.len)) ⦃ _ ⦄
  rw [eov, bind_tc_ok]
  unfold packed.weights.at_slots_loop1
  refine Check.span_loop _ (fun j (o : alloc.vec.Vec field.Fp) => Check.Tab Check.IsP o.val j fun s =>
      if fpOf a ∈ points.val.map fpOf then wtL (points.val.map fpOf) (fpOf a) ((slots.val.map fpOf).getD s 0) else 0)
    _ _ _ _ (by scalar_tac) (Check.Tab.nil _) ?_ ?_
  · rintro i it it' o - hlt e h
    have hi : i.val < slots.val.length := by simpa using hlt
    simp only [packed.weights.at_slots_loop1.body, e, bind_tc_ok]
    step with at_slots_above hp ha hs hov (s := i) hi as ⟨y, hy1, hy2⟩
    step as ⟨o1, eo1⟩
    refine ⟨o1, rfl, ?_⟩
    rw [eo1]
    refine h.push ⟨hy1, ?_⟩
    have hl : (points.val).length = (points.val.map fpOf).length := (List.length_map _).symm
    have hb2' : fpOf below = prodOther (points.val.map fpOf) (fpOf a) (fun x => fpOf a - x) (points.val.map fpOf).length := by
      rw [← hl]; exact hb2
    rw [hy2, fov, hl, prodOther_all, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp only [Option.map_some, Option.getD_some]
    split_ifs
    · rw [hb2', prodOther_all, wtL, mul_comm]
    · rw [zero_mul]
  · rintro it it' o e h
    simp only [packed.weights.at_slots_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
def slotW (points slots : List U64) (a : U64) (s : ℕ) : Moulin.Fp :=
  if fpOf a ∈ points.map fpOf then wtL (points.map fpOf) (fpOf a) ((slots.map fpOf).getD s 0) else 0

theorem mu_spec {points slots : Slice field.Fp} {a : U64} {factors : Slice Kp} {K : ℕ} {F : ℕ → MoulinMajority.Check.Kp}
    (hp : ∀ x ∈ points.val, FpOk x) (ha : FpOk a) (hs : ∀ x ∈ slots.val, FpOk x)
    (hf : Check.Tab Check.Is4 factors.val K F) (hK : K ≤ slots.val.length) :
    packed.weights.mu points a slots factors ⦃ r => Check.Is4 r (∑ s ∈ range K, slotW points.val slots.val a s • F s) ⦄ := by
  unfold packed.weights.mu
  obtain ⟨w, ew, hw⟩ := spec_imp_exists (at_slots_spec hp ha hs)
  simp only [ew, zero_eq, bind_tc_ok]
  unfold packed.weights.mu_loop
  have hl := hf.len; have hwl := hw.len
  have z := zF_is
  refine Check.span_loop _ (fun j (x : Kp) => Check.Is4 x (∑ s ∈ range j, slotW points.val slots.val a s • F s)) _ _ _ _
    (by scalar_tac) ⟨z.1, by simp [z.2]⟩ ?_ ?_
  · rintro i it it' x - hlt e h
    have hi : i.val < K := by simpa [hl] using hlt
    simp only [packed.weights.mu_loop.body, e, bind_tc_ok]
    step with Check.tab_slice factors i hf (by omega) as ⟨f, hf1⟩
    step as ⟨g, hg⟩
    have hg' := hw.get i.val (by omega)
    rw [← hg] at hg'
    step as ⟨p, hp1, ep⟩
    step as ⟨q, hq, eq⟩
    refine ⟨q, rfl, hq, ?_⟩
    rw [eq, ep, h.2, hf1.2, hg'.2, sum_range_succ]
    rfl
  · rintro it it' x e h
    simp only [packed.weights.mu_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using h⟩

theorem at_zero_spec {points : Slice field.Fp} {a : U64} (hp : ∀ x ∈ points.val, FpOk x) (ha : FpOk a) :
    packed.weights.at_zero points a ⦃ r => Check.IsP r (if fpOf a ∈ points.val.map fpOf then wtL (points.val.map fpOf) (fpOf a) 0 else 0) ⦄ := by
  unfold packed.weights.at_zero
  have z := fp_zero
  simp only [lift, bind_tc_ok]
  refine spec_bind (at_slots_spec hp ha (slots := Array.to_slice (Array.make 1#usize [field.Fp.ZERO])) (by simp [z.1])) fun w hw => ?_
  step as ⟨g, hg⟩
  have hg' := hw.get 0 (by rw [hw.len]; simp)
  rw [← hg] at hg'
  refine ⟨hg'.1, ?_⟩
  rw [hg'.2]
  simp [z.2]
end Refine.MoulinMajorityFull.Packed
