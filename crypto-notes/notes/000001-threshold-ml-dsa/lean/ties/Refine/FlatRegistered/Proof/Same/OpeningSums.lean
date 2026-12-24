-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.OpeningSets
/-! # The last tests of the opening -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (ringClaim ringWeight)
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (cat)
open Rust (range_loop)
variable {n : ℕ} {p : ℕ → L}

theorem blocks_spec (point : Slice e.E) (a b : Usize) (h : Pt IsL point.val n p) (ha : a.val < n) (hb : b.val ≤ a.val) :
    opening.blocks point a b ⦃ r => toL r.val[0]! = 1 + p a.val ∧ toL r.val[1]! = p a.val * ∏ i ∈ Ico b.val a.val, (1 + p i) ⦄ := by
  unfold opening.blocks opening.blocks_loop
  step with slice_get h a ha as ⟨x, hx⟩
  refine WP.spec_bind (range_loop _ a.val (fun j z => b.val ≤ j ∧ toL z = p a.val * ∏ i ∈ Ico b.val j, (1 + p i))
    (fun z => toL z = p a.val * ∏ i ∈ Ico b.val a.val, (1 + p i)) _ _ rfl hb ⟨le_rfl, by simp [hx]⟩ ?_ ?_) fun z hz => ?_
  · rintro i it it' z hi e ⟨h1, hz⟩
    simp only [opening.blocks_loop.body, e, bind_tc_ok]
    step with slice_get h i (by omega) as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    exact ⟨w, rfl, by omega, by rw [hw, hz, hv, hu, prod_Ico_succ_top h1, mul_assoc]⟩
  · intro it z e hz
    simp only [opening.blocks_loop.body, e, bind_tc_ok]
    exact ⟨z, rfl, hz.2⟩
  · step with slice_get h a ha as ⟨u, hu⟩
    step as ⟨v, hv⟩
    exact ⟨hu ▸ hv, hz⟩
theorem nonzero_spec (a : e.E) :
    core.cmp.PartialEq.ne.trait_default e.E.Insts.CoreCmpPartialEqE a e.E.ZERO ⦃ r => r = true ↔ toL a ≠ 0 ⦄ := by
  obtain ⟨r, hr, h⟩ := WP.spec_imp_exists (eq_spec a e.E.ZERO)
  rw [toL_ZERO] at h
  have : core.cmp.PartialEq.ne.trait_default e.E.Insts.CoreCmpPartialEqE a e.E.ZERO = ok (!r) := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, e.E.Insts.CoreCmpPartialEqE, hr]
  rw [this, WP.spec_ok, Ne, ← h]
  simp
theorem none_zero_spec (pt : Slice e.E) (h : Pt IsL pt.val n p) : opening.none_zero pt ⦃ r => r = true ↔ ∀ b < n, p b ≠ 0 ⦄ := by
  unfold opening.none_zero opening.none_zero_loop
  refine range_loop _ n (fun j (r : Bool) => r = true ↔ ∀ b < j, p b ≠ 0) _ _ _ (by simpa using h.1) (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    simp only [opening.none_zero_loop.body, e, bind_tc_ok]
    step with slice_get h i hi as ⟨u, hu⟩
    step with nonzero_spec u as ⟨b, hb⟩
    exact ⟨_, rfl, by rw [Bool.and_eq_true, hr, hb, hu, Nat.forall_lt_succ_right]⟩
  · intro it r e hr
    simp only [opening.none_zero_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, hr⟩
/-- The result of a job: a verdict and a term of the weight. -/
def JobIs (x : Bool × e.E) (v : Prop × L) : Prop := (x.1 = true ↔ v.1) ∧ toL x.2 = v.2
theorem job_get {J : ℕ → Prop × L} {jobs : Slice (Bool × e.E)} (h : Pt JobIs jobs.val n J) (i : Usize) (hi : i.val < n) :
    jobs.index_usize i ⦃ b z => JobIs (b, z) (J i.val) ⦄ :=
  WP.spec_mono (Slice.index_usize_spec jobs i (hi.trans_eq h.1.symm)) fun _ hz => hz ▸ h.get (hi.trans_eq h.1.symm)
theorem all_open_spec {J : ℕ → Prop × L} (jobs : Slice (Bool × e.E)) (h : Pt JobIs jobs.val n J) :
    opening.all_open jobs ⦃ r => r = true ↔ ∀ i < n, (J i).1 ⦄ := by
  unfold opening.all_open opening.all_open_loop
  refine range_loop _ n (fun j (r : Bool) => r = true ↔ ∀ b < j, (J b).1) _ _ _ (by simpa using h.1) (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    simp only [opening.all_open_loop.body, e, bind_tc_ok]
    step with job_get h i hi as ⟨b, z, h2⟩
    exact ⟨_, rfl, by rw [Bool.and_eq_true, hr, show b = true ↔ _ from h2.1, Nat.forall_lt_succ_right]⟩
  · intro it r e hr
    simp only [opening.all_open_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, hr⟩
theorem weight_of_spec {J : ℕ → Prop × L} (jobs : Slice (Bool × e.E)) (h : Pt JobIs jobs.val n J) :
    opening.weight_of jobs ⦃ r => toL r = ∑ i ∈ range n, (J i).2 ⦄ := by
  unfold opening.weight_of opening.weight_of_loop
  refine range_loop _ n (fun j r => toL r = ∑ i ∈ range j, (J i).2) _ _ _ (by simpa using h.1) (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' r hi e hr
    simp only [opening.weight_of_loop.body, e, bind_tc_ok]
    step with job_get h i hi as ⟨b, z, h2⟩
    step as ⟨w, hw⟩
    exact ⟨w, rfl, by rw [hw, hr, show toL z = _ from h2.2, sum_range_succ]⟩
  · intro it r e hr
    simp only [opening.weight_of_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, hr⟩
theorem outside_one_spec {x : opening.Outside} {v : L × L × ℕ} (h : OutsideIs x v) (pt : Slice e.E) (hp : Pt IsL pt.val n p)
    (hn : v.2.2 ≤ n) : x.weight pt ⦃ r => toL r = Flat203.outsideWeight p v ⦄ := by
  unfold opening.Outside.weight opening.Outside.weight_loop
  obtain ⟨h1, h2, h3⟩ := h
  refine range_loop _ v.2.2 (fun j (s : e.E × e.E) => toL s.1 = v.1 * ∏ t ∈ range j,
    (1 + p (v.2.2 - 1 - t) + p (v.2.2 - 1 - t) * v.2.1 ^ 2 ^ t) ∧ toL s.2 = v.2.1 ^ 2 ^ j) _ _ _ h3 (by simp)
    ⟨by simpa using h1, by simpa using h2⟩ ?_ ?_
  · rintro i it it' ⟨s, z⟩ hi e ⟨hs, hz⟩
    dsimp only at hs hz
    simp only [opening.Outside.weight_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨k', hk'⟩
    step with slice_get hp k' (by omega) as ⟨u, hu⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨s', hs'⟩
    step as ⟨z', hz'⟩
    exact ⟨(s', z'), rfl, by rw [hs', hs, hd, ha, hb, hu, hz, hk', hk, h3, prod_range_succ, mul_assoc],
      by rw [hz', hz, ← pow_mul, pow_succ]⟩
  · rintro it ⟨s, z⟩ e hs
    simp only [opening.Outside.weight_loop.body, e, bind_tc_ok]
    refine ⟨s, rfl, hs.1.trans ?_⟩
    rw [Flat203.outsideWeight, ← prod_range_reflect]
    exact congrArg _ (prod_congr rfl fun t ht => by
      rw [show v.2.2 - 1 - (v.2.2 - 1 - t) = t by have := mem_range.1 ht; omega])
theorem sum_getD {α : Type} (l : List α) (f : α → L) : (l.map f).sum = ∑ i ∈ range l.length, (l.map f).getD i 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.map_append, List.sum_append, List.length_append, List.length_singleton, sum_range_succ, ih]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [List.getD_append _ _ _ _ (by simpa using hi)]
    · simp

variable [X : Ext] {c : Ctx}
theorem new_spec (claim : e.E) (size : Usize) :
    opening.Opened.new claim size ⦃ r => OpenedIs c size.val r (Flat203.Opened.mk (F := c.F) (toL claim) size.val 0 [] []) ⦄ := by
  unfold opening.Opened.new
  step with alloc.vec.from_elem_spec e.E.Insts.CoreCloneClone e.E.ZERO size rfl as ⟨t, ht, ht'⟩
  exact ⟨rfl, rfl, ⟨ht', fun i hi => by simp [IsL, ht, hi, toL_ZERO]⟩, .nil, .nil, le_rfl, by simp, by simp⟩
theorem outside_weight_spec {x : opening.Opened} {o} {total : ℕ} (h : OpenedIs c total x o) : x.outside_weight ⦃ r =>
    toL r = ((o.outside (F := c.F)).map (Flat203.outsideWeight (o.point (F := c.F)))).sum ⦄ := by
  unfold opening.Opened.outside_weight opening.Opened.outside_weight_loop
  have hl := h.outside.length_eq
  rw [sum_getD]
  refine range_loop _ (o.outside (F := c.F)).length (fun j r => toL r = ∑ i ∈ range j,
    ((o.outside (F := c.F)).map (Flat203.outsideWeight (o.point (F := c.F)))).getD i 0) _ _ _ (by simpa using hl) (by simp)
    (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' r hi e hr
    simp only [opening.Opened.outside_weight_loop.body, e, bind_tc_ok]
    have hi' : i.val < x.outside.val.length := hl ▸ hi
    have ho : OutsideIs x.outside.val[i.val] (o.outside (F := c.F))[i.val] := h.outside.get hi' hi
    step as ⟨u, hu⟩
    step with outside_one_spec (hu ▸ ho) _ h.point.deref (h.within.2.2 _ (List.getElem_mem _)) as ⟨a, ha⟩
    step as ⟨w, hw⟩
    exact ⟨w, rfl, by rw [hw, hr, ha, sum_range_succ]; simp [hi]⟩
  · intro it r e hr
    simp only [opening.Opened.outside_weight_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, hr⟩

section
variable {x : opening.Opened} {o : Flat203.Opened (F := c.F) L} {total : ℕ} {start : oracle.plain.keyed.Start}
  {groups : Slice opening.Group} {ys : ℕ → Flat203.Layout} {Gs : ℕ → Flat203.Group L} {factors : Array e.E 3#usize}
  {f factor : ℕ → L}
variable (c o ys Gs f factor) in
/-- What job i gives: first the sets, then the groups. -/
def jobOf (i : ℕ) : Prop × L := let sets := o.sets (F := c.F); let g := i - sets.length
  if h : i < sets.length then (sets[i].Opens (F := c.F) c.g (tape c), factor i * sets[i].weight (F := c.F) (o.point (F := c.F)))
  else (True, f (2 * g) * (Gs g).weight (ys g) (o.point (F := c.F)))
theorem job_spec (h : OpenedIs c total x o) (hst : RootsOk c start) (hg : groups.length ≤ 2 ∧
      ∀ i (hi : i < groups.val.length), GroupIs (ys i) groups.val[i] (Gs i) ∧ (ys i).rows ≤ total ∧ (ys i).columns ≤ 12)
    (hf : Pt IsL factors.val 3 f) (hfactor : ∀ i, factor i = if i < groups.length then f i else 1) (i : Usize)
    (hi : i.val < x.sets.length + groups.length) :
    x.job start groups factors i ⦃ r => JobIs r (jobOf c o ys Gs f factor i.val) ⦄ := by
  unfold opening.Opened.job jobOf
  have hl := h.sets.length_eq
  have h2 : groups.val.length ≤ 2 := hg.1
  dsimp only
  split
  · have c1 : i.val < x.sets.val.length := by scalar_tac
    rw [dif_pos (hl ▸ c1)]
    have key : (if i < groups.len then Array.index_usize factors i else e.E.ONE) ⦃ r => toL r = factor i.val ⦄ := by
      rw [hfactor]
      split
      · have c2 : i.val < groups.length := by scalar_tac
        rw [if_pos c2, index_eq factors i (by simp; scalar_tac)]
        exact (WP.spec_ok _).2 (hf.2 i.val (by scalar_tac))
      · rw [if_neg (by scalar_tac)]; exact ONE_spec
    step with key as ⟨a, ha⟩
    have hs : AskedIs c x.sets.val[i.val] ((o.sets (F := c.F))[i.val]'(hl ▸ c1)) := h.sets.get c1 (hl ▸ c1)
    step as ⟨s, es⟩
    step with hst s _ (es ▸ hs) as ⟨b, hb⟩
    step as ⟨s', es'⟩
    step with set_weight_spec (es' ▸ hs) _ h.point.deref (h.within.2.1 _ (List.getElem_mem _)) as ⟨w, hw⟩
    step as ⟨z, hz⟩
    exact ⟨hb, by rw [hz, ha, hw]⟩
  · have c1 : ¬ i.val < x.sets.val.length := by scalar_tac
    rw [dif_neg (hl ▸ c1), ← hl]
    step as ⟨g, hg'⟩
    have eg : g.val = i.val - x.sets.val.length := by scalar_tac
    have c2 : g.val < groups.val.length := by scalar_tac
    step as ⟨k, hk⟩
    rw [index_eq factors k (by simp; omega)]
    simp only [bind_tc_ok]
    step as ⟨u, hu⟩
    step with group_weight_spec (hu ▸ (hg.2 _ c2).1) _ h.point.deref (hg.2 _ c2).2.1 as ⟨w, hw⟩
    step as ⟨z, hz⟩
    exact ⟨by simp, by rw [hz, hw, ← eg, show toL factors.val[k.val]! = f k.val from hf.2 _ (by omega), hk]⟩
end

theorem close_spec {R : Type} (rn : run.Runner R) (r0 : R) {x : opening.Opened} {o} {total : ℕ} (h : OpenedIs c total x o)
    {start : oracle.plain.keyed.Start} (hst : RootsOk c start) (groups : Slice opening.Group) {ys : ℕ → Flat203.Layout}
    {Gs : ℕ → Flat203.Group L} (hg : 1 ≤ groups.length ∧ groups.length ≤ 2 ∧
      ∀ i (hi : i < groups.val.length), GroupIs (ys i) groups.val[i] (Gs i) ∧ (ys i).rows ≤ total ∧ (ys i).columns ≤ 12)
    (factors : Array e.E 3#usize) {f factor table : ℕ → L} {switched : L} (hf : Pt IsL factors.val 3 f)
    (hfactor : ∀ i, factor i = if i < groups.length then f i else 1)
    (hsw : switched = ∑ i ∈ range groups.length, f (2 * i) * (Gs i).weight (ys i) (o.point (F := c.F)))
    (last : Slice e.E) (hl : Pt IsL last.val (2 ^ o.size (F := c.F)) table) (hs : total ≤ 31 ∧ x.sets.length ≤ 8) :
    opening.Opened.close rn x start groups factors last r0 ⦃ r => match r with
      | .Ok _ => Flat203.Closes (F := c.F) c.g (tape c) o total factor switched table
      | .Err _ => ¬ Flat203.Closes (F := c.F) c.g (tape c) o total factor switched table ⦄ := by
  unfold opening.Opened.close opening.Opened.close_loop
  have hlen := h.sets.length_eq
  have h8 : x.sets.val.length ≤ 8 := hs.2
  have h2 : groups.val.length ≤ 2 := hg.2.1
  step as ⟨count, hc⟩
  have ec : count.val = (o.sets (F := c.F)).length + groups.length := by rw [← hlen]; scalar_tac
  refine WP.spec_bind (push_pt0 JobIs (jobOf c o ys Gs f factor) _ count rfl _ rfl ?_ ?_) fun jobs hj => ?_
  · intro i it it' v hi e hv
    simp only [opening.Opened.close_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (job_spec h hst hg.2 hf hfactor i (by scalar_tac)) fun z hz => ?_
    step as ⟨w, hw⟩
    exact ⟨z, w, rfl, hw, hz⟩
  · intro it it' v e
    simp only [opening.Opened.close_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  have opens : (∀ i < count.val, (jobOf c o ys Gs f factor i).1) ↔ ∀ a ∈ o.sets (F := c.F), a.Opens (F := c.F) c.g (tape c) := by
    refine ⟨fun k a ha => ?_, fun k i _ => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      simpa [jobOf, hi] using k i (by omega)
    · unfold jobOf
      dsimp only
      split
      exacts [k _ (List.getElem_mem _), trivial]
  have total' : ∑ i ∈ range count.val, (jobOf c o ys Gs f factor i).2 = ∑ i ∈ range (o.sets (F := c.F)).length, factor i *
      ((o.sets (F := c.F)).map (·.weight (F := c.F) (o.point (F := c.F)))).getD i 0 + switched := by
    rw [ec, sum_range_add, hsw]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [jobOf, mem_range.1 hi]
    · exact sum_congr rfl fun i _ => by simp [jobOf]
  have f0 : factor 0 = toL factors.val[0]! := by rw [hfactor, if_pos (show 0 < groups.length from hg.1)]; exact (hf.2 0 (by norm_num)).symm
  rw [if_pos (by have := hj.1; scalar_tac)]
  step with all_open_spec _ hj.deref as ⟨b, hb⟩
  rw [opens] at hb
  unfold Flat203.Closes
  cases b
  · simp only [need_eq, bind_tc_ok, Bool.false_eq_true, if_false, branch_err, residual_err, WP.spec_ok]
    exact fun k => by simpa using hb.2 k.1
  simp only [need_eq, bind_tc_ok, if_true, branch_ok]
  step with weight_of_spec _ hj.deref as ⟨w1, hw1⟩
  step with outside_weight_spec h as ⟨w2, hw2⟩
  step as ⟨w, hw⟩
  have hp := h.point.1
  have hsz := h.size
  have hin := h.within.1
  step as ⟨s1, hs1⟩
  have hpt : Pt IsL s1.val (o.size (F := c.F)) (o.point (F := c.F)) := by
    simpa [hs1, List.slice, hsz] using h.point.take hin
  step with mle_spec last s1 hl hpt le_rfl (by omega) as ⟨at', hat⟩
  simp (disch := decide) only [index_eq, bind_tc_ok]
  step with nonzero_spec _ as ⟨b1, hb1⟩
  rw [← f0] at hb1
  cases b1
  · simp only [Bool.false_eq_true, if_false, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact fun k => by simpa using hb1.2 k.2.1
  simp only [if_true, branch_ok, bind_tc_ok]
  step with none_zero_spec _ h.point.deref as ⟨b2, hb2⟩
  have key : (if b2 = true then do
      let b4 ← core.cmp.PartialEq.ne.trait_default e.E.Insts.CoreCmpPartialEqE at' e.E.ZERO
      if b4 = true then do
        let e4 ← e.E.Insts.CoreOpsArithMulEE.mul w at'
        e.E.Insts.CoreCmpPartialEqE.eq e4 x.claim
      else ok false
    else ok false) ⦃ b3 => b3 = true ↔ b2 = true ∧ toL at' ≠ 0 ∧ toL w * toL at' = toL x.claim ⦄ := by
    split
    · step with nonzero_spec at' as ⟨b4, hb4⟩
      split
      · step as ⟨e4, he4⟩
        step as ⟨b5, hb5⟩
        rw [hb5, he4, ← hb4]; simp [*]
      · rw [← hb4]; simp [*]
    · simp [*]
  step with key as ⟨b3, hb3⟩
  rw [hb2, hat, hw, hw1, hw2, total', h.claim] at hb3
  have e := (and_iff_right (hb1.1 rfl)).trans hb3.symm
  have e' := (and_iff_right (hb.1 rfl)).trans e
  cases b3
  · exact fun k => by simpa using e'.1 k
  · exact e'.2 rfl

end Refine.FlatRegistered.Code
