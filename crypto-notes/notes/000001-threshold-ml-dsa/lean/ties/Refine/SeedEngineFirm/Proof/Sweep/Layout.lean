import Refine.SeedEngineFirm.Proof.Sweep.Rows
import Refine.SeedEngineFirm.Proof.Sweep.Keys
/-! # The ranges of blocks that the jobs read -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Range Layout)
open Common (Bytes)

instance : Inhabited Job := ⟨⟨default, .All, default, default, default, Units.ONE, false⟩⟩
instance : Inhabited Range := ⟨⟨default, default, default, default⟩⟩
/-- The first block that a job reads, and the block after its last. -/
def firstBlock (J : Job) : ℕ := J.«at».val / perBlock J.«class».val
def endBlock (J : Job) (t : ℕ) : ℕ := (J.«at».val + units J t + perBlock J.«class».val - 1) / perBlock J.«class».val
theorem perBlock_bounds {c : ℕ} (h : c < 5) : 2 ≤ perBlock c ∧ perBlock c ≤ 12 := by interval_cases c <;> decide
theorem each_at (c : Usize) (h : c.val < 5) : Array.index_usize firm.sweep.EACH c ⦃ r => r.val = perBlock c.val ⦄ :=
  spec_mono (Residue.at_spec _ c h) fun r hr => by rw [hr, ← Gr.nats_at, each_val, perBlock]
theorem Sized.blocks {J : Job} (h : Sized J) (t : ℕ) : firstBlock J ≤ endBlock J t ∧ endBlock J t < 2 ^ 55 := by
  have := perBlock_bounds h.kind
  have := h.place
  have := h.units_lt t
  exact ⟨Nat.div_le_div_right (by omega), Nat.div_lt_of_lt_mul (by have := Nat.mul_le_mul_right (2 ^ 55) ‹_ ∧ _ ≤ 12›.1; omega)⟩

theorem max_val (a b : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = max a.val b.val ⦄ := by
  step as ⟨n, en⟩
  rw [en]; simp [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac
abbrev Triple := Usize × Usize × Usize
abbrev ord3 := TupleVUT.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize core.cmp.OrdUsize
theorem cmp3 (x y : Triple) : ∃ o, ord3.cmp x y = ok o ∧ (o = .lt → x.1.val ≤ y.1.val) ∧ (o ≠ .lt → y.1.val ≤ x.1.val) := by
  have e (a b : Usize) : core.cmp.OrdUsize.cmp a b = ok (compare a.val b.val) := rfl
  simp only [ord3, TupleVUT.Insts.CoreCmpOrd, TupleVUT.Insts.CoreCmpOrd.cmp, Pair.Insts.CoreCmpOrd.cmp, e, bind_tc_ok]
  split <;> rename_i c
  · have := Nat.compare_eq_eq.1 c
    split <;> exact ⟨_, rfl, fun _ => by omega, fun _ => by omega⟩
  · exact ⟨_, rfl, fun h => (Nat.compare_eq_lt.1 h).le, fun h => not_lt.1 (mt Nat.compare_eq_lt.2 h)⟩
theorem put3 (x : Triple) (l : List Triple) (h : l.Pairwise (·.1.val ≤ ·.1.val)) :
    core.slice.putSorted ord3 x l ⦃ m => m.val.Pairwise (·.1.val ≤ ·.1.val) ∧ m.val.Perm (x :: l) ⦄ := by
  induction l with
  | nil => simp [core.slice.putSorted]
  | cons y l ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨o, e, h1, h2⟩ := cmp3 y x
    rw [core.slice.putSorted, e, bind_tc_ok]
    split
    · refine spec_bind (ih h.2) fun m hm => (spec_ok _).2 ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, hm.1⟩, (hm.2.cons y).trans (List.Perm.swap ..)⟩
      rcases List.mem_cons.1 (hm.2.subset hz) with rfl | hz
      exacts [h1 ‹_›, h.1 z hz]
    · refine (spec_ok _).2 ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩, .refl _⟩
      rcases List.mem_cons.1 hz with rfl | hz
      exacts [h2 ‹_›, (h2 ‹_›).trans (h.1 z hz)]
theorem sorted3 (l : List Triple) : core.slice.sorted ord3 l ⦃ m => m.val.Pairwise (·.1.val ≤ ·.1.val) ∧ m.val.Perm l ⦄ := by
  induction l with
  | nil => simp [core.slice.sorted]
  | cons x l ih =>
    rw [core.slice.sorted]
    exact spec_bind ih fun m hm => spec_bind (put3 x m.val hm.1) fun r hr => (spec_ok _).2 ⟨hr.1, hr.2.trans (hm.2.cons x)⟩

variable {jobs : Slice Job}
/-- The numbers of the jobs that have units from row t on. -/
def busy (jobs : List Job) (t : ℕ) : List ℕ := (List.range jobs.length).filter fun i => 0 < units jobs[i]! t
theorem ordered_spec (W : Words64) (h : ∀ J ∈ jobs.val, Sized J) (t : Usize) : firm.sweep.ordered jobs t ⦃ r => r.val.Pairwise (·.1.val ≤ ·.1.val) ∧
    (r.val.map (·.2.2.val)).Perm (busy jobs.val t.val) ∧
    ∀ p ∈ r.val, p.2.2.val < jobs.val.length ∧ p.1.val = firstBlock jobs.val[p.2.2.val]! ∧ p.2.1.val = endBlock jobs.val[p.2.2.val]! t.val ⦄ := by
  have := umax W
  have := jobs.property
  unfold firm.sweep.ordered
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Triple => r.val.map (·.2.2.val) = busy jobs.val t.val ∧ ∀ p ∈ r.val, p.2.2.val < jobs.val.length ∧
    p.1.val = firstBlock jobs.val[p.2.2.val]! ∧ p.2.1.val = endBlock jobs.val[p.2.2.val]! t.val) ?_ fun r ⟨h1, h2⟩ =>
    spec_bind (Polys.lend_vec r) fun ⟨s, back⟩ ⟨gs, gb⟩ => spec_bind (Pₘ := fun u : Slice Triple => u.val.Pairwise (·.1.val ≤ ·.1.val) ∧ u.val.Perm s.val)
      (spec_bind (sorted3 s.val) fun _ hm => (spec_ok _).2 (by rw [Slice.from_val]; exact hm)) fun u ⟨u1, u2⟩ => (spec_ok _).2 ?_
  · unfold firm.sweep.ordered_loop
    refine index_loop _ (fun i (r : alloc.vec.Vec Triple) => r.val.map (·.2.2.val) = (List.range i).filter (fun i => 0 < units jobs.val[i]! t.val) ∧
      ∀ p ∈ r.val, p.2.2.val < jobs.val.length ∧ p.1.val = firstBlock jobs.val[p.2.2.val]! ∧ p.2.1.val = endBlock jobs.val[p.2.2.val]! t.val)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' r hi nx ⟨g1, g2⟩
      have hi : i.val < jobs.val.length := hi
      have hJ := get_of_all h hi
      have := perBlock_bounds hJ.kind
      have := hJ.place
      have := hJ.units_lt t.val
      have : r.val.length ≤ i.val := by simpa using (congrArg List.length g1).trans_le (List.length_filter_le ..)
      simp only [firm.sweep.ordered_loop.body, nx, bind_tc_ok]
      refine spec_bind (at_slice jobs i hi) fun j e => spec_bind (at_slice jobs i hi) fun j1 e1 => spec_bind (each_at _ (e1 ▸ hJ.kind)) fun n en =>
        spec_bind (at_slice jobs i hi) fun j2 e2 => spec_bind (units_spec W (e2 ▸ hJ) t) fun len el => ?_
      subst e e1 e2
      split <;> rename_i c
      · step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step as ⟨r', hr⟩
        refine ⟨_, rfl, by rw [hr, List.map_append, g1, List.range_succ, List.filter_append, List.filter_cons_of_pos (by rw [← el]; scalar_tac)]; rfl, fun p hp => ?_⟩
        rcases List.mem_append.1 (hr ▸ hp) with hp | hp
        · exact g2 p hp
        · obtain rfl := List.mem_singleton.1 hp
          exact ⟨hi, by rw [e1, en, firstBlock], by rw [e3, e2, en, el, endBlock]⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [g1, List.range_succ, List.filter_append, List.filter_cons_of_neg (by rw [← el]; scalar_tac)]; simp, g2⟩
    · rintro it it' r nx g
      simp only [firm.sweep.ordered_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  · rw [gb, ← h1, ← gs]
    exact ⟨u1, u2.map _, fun p hp => h2 p (gs ▸ u2.subset hp)⟩

/-- The range holds the blocks of its jobs. -/
def Holds (jobs : List Job) (t : ℕ) (R : Range) : Prop := R.first.val + R.count.val < 2 ^ 55 ∧
  ∀ i ∈ nats R.jobs.val, i < jobs.length ∧ R.first.val ≤ firstBlock jobs[i]! ∧ endBlock jobs[i]! t ≤ R.first.val + R.count.val
/-- The jobs of the ranges, one after the other. -/
def jobsOf (l : List Range) : List ℕ := l.flatMap fun R => nats R.jobs.val
theorem joined_spec (W : Words64) (h : ∀ J ∈ jobs.val, Sized J) (t : ℕ) (o : Slice Triple) (h1 : o.val.Pairwise (·.1.val ≤ ·.1.val))
    (h2 : ∀ p ∈ o.val, p.2.2.val < jobs.val.length ∧ p.1.val = firstBlock jobs.val[p.2.2.val]! ∧ p.2.1.val = endBlock jobs.val[p.2.2.val]! t) :
    firm.sweep.joined o ⦃ r => jobsOf r.val = o.val.map (·.2.2.val) ∧ (∀ R ∈ r.val, Holds jobs.val t R ∧ R.before.val = 0) ∧
      r.val.Pairwise fun a b => a.first.val + a.count.val ≤ b.first.val ⦄ := by
  have := umax W
  have := o.property
  unfold firm.sweep.joined firm.sweep.joined_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec Range) => jobsOf r.val = (o.val.take i).map (·.2.2.val) ∧ r.val.length ≤ i ∧
    (∀ R ∈ r.val, (Holds jobs.val t R ∧ R.before.val = 0) ∧ ∀ p ∈ o.val.drop i, R.first.val ≤ p.1.val) ∧
      r.val.Pairwise fun a b => a.first.val + a.count.val ≤ b.first.val) _ _ _ _ (by simp) (by simp [jobsOf]) ?_ ?_
  · rintro i it it' r hi nx ⟨g1, g0, g2, g3⟩
    have hi : i.val < o.val.length := hi
    simp only [firm.sweep.joined_loop.body, nx, bind_tc_ok]
    step as ⟨a, b, j, e⟩
    have mem : (a, b, j) ∈ o.val.drop i.val := by rw [List.drop_eq_getElem_cons hi, ← e]; exact List.mem_cons_self
    obtain ⟨p1, p2, p3⟩ := h2 _ (List.mem_of_mem_drop mem)
    have := (get_of_all h p1).blocks t
    dsimp only at p1 p2 p3 this
    have tk : (o.val.take (i.val + 1)).map (·.2.2.val) = jobsOf r.val ++ [j.val] := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append, g1, ← e]; rfl
    have dr : ∀ p ∈ o.val.drop (i.val + 1), p ∈ o.val.drop i.val ∧ a.val ≤ p.1.val := fun p hp => by
      have := h1.sublist (List.drop_sublist i.val _)
      rw [List.drop_eq_getElem_cons hi, ← e] at this ⊢
      exact ⟨List.mem_cons_of_mem _ hp, (List.pairwise_cons.1 this).1 p hp⟩
    have one : nats (alloc.slice.Slice.into_vec (Array.make 1#usize [j]).to_slice).val = [j.val] := by simp [alloc.slice.Slice.into_vec, nats, Array.make]
    have new (c : Usize) (ec : c.val = b.val - a.val) : Holds jobs.val t ⟨a, c, alloc.slice.Slice.into_vec (Array.make 1#usize [j]).to_slice, 0#usize⟩ :=
      ⟨by dsimp only; omega, fun x hx => by rw [one, List.mem_singleton] at hx; subst hx; dsimp only; omega⟩
    rcases List.eq_nil_or_concat r.val with z | ⟨l, R, z⟩
    · have : firm.sweep.near r.deref a = ok false := by simp [firm.sweep.near, core.slice.Slice.is_empty, z]
      simp only [this, bind_tc_ok, Bool.false_eq_true, if_false, lift]
      step as ⟨c, ec⟩
      step as ⟨r', hr⟩
      refine ⟨_, rfl, ?_⟩
      rw [tk, hr, z]
      exact ⟨by simp [jobsOf, one], by simp, fun T hT => List.mem_singleton.1 hT ▸ ⟨new c ec, rfl, fun p hp => (dr _ hp).2⟩, by simp⟩
    rw [List.concat_eq_append] at z
    obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := g2 R (by simp [z])
    have q4 : R.first.val ≤ a.val := q4 _ mem
    have lr : r.val.length = l.length + 1 := by simp [z]
    have gr : r.val[l.length]! = R := by simp [z]
    have : firm.sweep.near r.deref a ⦃ c => c = decide (a.val ≤ R.first.val + R.count.val + 4) ⦄ := by
      unfold firm.sweep.near
      simp only [core.slice.Slice.is_empty, bind_tc_ok]
      rw [if_neg (by simp [z])]
      step as ⟨i1, e1⟩
      · simp [z]
      refine spec_bind (at_slice _ i1 (by simp at e1 ⊢; omega)) fun S hS => ?_
      rw [deref_val, show i1.val = l.length by simp at e1; omega, gr] at hS
      subst hS
      step*
    refine spec_bind this ?_
    rintro _ rfl
    rw [z, List.pairwise_append] at g3
    split <;> rename_i c
    · step as ⟨last, el⟩
      have el : last.val = l.length := by simp at el; omega
      step as ⟨S, back, hS, hb⟩
      obtain rfl : S = R := by rw [hS, ← gr, getElem!_pos r.val _ (by omega)]; simp [el]
      have : S.jobs.val.length ≤ i.val := by
        have := congrArg List.length g1
        simp [z, jobsOf] at this; omega
      unfold Range.extend
      step as ⟨d, ed⟩
      step with max_val as ⟨n, en⟩
      step as ⟨v, hv⟩
      have e' : (back { S with count := n, jobs := v }).val = l ++ [{ S with count := n, jobs := v }] := by
        rw [hb, alloc.vec.Vec.set_val_eq, z, el, List.set_append_right _ _ le_rfl, Nat.sub_self]; rfl
      refine ⟨_, rfl, by rw [e', tk, z]; simp [jobsOf, hv, nats], by rw [e']; simp; omega, ?_, ?_⟩ <;> rw [e']
      · intro T hT
        rcases List.mem_append.1 hT with hT | hT
        · exact ⟨(g2 T (by simp [z, hT])).1.1, (g2 T (by simp [z, hT])).1.2, fun p hp => (g2 T (by simp [z, hT])).2 p (dr p hp).1⟩
        · obtain rfl := List.mem_singleton.1 hT
          refine ⟨⟨by dsimp only; omega, fun x hx => ?_⟩, q3, fun p hp => q4.trans (dr p hp).2⟩
          dsimp only at hx ⊢
          rw [hv, nats_append] at hx
          rcases List.mem_append.1 hx with hx | hx
          · have := q2 x hx; omega
          · obtain rfl : x = j.val := by simpa [nats] using hx
            omega
      · exact List.pairwise_append.2 ⟨g3.1, by simp, by simpa using g3.2.2⟩
    · simp only [lift, bind_tc_ok]
      step as ⟨d, ed⟩
      step as ⟨r', hr⟩
      refine ⟨_, rfl, by rw [tk, hr]; simp [jobsOf, one], by simp [hr]; omega, ?_, ?_⟩ <;> rw [hr]
      · intro T hT
        rcases List.mem_append.1 hT with hT | hT
        · exact ⟨(g2 T hT).1.1, (g2 T hT).1.2, fun p hp => (g2 T hT).2 p (dr p hp).1⟩
        · obtain rfl := List.mem_singleton.1 hT
          exact ⟨new d ed, rfl, fun p hp => (dr p hp).2⟩
      · refine List.pairwise_append.2 ⟨z ▸ List.pairwise_append.2 g3, by simp, fun T hT U hU => ?_⟩
        obtain rfl := List.mem_singleton.1 hU
        simp at c
        rcases List.mem_append.1 (z ▸ hT) with hT | hT
        · have := g3.2.2 T hT R (by simp); dsimp only; omega
        · obtain rfl := List.mem_singleton.1 hT; dsimp only; omega
  · rintro it it' r nx ⟨g1, _, g2, g3⟩
    simp only [firm.sweep.joined_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g1, fun R hR => (g2 R hR).1, g3⟩

/-- The blocks of the ranges before number r. -/
def blocksBefore (l : List Range) (r : ℕ) : ℕ := pre (l.map (·.count.val)) r
theorem before_succ {l : List Range} {r : ℕ} (h : r < l.length) : blocksBefore l (r + 1) = blocksBefore l r + l[r]!.count.val := by
  rw [blocksBefore, pre_succ, getElem!_pos _ r (by simpa using h), List.getElem_map, getElem!_pos l r h, blocksBefore]
/-- The ranges for the seeds that meet the set of the pass in t members. -/
structure Ranges (jobs : List Job) (t : ℕ) (l : List Range) : Prop where
  all : (jobsOf l).Perm (busy jobs t)
  holds : ∀ R ∈ l, Holds jobs t R
  before : ∀ r < l.length, l[r]!.before.val = blocksBefore l r ∧ blocksBefore l r ≤ l[r]!.first.val
theorem ranges_spec (W : Words64) (h : ∀ J ∈ jobs.val, Sized J) (t : Usize) : firm.sweep.ranges jobs t ⦃ r => Ranges jobs.val t.val r.val ⦄ := by
  have := umax W
  unfold firm.sweep.ranges
  refine spec_bind (ordered_spec W h t) fun o ⟨o1, o2, o3⟩ => spec_bind (joined_spec W h t.val o.deref (by simpa using o1) (by simpa using o3))
    fun l ⟨l1, l2, l3⟩ => ?_
  have le : ∀ r < l.val.length, blocksBefore l.val r ≤ l.val[r]!.first.val := fun r => by
    induction r with
    | zero => exact fun _ => Nat.zero_le _
    | succ r ih =>
      intro hr
      have := List.pairwise_iff_getElem.1 l3 r (r + 1) (by omega) hr (by omega)
      have := ih (by omega)
      rw [getElem!_pos l.val r (by omega)] at this
      rw [before_succ (by omega), getElem!_pos l.val (r + 1) hr, getElem!_pos l.val r (by omega)]
      omega
  unfold firm.sweep.ranges_loop
  refine span_loop stepsSize _ (fun i (v : alloc.vec.Vec Range) => v.val.length = l.val.length ∧ ∀ r < l.val.length,
    (∃ b, v.val[r]! = { l.val[r]! with before := b }) ∧ (r < i → v.val[r]!.before.val = blocksBefore l.val r)) _ _ _ _
    ⟨rfl, fun r hr => ⟨⟨_, rfl⟩, fun c => by rw [(get_of_all l2 hr).2, show r = 0 by simpa using c]; rfl⟩⟩ ?_ ?_
  · rintro i it it' v h1 h2 nx ⟨lv, g⟩
    have h2 : i.val < l.val.length := h2
    have h1 : 1 ≤ i.val := h1
    simp only [firm.sweep.ranges_loop.body, nx, bind_tc_ok]
    step as ⟨a, ea⟩
    refine spec_bind (cell_spec v a (by omega)) fun R eR => ?_
    step as ⟨a', ea'⟩
    refine spec_bind (cell_spec v a' (by omega)) fun R' eR' => ?_
    obtain ⟨⟨b, g1⟩, g2⟩ := g a.val (by omega)
    have := before_succ (l := l.val) (r := a.val) (by omega)
    have := le _ h2
    have := (get_of_all l2 h2).1.1
    have e : R.before.val + R'.count.val = blocksBefore l.val i.val := by
      rw [eR, eR', g2 (by omega), show a'.val = a.val by omega, g1, show i.val = a.val + 1 by omega, before_succ (by omega)]
    step as ⟨c, ec⟩
    step as ⟨S, back, hS, hb⟩
    refine .inl ⟨_, rfl, by simp [hb, lv], fun r hr => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, get_set _ (by omega)]
    split
    · subst r
      obtain ⟨⟨b, g1⟩, -⟩ := g _ hr
      exact ⟨⟨c, by rw [hS, ← getElem!_pos v.val _ (by omega), g1]⟩, fun _ => ec.trans e⟩
    · exact ⟨(g r hr).1, fun _ => (g r hr).2 (by omega)⟩
  · rintro it it' v nx ⟨lv, g⟩
    simp only [firm.sweep.ranges_loop.body, nx, bind_tc_ok]
    have same {α : Type} (f : Range → α) (hf : ∀ R b, f { R with before := b } = f R) : v.val.map f = l.val.map f := by
      refine List.ext_getElem (by simp [lv]) fun r h1 h2 => ?_
      obtain ⟨⟨b, e⟩, -⟩ := g r (by simpa using h2)
      rw [List.getElem_map, List.getElem_map, ← getElem!_pos v.val r (by simpa using h1), e, hf, getElem!_pos l.val r (by simpa using h2)]
    have eb : blocksBefore v.val = blocksBefore l.val := funext fun r => by rw [blocksBefore, same _ fun _ _ => rfl, blocksBefore]
    refine (spec_ok _).2 ⟨_, rfl, by rw [jobsOf, List.flatMap_def, same _ fun _ _ => rfl, ← List.flatMap_def, ← jobsOf, l1]; simpa using o2,
      all_of_get fun r hr => ?_, fun r hr => ?_⟩ <;> obtain ⟨⟨b, e⟩, e'⟩ := g r (lv ▸ hr)
    · rw [e]; exact (get_of_all l2 (lv ▸ hr)).1
    · rw [eb, e' (by simp; omega), e]; exact ⟨rfl, le r (lv ▸ hr)⟩

theorem count_spec (W : Words64) (v : alloc.vec.Vec (Array U8 16#usize)) (first count : Usize) (h : first.val + count.val < 2 ^ 55) (hv : v.val.length < 2 ^ 55) :
    firm.sweep.count_up v first count ⦃ r => r.val.length = v.val.length + count.val ∧ (∀ j < v.val.length, r.val[j]! = v.val[j]!) ∧
      ∀ b < count.val, bytes (r.val[v.val.length + b]!).val = le 16 (first.val + b) ⦄ := by
  have := umax W
  unfold firm.sweep.count_up firm.sweep.count_up_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec (Array U8 16#usize)) => r.val.length = v.val.length + i ∧ (∀ j < v.val.length, r.val[j]! = v.val[j]!) ∧
    ∀ b < i, bytes (r.val[v.val.length + b]!).val = le 16 (first.val + b)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi nx ⟨l, g1, g2⟩
    simp only [firm.sweep.count_up_loop.body, nx, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, l]; omega, fun j hj => by rw [hr, List.getElem!_append_left _ _ _ (by omega), g1 j hj], fun b hb => ?_⟩
    rw [hr]
    by_cases c : b = i.val
    · rw [List.getElem!_append_right _ _ _ (by omega), show v.val.length + b - r.val.length = 0 by omega, c, ← ea]
      show bytes a2.val = _
      rw [e2, toLE_bytes 16 a1.bv, show a1.bv.toNat = a1.val from rfl]; congr 1; scalar_tac
    · rw [List.getElem!_append_left _ _ _ (by omega), g2 b (by omega)]
  · rintro it it' r nx g
    simp only [firm.sweep.count_up_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
/-- The numbers of the blocks of all ranges. -/
def Numbers (l : List Range) (v : List (Array U8 16#usize)) : Prop := v.length = blocksBefore l l.length ∧
  ∀ r < l.length, ∀ b < l[r]!.count.val, bytes (v[blocksBefore l r + b]!).val = le 16 (l[r]!.first.val + b)
theorem Ranges.before_lt {jobs t l} (h : Ranges jobs t l) {r : ℕ} (hr : r ≤ l.length) : blocksBefore l r < 2 ^ 55 := by
  rcases r with _ | r
  · simp [blocksBefore, pre_zero]
  · have := (get_of_all h.holds hr).1
    have := (h.before r hr).2
    rw [before_succ hr]; omega
theorem counted_spec (W : Words64) {jobs t} (l : Slice Range) (h : Ranges jobs t l.val) (room : Usize) (hr : room.val < 2 ^ 55) : firm.sweep.counted l room
    ⦃ v most => Numbers l.val v.val ∧ room.val ≤ most.val ∧ most.val < 2 ^ 55 ∧ ∀ R ∈ l.val, R.count.val ≤ most.val ⦄ := by
  unfold firm.sweep.counted firm.sweep.counted_loop
  refine index_loop _ (fun i (y : Usize × alloc.vec.Vec (Array U8 16#usize)) => y.2.val.length = blocksBefore l.val i ∧ room.val ≤ y.1.val ∧ y.1.val < 2 ^ 55 ∧
    ∀ r < i, l.val[r]!.count.val ≤ y.1.val ∧ ∀ b < l.val[r]!.count.val, bytes (y.2.val[blocksBefore l.val r + b]!).val = le 16 (l.val[r]!.first.val + b))
    _ _ _ _ (by simp) ⟨rfl, le_rfl, hr, by simp⟩ ?_ ?_
  · rintro i it it' ⟨n, v⟩ hi nx ⟨g1, g2, g3, g4⟩
    have hi : i.val < l.val.length := hi
    dsimp only at *
    have := (get_of_all h.holds hi).1
    simp only [firm.sweep.counted_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice l i hi) fun R e => spec_bind (max_val _ _) fun n' en => spec_bind (at_slice l i hi) fun R1 e1 => spec_bind (at_slice l i hi) fun R2 e2 => ?_
    subst e e1 e2
    refine spec_bind (count_spec W v _ _ this (g1 ▸ h.before_lt hi.le)) fun v' ⟨c1, c2, c3⟩ =>
      (spec_ok _).2 ⟨_, rfl, by rw [before_succ hi, c1, g1], by dsimp only; omega, by dsimp only; omega, fun r hr => ?_⟩
    dsimp only
    by_cases c : r = i.val
    · subst c; exact ⟨by omega, g1 ▸ c3⟩
    · refine ⟨by have := (g4 r (by omega)).1; omega, fun b hb => ?_⟩
      have : blocksBefore l.val (r + 1) ≤ blocksBefore l.val i.val := (List.Sublist.sum_le_sum (List.take_sublist_take_left (by omega)) (by simp))
      rw [before_succ (by omega)] at this
      rw [c2 _ (by omega), (g4 r (by omega)).2 b hb]
  · rintro it it' ⟨n, v⟩ nx ⟨g1, g2, g3, g4⟩
    simp only [firm.sweep.counted_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨g1, fun r hr => (g4 r hr).2⟩, g2, g3, all_of_get fun r hr => (g4 r hr).1⟩
/-- The layout for seeds that meet the set of the pass in fewer than n members. -/
structure IsLayout (jobs : List Job) (n : ℕ) (L : Layout) : Prop where
  sizes : L.by_t.val.length = n ∧ L.numbers.val.length = n ∧ L.room.val < 2 ^ 55 ∧ L.all.val < 2 ^ 55
  each : ∀ t < n, Ranges jobs t (L.by_t.val[t]!).val ∧ Numbers (L.by_t.val[t]!).val (L.numbers.val[t]!).val ∧ (L.numbers.val[t]!).val.length ≤ L.all.val ∧
    ∀ R ∈ (L.by_t.val[t]!).val, R.count.val ≤ L.room.val
theorem layout_spec (W : Words64) (h : ∀ J ∈ jobs.val, Sized J) (n : Usize) (hn : n.val ≤ 32) : Layout.new jobs n ⦃ IsLayout jobs.val n.val ⦄ := by
  have := umax W
  unfold Layout.new
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec (alloc.vec.Vec Range) × alloc.vec.Vec (alloc.vec.Vec (Array U8 16#usize)) × Usize × Usize =>
    IsLayout jobs.val n.val ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩) ?_ fun ⟨_, _, _, _⟩ h => (spec_ok _).2 h
  unfold Layout.new_loop
  refine index_loop _ (fun i (y : alloc.vec.Vec (alloc.vec.Vec Range) × alloc.vec.Vec (alloc.vec.Vec (Array U8 16#usize)) × Usize × Usize) =>
    IsLayout jobs.val i ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro t it it' ⟨a, b, room, all⟩ ht nx ⟨⟨g1, g2, g3, g4⟩, g⟩
    dsimp only at *
    simp only [Layout.new_loop.body, nx, bind_tc_ok]
    refine spec_bind (ranges_spec W h t) fun l hl => spec_bind (counted_spec W l.deref (by simpa using hl) room g3) fun ⟨v, most⟩ ⟨c1, c2, c3, c4⟩ =>
      spec_bind (max_val _ _) fun all' ea => ?_
    rw [deref_val] at c1 c4
    have := hl.before_lt le_rfl
    rw [vec_len_val, c1.1] at ea
    step as ⟨a', ha⟩
    step as ⟨b', hb⟩
    refine ⟨_, rfl, ⟨by simp [ha, g1], by simp [hb, g2], c3, by dsimp only; omega⟩, fun s hs => ?_⟩
    dsimp only
    rw [ha, hb]
    by_cases c : s = t.val
    · rw [List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega), g1, g2, c, Nat.sub_self]
      exact ⟨hl, c1, by show v.val.length ≤ _; rw [c1.1]; omega, c4⟩
    · rw [List.getElem!_append_left _ _ _ (by omega), List.getElem!_append_left _ _ _ (by omega)]
      obtain ⟨p1, p2, p3, p4⟩ := g s (by omega)
      exact ⟨p1, p2, by omega, fun R hR => (p4 R hR).trans c2⟩
  · rintro it it' ⟨a, b, room, all⟩ nx g
    simp only [Layout.new_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

end Refine.SeedEngineFirm.Proof.Pass
