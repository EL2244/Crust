import Refine.SeedEngineFirm.Proof.Mirror.Form
/-! # Runs of lanes of drawn wires -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {M : Mirror} {g : Glass}

theorem low_bits_spec (W : Words64) {d h : ℕ} (hd : Degree d) (h1 : 1 ≤ h) (x : Slice U64) (m count : Usize) (hm : m.val ≤ 8) (hc : count.val < cap)
    (hx : x.val.length = m.val * count.val) : firm.mirror.low_bits x m count ⦃ r =>
      Planes d m.val count.val r.val ((pointsZ d h m.val count.val x.val).map (readAt gen)) ⦄ := by
  have := umax W
  rw [cap_eq] at hc
  unfold firm.mirror.low_bits firm.mirror.low_bits_loop
  step as ⟨w, hw⟩
  have hw : w.val = (count.val + 63) / 64 := hw
  have := Nat.mul_le_mul hm (show w.val ≤ 2 ^ 32 by omega)
  have := Nat.mul_le_mul hm hc.le
  step as ⟨n, hn⟩
  refine spec_bind (fromElem_spec _ _ rfl _) fun z hz => ?_
  step as ⟨t, ht⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = m.val * w.val ∧ ∀ e < m.val, ∀ i < 64 * w.val,
    bit r.val (64 * (e * w.val) + i) = (decide (i < count.val ∧ e * count.val + i < k) && (nats x.val)[e * count.val + i]!.testBit 0))
    _ _ _ _ (by simp) ⟨by simp [hz, hn], fun e _ i _ => by rw [hz, bit_zeros]; simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨l, p⟩
    have c0 : 0 < count.val := Nat.pos_of_ne_zero fun c => by simp [c] at ht; omega
    have dm := Nat.div_add_mod' k.val count.val
    have ml := Nat.mod_lt k.val c0
    have el : k.val / count.val < m.val := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have := Terms.plane_le (w := w.val) el
    simp only [firm.mirror.low_bits_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have lt : i3.val < 64 := by omega
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [← e5] at dm el this
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨o, back, eo, eb⟩
    step as ⟨y, ey⟩
    have odd : a1.val = ((nats x.val)[k.val]!.testBit 0).toNat := by
      rw [e1, UScalar.val_and, Residue.nats_get, getElem!_pos x.val _ (by omega), ← ha, Nat.toNat_testBit]; simp [Nat.and_one_is_mod]
    have e4 : ∀ j, i4.val.testBit j = (decide (j = i3.val) && (nats x.val)[k.val]!.testBit 0) := fun j => by
      have : 2 ^ i3.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [e4, odd, Nat.shiftLeft_eq, U64.size_eq]
      cases (nats x.val)[k.val]!.testBit 0
      · simp
      · rw [Bool.toNat_true, one_mul, Nat.mod_eq_of_lt (by omega), Nat.testBit_two_pow]; simp [eq_comm]
    refine ⟨_, rfl, by simp [eb, l], fun c hc i hi => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    rw [Terms.bit_set (by omega)]
    have same : c * count.val + i = k.val → i < count.val → c = i5.val ∧ i = i2.val := fun q s => by
      have : c = i5.val := by rw [e5, ← q, mul_comm, Nat.mul_add_div c0, Nat.div_eq_of_lt s, add_zero]
      subst this; omega
    have old := p c hc i hi
    by_cases q : (64 * (c * w.val) + i) / 64 = i9.val
    · have : c = i5.val := by
        rcases lt_trichotomy c i5.val with u | u | u
        · have := Terms.plane_le (w := w.val) u; omega
        · exact u
        · have := Terms.plane_le (w := w.val) u; omega
      subst this
      rw [bit_eq, q, getElem!_pos r.val _ (by omega), ← eo] at old
      rw [if_pos q, ey, UScalar.val_or, Nat.testBit_or, old, e4]
      by_cases s : i = i2.val
      · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega), show i5.val * count.val + i = k.val by omega]; simp
      · rw [decide_eq_false (p := _ = _) (by omega), Bool.false_and, Bool.or_false]
        exact congrArg (· && _) (decide_eq_decide.2 (by omega))
    · rw [if_neg q, old]
      refine congrArg (· && _) (decide_eq_decide.2 (and_congr_right fun s => ⟨by omega, fun u => ?_⟩))
      by_contra v
      obtain ⟨rfl, rfl⟩ := same (by omega) s
      omega
  · rintro it it' r e ⟨l, p⟩
    simp only [firm.mirror.low_bits_loop.body, e, bind_tc_ok]
    rw [hw] at l p
    refine (spec_ok _).2 ⟨_, rfl, l, fun c hc i a b => by rw [p c hc i b, decide_eq_false (by omega), Bool.false_and], ?_⟩
    rw [pointsZ, List.map_map]
    refine List.map_congr_left fun i hi => (readAt_low hd h1 _ _).trans (Finset.sum_congr rfl fun c hc => ?_)
    have := List.mem_range.1 hi
    have := Terms.plane_le (w := count.val) (Finset.mem_range.1 hc)
    rw [p c (Finset.mem_range.1 hc) i (by omega), decide_eq_true (by omega), Bool.true_and, Terms.cast_bit]
theorem all_lowered_spec (drawn : Slice (store.Data × store.Data)) (low : Slice Bool) (m : Usize) (wanted : Slice (Wire × Usize × Usize))
    (Q : ℕ → store.Data → Prop) (h1 : low.val.length = drawn.val.length) (h2 : wanted.val.length = drawn.val.length)
    (h : ∀ i (_ : i < drawn.val.length), firm.mirror.lowered drawn.val[i].1 low.val[i] m wanted.val[i].2.2 ⦃ Q i ⦄) :
    firm.mirror.all_lowered drawn low m wanted ⦃ r _ => r.val.length = drawn.val.length ∧ ∀ i (h : i < r.val.length), Q i r.val[i] ⦄ := by
  unfold firm.mirror.all_lowered firm.mirror.all_lowered_loop
  refine index_loop _ (fun k (s : Slice (store.Data × store.Data) × alloc.vec.Vec store.Data) => s.1.val.length = drawn.val.length ∧
    (∀ j, k ≤ j → s.1.val[j]? = drawn.val[j]?) ∧ s.2.val.length = k ∧ ∀ i (h : i < s.2.val.length), Q i s.2.val[i]) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨s, o⟩ hi e ⟨k1, k2, k3, k4⟩
    have hi : i.val < drawn.val.length := by simpa using hi
    dsimp only at k1 k2 k3 k4
    simp only [firm.mirror.all_lowered_loop.body, e, bind_tc_ok, core.mem.replace]
    step as ⟨d, d1, back, hd, hb⟩
    step as ⟨b, eb⟩
    step as ⟨w, a, c, ec⟩
    have : d = drawn.val[i.val].1 := by
      have := k2 i.val le_rfl
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi, Option.some.injEq, ← hd] at this
      rw [← this]
    have hq := h i.val hi
    rw [← this, ← eb, ← ec] at hq
    step with hq as ⟨d3, q⟩
    step as ⟨o1, ho⟩
    refine ⟨_, rfl, by simp [hb, k1], fun j hj => by simp [hb, show i.val ≠ j by omega, k2 j (by omega)], by simp [ho, k3], fun j hj => ?_⟩
    simp only [ho, List.getElem_append]
    split
    · exact k4 ..
    · have : j = i.val := by simp [ho] at hj; omega
      simpa [this] using q
  · rintro it it' ⟨s, o⟩ e ⟨-, -, k3, k4⟩
    simp only [firm.mirror.all_lowered_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k3, k4⟩

theorem mask_spec (h : IsMirror M g) (w : Usize) (hw : w.val < g.plan.nodes.val.length) :
    firm.mirror.Mirror.mask M w ⦃ r => r.val = maskOr g.plan w.val ⦄ := by
  obtain ⟨o, eo, ho⟩ := shown_read h hw
  simp only [firm.mirror.Mirror.mask, eo, bind_tc_ok, maskOr, ← ho]
  rcases o with _ | ⟨p, a⟩ <;> simp
theorem mask_wire {P w} (h : Framed P) (hw : w < P.nodes.val.length) : IsWire P (maskOr P w) (node P w).ring (node P w).count.val := by
  unfold maskOr
  rcases e : keptAs P w with _ | ⟨p, a⟩
  · exact ⟨hw, rfl, rfl⟩
  · exact (kept_place h e).2.2.1
theorem under_spec (h : IsMirror M g) (w : Usize) (hw : w.val < g.plan.nodes.val.length) :
    firm.mirror.Mirror.under M w ⦃ r => r.val = lowOf g.plan w.val ⦄ := by
  simp only [firm.mirror.Mirror.under, node_read h hw, bind_tc_ok, lowOf]
  split
  case h_3 e => simp [(bent_low ..).1 e]
  all_goals
    rename_i e
    split
    · rw [(bent_low ..).2 ‹_›] at e; cases e
    · simp
theorem low_wire {P w} (h : Framed P) (hw : w < P.nodes.val.length) : lowOf P w = w ∨ lowOf P w < w ∧ (node P w).ring = .Bit ∧
    (∃ k, (node P (lowOf P w)).ring = .Z k) ∧ (node P (lowOf P w)).count = (node P w).count := by
  have ok := (h.nodes w hw).2.2.2.2
  unfold lowOf
  split
  · rename_i e; rw [e] at ok; exact .inr ⟨ok.2.1, ok.1, ok.2.2.1, ok.2.2.2.1⟩
  · exact .inl rfl
/-- The drawn wire under a run, and whether it serves the run. -/
def under (P : Plan) (t : Wire × Usize × Usize) : ℕ := lowOf P (maskOr P t.1.val)
def Serving (g : Glass) (names : ℕ) (t : Wire × Usize × Usize) : Prop := g.shadow = false ∧
  IsDrawn g.plan (under g.plan t) ∧ HasName g.plan names (under g.plan t) ∧ t.2.1.val + t.2.2.val ≤ (node g.plan t.1.val).count.val
def IsSource (P : Plan) (f : (Wire × Usize × Usize) × Bool) (t : Wire × Usize × Usize) : Prop :=
  f.1.1.val = under P t ∧ f.1.2 = t.2 ∧ (f.2 = true ↔ under P t ≠ maskOr P t.1.val)
theorem under_lt {P t} (h : Framed P) (hw : t.1.val < P.nodes.val.length) :
    under P t < P.nodes.val.length ∧ (node P (under P t)).count.val = (node P t.1.val).count.val := by
  have m := mask_wire h hw
  rcases low_wire h m.1 with e | e
  · rw [under, e]; exact ⟨m.1, m.2.2⟩
  · exact ⟨e.1.trans m.1, by rw [under, e.2.2.2, m.2.2]⟩
theorem source_spec (hP : Mirrored g.plan) (h : IsMirror M g) (names : Usize) (t : Wire × Usize × Usize) (hw : t.1.val < g.plan.nodes.val.length)
    (ht : t.2.1.val + t.2.2.val ≤ Usize.max) : firm.mirror.Mirror.source M names t ⦃ o =>
      if Serving g names.val t then ∃ f, o = some f ∧ IsSource g.plan f t else o = none ⦄ := by
  obtain ⟨w, a, c⟩ := t
  unfold firm.mirror.Mirror.source
  dsimp only at hw ht ⊢
  step with mask_spec h w hw as ⟨k, hk⟩
  step with under_spec h k (hk ▸ (mask_wire hP.framed hw).1) as ⟨u, hu⟩
  have eu : under g.plan (w, a, c) = u.val := by rw [hu, hk]; rfl
  have lt := eu ▸ (under_lt (t := (w, a, c)) hP.framed hw).1
  simp only [Serving, IsSource, eu, count_read h hw, h.plan.2, ← hk]
  obtain ⟨r, i, e1, e2⟩ | ⟨e1, e2⟩ := drawn_at_eq h lt <;> simp only [e2, bind_tc_ok, branch_some, branch_none, from_residual_eq]
  · cases g.shadow
    · have reg := region_read hP h lt e1
      rw [alloc.vec.Vec.index_slice_index] at reg
      simp only [Bool.false_eq_true, if_false]
      step as ⟨z, hz⟩
      simp only [reg, bind_tc_ok, ne_of_eq Wire.Insts.CoreCmpPartialEqWire (wireEq_eq u k)]
      generalize en : (region g.plan r.val).«name» = nm
      obtain ⟨nm, _⟩ := nm
      have : HasName g.plan names.val u.val ↔ nm.val < names.val := by simp [HasName, e1, en]
      simp only [uncurry_apply_pair]
      split
      · rw [spec_ok, if_neg fun c => by scalar_tac]
      · split
        · rw [spec_ok, if_neg fun c => by have := this.1 c.2.1; scalar_tac]
        · rw [spec_ok, if_pos ⟨⟨r, i, e1⟩, this.2 (by scalar_tac), by scalar_tac⟩]
          exact ⟨_, rfl, rfl, rfl, by simp [UScalar.eq_equiv]⟩
    · simp
  · simp [e1]
theorem sources_spec (hP : Mirrored g.plan) (h : IsMirror M g) (names : Usize) (wanted : Slice (Wire × Usize × Usize))
    (hw : ∀ t ∈ wanted.val, t.1.val < g.plan.nodes.val.length ∧ t.2.1.val + t.2.2.val ≤ Usize.max) :
    firm.mirror.Mirror.sources M names wanted ⦃ o => if ∀ t ∈ wanted.val, Serving g names.val t then ∃ a b, o = some (a, b) ∧
      a.val.length = b.val.length ∧ List.Forall₂ (IsSource g.plan) (a.val.zip b.val) wanted.val else o = none ⦄ := by
  unfold firm.mirror.Mirror.sources firm.mirror.Mirror.sources_loop
  refine span_loop stepsSize _ (fun k (s : alloc.vec.Vec _ × alloc.vec.Vec Bool) => (∀ t ∈ wanted.val.take k, Serving g names.val t) ∧
    s.1.val.length = k ∧ s.2.val.length = k ∧ List.Forall₂ (IsSource g.plan) (s.1.val.zip s.2.val) (wanted.val.take k)) _ _ _ _ (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ _ hi e ⟨k1, k2, k3, k4⟩
    have hi : i.val < wanted.val.length := by simpa using hi
    dsimp only at k2 k3 k4
    simp only [firm.mirror.Mirror.sources_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec wanted i hi) fun t ht => ?_
    have m : t ∈ wanted.val := ht ▸ List.getElem_mem hi
    refine spec_bind (source_spec hP h names t (hw t m).1 (hw t m).2) fun o ho => ?_
    split at ho
    · obtain ⟨⟨f, c⟩, rfl, hf⟩ := ho
      simp only [branch_some, bind_tc_ok]
      step as ⟨a', ha⟩
      step as ⟨b', hb⟩
      refine .inl ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hi, ← ht, List.forall_mem_append]
      exact ⟨⟨k1, by simpa⟩, by simp [ha, k2], by simp [hb, k3], by
        rw [ha, hb, List.zip_append (by omega)]; exact List.rel_append k4 (.cons hf .nil)⟩
    · subst ho
      simp only [branch_none, from_residual_eq, bind_tc_ok]
      exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [if_neg fun c => ‹¬ _› (c t m)]⟩)
  · rintro it it' ⟨a, b⟩ e ⟨k1, k2, k3, k4⟩
    simp only [firm.mirror.Mirror.sources_loop.body, e, bind_tc_ok]
    have : max (0#usize).val wanted.len.val = wanted.val.length := by simp
    rw [this, List.take_length] at k1 k4
    exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos k1]; exact ⟨a, b, rfl, k2.trans k3.symm, k4⟩⟩
theorem lanes_two {P w aes k nm n a c} (h : IsDrawn P w) (e : (node P w).ring = .Z n) : (lanesOf a c ((allDrawn aes P k nm).points w)).There := by
  obtain ⟨r, i, h⟩ := h
  simp only [allDrawn, drawnOn, h, total, e, if_true, lanesOf]
  simp [Vec.There]
theorem mapM_some {α β : Type} {f : α → Option β} {u : α → β} {l : List α} (h : ∀ a ∈ l, f a = some (u a)) : l.mapM f = some (l.map u) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih fun b hb => h b (by simp [hb])]
theorem mapM_none {α β : Type} {f : α → Option β} {l : List α} {a} (m : a ∈ l) (h : f a = none) : l.mapM f = none := by
  induction m with
  | head => simp [h]
  | tail b _ ih => simp [ih]
theorem runs_spec (W : Words64) [X : Ext] {aes} (hA : Aes X aes) (hX : Aligns X) (hP : Mirrored g.plan) (h : IsMirror M g) (k names)
    (hk : Serves g.plan (some k)) (wanted : Slice (Wire × Usize × Usize)) (hl : wanted.val.length < cap)
    (hw : ∀ r ∈ wanted.val, r.1.val < g.plan.nodes.val.length ∧ 0 < r.2.2.val ∧ r.2.1.val + r.2.2.val < cap) :
    firm.mirror.Mirror.runs M k names wanted ⦃ r => Option.Rel
      (fun d v => List.Forall₂ (fun a x => IsVec (deg g.plan) (deg g.plan) (node g.plan x.1.1.val).ring x.1.2.2.val a x.2) d.val (wanted.val.zip v)) r
      (if g.shadow ∧ wanted.val ≠ [] then none else wanted.val.mapM fun a =>
        runOf g.plan (allDrawn aes g.plan k (names.val.map (bytes ·.val))) names.val.length a.1.val a.2.1.val a.2.2.val) ⦄ := by
  have := umax W
  obtain ⟨k1, k2⟩ := hk k rfl
  obtain ⟨e, he, small⟩ := small_read hP h
  unfold firm.mirror.Mirror.runs
  refine spec_bind (sources_spec hP h names.len wanted fun t m => ⟨(hw t m).1, by have := (hw t m).2.2; rw [cap_eq] at this; omega⟩) fun o ho => ?_
  rw [Slice.len_val, Slice.length] at ho
  split at ho
  swap
  · subst ho
    obtain ⟨t, m, c⟩ : ∃ t ∈ wanted.val, ¬ Serving g names.val.length t := by
      simpa only [not_forall, exists_prop] using ‹¬ ∀ t ∈ wanted.val, _›
    simp only [branch_none, from_residual_eq, bind_tc_ok, spec_ok]
    split
    · exact .none
    · rw [mapM_none m (if_neg fun d => c ⟨by cases s : g.shadow <;> simp_all, d⟩)]; exact .none
  rename_i all
  obtain ⟨a, b, rfl, l, hf⟩ := ho
  have lz := hf.length_eq
  rw [List.length_zip, ← l, min_self] at lz
  have at' := fun i (hi : i < wanted.val.length) => (List.forall₂_iff_get.1 hf).2 i (by simp; omega) hi
  simp only [List.get_eq_getElem, List.getElem_zip] at at'
  rw [if_neg fun c => by obtain ⟨t, m⟩ := List.exists_mem_of_ne_nil _ c.2; simp [(all t m).1] at c,
    mapM_some (f := fun a : Wire × Usize × Usize => runOf _ _ _ a.1.val a.2.1.val a.2.2.val) fun t m => if_pos (all t m).2]
  simp only [branch_some, bind_tc_ok, he, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  rw [plan_eq h]
  refine spec_bind ((probes_holds W X aes hA hX _ k names (bent_drawable hP.draws.1) k1 (by simpa using k2)).1 a.deref (by simp; omega)
    fun r m => ?_) fun d hd => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show r ∈ a.val by simpa using m)
    obtain ⟨s1, s2, -⟩ := at' i (by omega)
    have m := List.getElem_mem (show i < wanted.val.length by omega)
    obtain ⟨u1, u2⟩ := under_lt hP.framed (hw _ m).1
    rw [s1, s2]
    exact run_ok hP u1 (all _ m).2.2.1 (hw _ m).2.1 (u2 ▸ (all _ m).2.2.2)
  have ld : d.val.length = a.val.length := by simpa using hd.length_eq
  let y := (allDrawn aes g.plan k (names.val.map (bytes ·.val))).points
  refine spec_bind (all_lowered_spec d.slice b.deref e.m wanted (fun i a =>
    let t := wanted.val[i]!; let v := lanesOf t.2.1.val t.2.2.val (y (under g.plan t))
    IsVec (deg g.plan) (deg g.plan) (node g.plan t.1.val).ring t.2.2.val a (if under g.plan t = maskOr g.plan t.1.val then v else .k v.lows))
    (by simp [← l]; exact ld.symm) (by rw [← lz]; exact ld.symm) fun i hi => ?_) ?_
  rotate_left
  · rintro ⟨r, _⟩ ⟨r1, r2⟩
    refine (spec_ok _).2 (.some (List.forall₂_iff_get.2 ⟨by simp; exact r1.trans (ld.trans lz), fun i h1 h2 => ?_⟩))
    simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_map]
    rw [← getElem!_pos wanted.val]
    exact r2 i h1
  · have hi' : i < wanted.val.length := lz ▸ ld ▸ hi
    obtain ⟨s1, s2, s3⟩ := at' i hi'
    have m := List.getElem_mem hi'
    have run := ((List.forall₂_iff_get.1 hd).2 i hi (by simp; omega)).1
    simp only [List.get_eq_getElem, deref_val, bent_allDrawn, bent_deg, bent_ring, s1, show a.val[i].2 = _ from s2] at run
    have mk := mask_wire hP.framed (hw _ m).1
    simp only [getElem!_pos wanted.val i hi', firm.mirror.lowered, deref_val, y]
    split
    · have ne := s3.1 ‹_›
      obtain ⟨-, q1, ⟨n, q2⟩, -⟩ := (low_wire hP.framed mk.1).resolve_left ne
      rw [under, q2, ← under] at run
      obtain ⟨z, w, z1, z2, ⟨z3, z4, -⟩, z5, -⟩ := run.z (lanes_two (all _ m).2.1 q2)
      rw [if_neg ne, z2, ← mk.2.1, q1, show d.slice.val[i].1 = .Wide z from z1]
      simp only [store.Data.wide, bind_tc_ok]
      step with low_bits_spec W hP.framed.degree (z3.trans z4) z.deref e.m wanted.val[i].2.2
        (by have := hP.framed.deg_bounds; have := small.2.1; omega)
        (by have := (hw _ m).2.2; omega) (by rw [small.2.1]; simpa using z5) as ⟨r, hr⟩
      exact ⟨rfl, by simpa [small.2.1, Vec.lows] using hr⟩
    · have eq : under g.plan wanted.val[i] = maskOr g.plan wanted.val[i].1.val := by simpa using mt s3.2 ‹_›
      rw [if_pos eq, spec_ok, ← mk.2.1, ← eq]
      exact run

end Mirror

end Refine.SeedEngineFirm.Proof
