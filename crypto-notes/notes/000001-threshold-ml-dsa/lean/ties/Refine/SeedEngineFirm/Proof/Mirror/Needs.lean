import Refine.SeedEngineFirm.Proof.Mirror.Base
/-! # The wires that a mirror has to form -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word vec)
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {M : Mirror} {g : Glass} {wanted : List ℕ}

theorem mark_spec (need : Slice Bool) (wires : Slice Wire) (h : ∀ w ∈ wires.val, w.val < need.val.length) :
    firm.mirror.mark need wires ⦃ r => r.val.length = need.val.length ∧ ∀ w, r.val[w]! = true ↔ need.val[w]! = true ∨ w ∈ nats wires.val ⦄ := by
  unfold firm.mirror.mark firm.mirror.mark_loop
  refine Batch.Proof.list_loop wires.val _ (fun k (r : Slice Bool) => r.val.length = need.val.length ∧
    ∀ w, r.val[w]! = true ↔ need.val[w]! = true ∨ w ∈ nats k) _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩ _
    simp only [firm.mirror.mark_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have := h a (ha ▸ List.getElem_mem hj)
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', h1], fun w => ?_⟩
    rw [nats_append, List.mem_append, ← or_assoc, ← h2, ← ha, hr', Slice.set_val_eq]
    by_cases c : a.val = w
    · subst c; simp [nats, show a.val < r.val.length by omega]
    · simp [nats, List.getElem!_eq_getElem?_getD, c, Ne.symm c]
  · intro it it' r e hr
    simp only [firm.mirror.mark_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem bent_operands {P : Plan} {b w} (hw : w < P.nodes.val.length) : operands (node (bent P b) w).op = operands (node P w).op := by
  rw [bent_node hw]
  cases b
  · simp only [bentNode, bentOp, Bool.false_eq_true, if_false]
    split <;> simp_all [operands, vec_val (l := [(_, 0#usize, (node P w).count)]) (by scalar_tac)]
  · rfl
theorem reads_lt (hP : Mirrored g.plan) {v w} (hv : v < g.plan.nodes.val.length) (h : w ∈ g.reads v) : w < v := by
  unfold Glass.reads at h
  cases e : keptAs g.plan v with
  | none => rw [e, Option.elim_none, Glass.bent, bent_operands hv] at h; exact Terms.before (hP.framed.nodes v hv) w h
  | some a => rw [e, Option.elim_some, List.mem_singleton] at h; exact h ▸ (hP.kept v a e).1
theorem needs_lt (hP : Mirrored g.plan) (hw : ∀ w ∈ wanted, w < g.plan.nodes.val.length) {w} (h : Needs g wanted w) :
    w < g.plan.nodes.val.length := by
  induction h with
  | wanted h _ => exact hw _ h
  | read _ h _ ih => exact (reads_lt hP ih h).trans ih
theorem needs_iff {w} : Needs g wanted w ↔ ¬ (g.mem.points w).There ∧ (w ∈ wanted ∨ ∃ v, Needs g wanted v ∧ w ∈ g.reads v) :=
  ⟨fun h => by cases h with
    | wanted h t => exact ⟨t, .inl h⟩
    | read h r t => exact ⟨t, .inr ⟨_, h, r⟩⟩,
  fun ⟨t, h⟩ => h.elim (.wanted · t) fun ⟨_, h, r⟩ => .read h r t⟩
theorem drawn_at_eq (h : IsMirror M g) {w : Usize} (hw : w.val < g.plan.nodes.val.length) :
    (∃ r a, (node g.plan w.val).op = .Drawn r a ∧ firm.probe.drawn_at M.plan w = ok (some (r, a))) ∨
      ¬ IsDrawn g.plan w.val ∧ firm.probe.drawn_at M.plan w = ok none := by
  simp only [firm.probe.drawn_at, node_read h hw, bind_tc_ok, IsDrawn, ← bent_drawn (P := g.plan) (b := g.shadow)]
  cases (node (bent g.plan g.shadow) w.val).op <;> simp
theorem region_read (hP : Mirrored g.plan) (h : IsMirror M g) {w r a} (hw : w < g.plan.nodes.val.length) (e : (node g.plan w).op = .Drawn r a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Region) M.plan.regions r = ok (region g.plan r.val) := by
  have ok := (hP.framed.nodes w hw).2.2.2.2
  rw [e] at ok
  obtain ⟨u, e', rfl⟩ := spec_imp_exists (region_at r ok.1)
  rw [plan_eq h, bent_regions, alloc.vec.Vec.index_slice_index]; exact e'
theorem reads_spec (hP : Mirrored g.plan) (h : IsMirror M g) (i names : Usize) (N : firm.mirror.Needs) (hi : i.val < g.plan.nodes.val.length)
    (hN : N.need.val.length = g.plan.nodes.val.length) (hd : N.drawn.val.length < Usize.max) :
    firm.mirror.Mirror.reads M i names N ⦃ b N' => N'.need.val.length = g.plan.nodes.val.length ∧
      (∀ w, N'.need.val[w]! = true ↔ N.need.val[w]! = true ∨ w ∈ g.reads i.val) ∧
      N'.drawn.val = N.drawn.val ++ (if IsDrawn g.plan i.val then [i] else []) ∧ (b = true ↔ (g.shadow = false → HasName g.plan names.val i.val)) ⦄ := by
  unfold firm.mirror.Mirror.reads
  obtain ⟨o, eo, ho⟩ := shown_read h hi
  simp only [node_read h hi, eo, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Terms.operands_spec _) fun v hv => ?_
  have lt : ∀ w ∈ operands (node (bent g.plan g.shadow) i.val).op, w < i.val := by
    rw [bent_operands hi]; exact Terms.before (hP.framed.nodes _ hi)
  refine spec_bind (mark_spec N.need.slice v.deref fun w hw => (lt _ (hv ▸ List.mem_map_of_mem (by simpa using hw))).trans (hi.trans_eq hN.symm)) ?_
  rintro s ⟨s1, s2⟩
  rw [deref_val, nats, hv, show N.need.slice.val = N.need.val from rfl] at s2
  refine spec_bind (Pₘ := fun v1 => v1.val.length = g.plan.nodes.val.length ∧ ∀ w, v1.val[w]! = true ↔ N.need.val[w]! = true ∨ w ∈ g.reads i.val) ?_ ?_
  · rcases o with _ | ⟨p, a⟩
    · exact (spec_ok _).2 ⟨s1.trans hN, by rw [Glass.reads, ← ho]; exact s2⟩
    · have k := hP.kept _ _ ho.symm
      have : a.val < s.val.length := by have := k.1; rw [s1]; exact (this.trans hi).trans_eq hN.symm
      refine write_in (⟨s⟩ : alloc.vec.Vec Bool) a this fun back hb => (spec_ok _).2 ⟨by rw [hb]; simpa using s1.trans hN, fun w => ?_⟩
      rw [(bent_shown ..).2 k.2.1] at s2
      rw [hb, Glass.reads, ← ho, vec_mk_val]
      by_cases c : a.val = w
      · subst c; simp [this]
      · simpa [List.getElem!_eq_getElem?_getD, c, Ne.symm c, operands] using s2 w
  rintro v1 ⟨v2, v3⟩
  obtain ⟨r, a, e1, e2⟩ | ⟨e1, e2⟩ := drawn_at_eq h hi <;> simp only [e2, bind_tc_ok]
  · step as ⟨d, hd⟩
    rw [if_pos (c := IsDrawn ..) ⟨r, a, e1⟩, h.plan.2]
    cases g.shadow
    · have := region_read hP h hi e1
      rw [alloc.vec.Vec.index_slice_index] at this
      simp only [Bool.false_eq_true, if_false, this, bind_tc_ok]
      exact (spec_ok _).2 ⟨v2, v3, hd, by simp [HasName, e1]⟩
    · exact (spec_ok _).2 ⟨v2, v3, hd, by simp⟩
  · exact (spec_ok _).2 ⟨v2, v3, by simp [e1], iff_of_true rfl fun _ r a e => (e1 ⟨r, a, e⟩).elim⟩

/-- What the pass has found once the wires from c on are done. -/
structure Found (g : Glass) (wanted : List ℕ) (c : ℕ) (N : firm.mirror.Needs) : Prop where
  len : N.need.val.length = g.plan.nodes.val.length
  high : ∀ w, c ≤ w → (N.need.val[w]! = true ↔ Needs g wanted w)
  low : ∀ w < c, N.need.val[w]! = true ↔ w ∈ wanted ∨ ∃ v, c ≤ v ∧ Needs g wanted v ∧ w ∈ g.reads v
  drawn : N.drawn.val.length + c ≤ g.plan.nodes.val.length ∧ ∀ w, w ∈ nats N.drawn.val ↔ c ≤ w ∧ Needs g wanted w ∧ IsDrawn g.plan w
theorem need_spec (hP : Mirrored g.plan) (h : IsMirror M g) (hw : ∀ w ∈ wanted, w < g.plan.nodes.val.length) (i names : Usize)
    (N : firm.mirror.Needs) (hi : i.val < g.plan.nodes.val.length) (hN : Found g wanted (i.val + 1) N) :
    firm.mirror.Mirror.need M i names N ⦃ b N' => Found g wanted i.val N' ∧
      (b = true ↔ (Needs g wanted i.val → g.shadow = false → HasName g.plan names.val i.val)) ⦄ := by
  unfold firm.mirror.Mirror.need
  have := points_len h
  have := hN.len
  have := hN.drawn.1
  have := g.plan.nodes.property
  step as ⟨d, hd⟩
  have hv := point_of h hi
  rw [getElem!_pos M.store.points.val _ (by omega), ← hd] at hv
  refine spec_bind (Terms.there_spec hv) fun t ht => write_at N.need i (by omega) fun back hb => ?_
  generalize hv1 : back (N.need.val[i.val] && decide (¬ t = true)) = v
  have ev := hv1 ▸ hb _
  have here : (N.need.val[i.val] && decide (¬ t = true)) = true ↔ Needs g wanted i.val := by
    rw [needs_iff, Bool.and_eq_true, ← getElem!_pos N.need.val, hN.low _ (by omega), decide_eq_true_eq, ht, and_comm]
    exact and_congr_right fun _ => or_congr_right (exists_congr fun u => ⟨fun c => c.2, fun c => ⟨reads_lt hP (needs_lt hP hw c.1) c.2, c⟩⟩)
  have other : ∀ w ≠ i.val, v.val[w]! = N.need.val[w]! := fun w c => by simp [ev, List.getElem!_eq_getElem?_getD, Ne.symm c]
  have lv : v.val.length = g.plan.nodes.val.length := by simp [ev, hN.len]
  have self : v.val[i.val]! = true ↔ Needs g wanted i.val := by rw [← here, ev, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
  have high : ∀ w, i.val ≤ w → (v.val[w]! = true ↔ Needs g wanted w) := fun w c => by
    by_cases e : w = i.val
    · exact e ▸ self
    · rw [other w e]; exact hN.high w (by omega)
  have split {p : ℕ → Prop} : (∃ v, i.val ≤ v ∧ p v) ↔ (∃ v, i.val + 1 ≤ v ∧ p v) ∨ p i.val :=
    ⟨fun ⟨v, a, b⟩ => a.eq_or_lt.elim (fun e => .inr (e ▸ b)) fun l => .inl ⟨v, l, b⟩,
      fun c => c.elim (fun ⟨v, a, b⟩ => ⟨v, by omega, b⟩) fun b => ⟨_, le_rfl, b⟩⟩
  simp only [uncurry_apply_pair, hv1]
  step as ⟨b, hb2⟩
  rw [← getElem!_pos v.val] at hb2
  split
  · have yes := self.1 (hb2 ▸ ‹_›)
    refine spec_mono (reads_spec hP h i names _ hi lv (by dsimp only; omega)) ?_
    rintro ⟨b', N'⟩ ⟨r1, r2, r3, r4⟩
    refine ⟨⟨r1, fun w c => ?_, fun w c => ?_, by rw [r3]; split <;> simp <;> omega, fun w => ?_⟩, by simpa [yes] using r4⟩
    · rw [r2, high w c, or_iff_left fun m => by have := reads_lt hP hi m; omega]
    · rw [r2, other w (by omega), hN.low w (by omega), split, or_assoc]; simp [yes]
    · rw [r3, nats_append, List.mem_append, hN.drawn.2]
      by_cases e : w = i.val
      · subst e; split <;> simp [nats, *]
      · have : w ∉ nats (if IsDrawn g.plan i.val then [i] else []) := by split <;> simp [nats, e]
        rw [or_iff_left this]; exact and_congr_left' (by omega)
  · have no := mt self.2 (hb2 ▸ ‹_›)
    refine (spec_ok _).2 ⟨⟨lv, high, fun w c => ?_, by dsimp only; omega, fun w => ?_⟩, by simp [no]⟩
    · rw [other w (by omega), hN.low w (by omega), split]; simp [no]
    · rw [hN.drawn.2]
      by_cases e : w = i.val
      · simp [e, no]
      · exact and_congr_left' (by omega)
theorem needs_spec (hP : Mirrored g.plan) (h : IsMirror M g) (hw : ∀ w ∈ wanted, w < g.plan.nodes.val.length) (names : Usize)
    (N : firm.mirror.Needs) (good : Bool) (hN : Found g wanted g.plan.nodes.val.length N) :
    firm.mirror.Mirror.needs M names N good ⦃ b N' => Found g wanted 0 N' ∧
      (b = true ↔ good = true ∧ (g.shadow = false → ∀ w, Needs g wanted w → HasName g.plan names.val w)) ⦄ := by
  unfold firm.mirror.Mirror.needs firm.mirror.Mirror.needs_loop
  have n : M.plan.nodes.len.val = g.plan.nodes.val.length := by rw [plan_eq h]; simpa using bent_len
  refine index_loop _ (fun k (s : firm.mirror.Needs × Bool) => Found g wanted (g.plan.nodes.val.length - k) s.1 ∧ (s.2 = true ↔ good = true ∧
    (g.shadow = false → ∀ w, g.plan.nodes.val.length - k ≤ w → Needs g wanted w → HasName g.plan names.val w))) _ _ _ (N, good) (by simp)
    ⟨hN, by simpa using fun _ _ w c m => absurd (needs_lt hP hw m) (by omega)⟩ ?_ ?_
  · rintro k it it' ⟨N1, b⟩ hk e ⟨k1, k2⟩
    simp only [firm.mirror.Mirror.needs_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i, hi⟩
    have e1 : g.plan.nodes.val.length - k.val = i.val + 1 := by omega
    have e2 : g.plan.nodes.val.length - (k.val + 1) = i.val := by omega
    rw [e1] at k1 k2
    step with need_spec hP h hw i names N1 (by omega) k1 as ⟨b', N2, r1, r2⟩
    refine ⟨_, rfl, e2 ▸ r1, ?_⟩
    rw [e2, Bool.and_eq_true, k2, r2, and_assoc]
    exact and_congr_right fun _ => ⟨fun ⟨p, q⟩ s w c m => c.eq_or_lt.elim (fun e => e ▸ q (e ▸ m) s) fun l => p s w l m,
      fun p => ⟨fun s w c => p s w (by omega), fun m s => p s _ le_rfl m⟩⟩
  · rintro it it' ⟨N1, b⟩ e ⟨k1, k2⟩
    simp only [firm.mirror.Mirror.needs_loop.body, e, bind_tc_ok]
    rw [n, Nat.sub_self] at k1 k2
    exact (spec_ok _).2 ⟨_, rfl, k1, by simpa using k2⟩

end Mirror

end Refine.SeedEngineFirm.Proof
