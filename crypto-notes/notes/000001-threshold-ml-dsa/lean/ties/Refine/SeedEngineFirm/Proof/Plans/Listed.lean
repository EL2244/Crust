import Refine.SeedEngineFirm.Proof.Plans.Reads
/-! # The lines of checks and audits -/
noncomputable section
namespace Refine.SeedEngineFirm.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word vec most card word_val word_eq vec_eq vec_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx)
variable (W : Words64) {P : Plan}
include W

theorem under_spec (c : Usize) (hc : c.val < (tallies P).length) (h : (under P c.val).length < cap) :
    audit.Plan.under P c ⦃ l => nats l.val = under P c.val ⦄ := by
  have := umax W
  unfold audit.Plan.under audit.Plan.under_loop
  unfold under tallies at *
  cases e : P.firm with
  | none => simp [e] at hc
  | some F =>
    simp only [e, Option.elim_some, cap_eq] at hc h ⊢
    rw [idx _ _ hc, bind_tc_ok]
    refine each_loop F.tallies.val[c.val]!.tests.val _ (fun l (x : alloc.vec.Vec Usize) => nats x.val = l.flatMap Slots.order) _ _ _ (by simp) rfl
      (fun i it it' s k t hi ht _ sub e hs => ?_) fun it it' s e hs => ?_
    · have a := (sub.sublist.flatMap Slots.order).length_le
      simp only [audit.Plan.under_loop.body, e, bind_tc_ok, unc, idx _ _ hc, idx _ _ hi, ht]
      simp only [List.flatMap_append, List.flatMap_singleton, ← hs, Slots.order, List.length_append, nats_length] at a ⊢
      refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun x hx => ?_
      refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp [hx]; omega)) fun y hy => ?_
      exact (spec_ok _).2 ⟨_, rfl, by simp [hy, hx, nats]⟩
    · simp only [audit.Plan.under_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
omit W in
theorem push_if_spec (out : alloc.vec.Vec Wire) (w : Option Wire) (h : out.val.length + w.toList.length ≤ Usize.max) :
    audit.push_if out w ⦃ l => l.val = out.val ++ w.toList ⦄ := by
  unfold audit.push_if
  cases w with
  | none => simp
  | some w =>
    have : out.val.length < Usize.max := h
    step as ⟨x, hx⟩
    exact hx
theorem reads_spec (i : Usize) (out : alloc.vec.Vec Wire) (hi : i.val < P.lines.val.length) (ho : out.val.length < 2 ^ 62)
    (h : (readBy (line P i.val)).length < cap) : audit.Plan.reads P i out ⦃ l => nats l.val = nats out.val ++ readBy (line P i.val) ⦄ := by
  have := umax W
  unfold audit.Plan.reads audit.Plan.reads_loop
  rw [idx _ _ hi, bind_tc_ok, ← line]
  generalize line P i.val = L at *
  simp only [readBy, nats_length, List.length_append, cap_eq] at h
  refine spec_bind (each_loop L.form.products.val _ (fun l (x : alloc.vec.Vec Wire) => x.val = out.val ++ l.flatMap fun p => [p.1, p.2])
    (fun x : alloc.vec.Vec Wire => x.val = out.val ++ L.form.products.val.flatMap fun p => [p.1, p.2]) _ _ (by simp) (by simp)
    (fun k it it' s l p hk hp _ sub e hs => ?_) fun it it' s e hs => ?_) fun a ha => ?_
  · have a := (sub.sublist.flatMap fun p => [p.1, p.2]).length_le
    simp only [audit.Plan.reads_loop.body, e, bind_tc_ok, unc, idx _ _ hk, lift, hp]
    simp only [List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_cons, List.length_nil] at a ⊢
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [hs, List.length_append]; show _ + 2 ≤ _; omega)) fun x hx => ?_
    exact (spec_ok _).2 ⟨_, rfl, by simp [hx, hs]⟩
  · simp only [audit.Plan.reads_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  have la := congrArg List.length ha
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec Wire => x.val = a.val ++ L.dot.toList.flatMap fun d => [d.left.wire, d.right.wire]) ?_ fun b hb => ?_
  · cases e : L.dot with
    | none => simp
    | some d =>
      simp only [e, lift, bind_tc_ok, List.length_append] at h la ⊢
      exact spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by show _ + 2 ≤ _; omega)) fun x hx => by simp [hx]
  have lb := congrArg List.length hb
  rw [List.length_append] at la lb
  refine spec_bind (push_if_spec _ _ (by omega)) fun c hc => ?_
  have lc := congrArg List.length hc
  rw [List.length_append] at lc
  refine spec_bind (push_if_spec _ _ (by omega)) fun d hd => ?_
  have ld := congrArg List.length hd
  rw [List.length_append] at ld
  refine spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val]; omega)) fun x hx => ?_
  rw [hx, hd, hc, hb, ha, deref_val, readBy]
  simp only [nats_append, List.append_assoc]
omit W in
theorem all_ready_spec (l : Slice Wire) (a : Usize) (h : ∀ w ∈ nats l.val, w < P.nodes.val.length) :
    audit.Plan.all_ready P l a ⦃ x => ∀ d, x.val ≤ d ↔ a.val ≤ d ∧ ∀ w ∈ nats l.val, (node P w).ready.val ≤ d ⦄ := by
  unfold audit.Plan.all_ready audit.Plan.all_ready_loop
  refine each_loop l.val _ (fun k (x : Usize) => ∀ d, x.val ≤ d ↔ a.val ≤ d ∧ ∀ w ∈ nats k, (node P w).ready.val ≤ d) _ _ _ (by simp) (by simp [nats])
    (fun i it it' s k w hi hw _ sub e hs => ?_) fun it it' s e hs => ?_
  · simp only [audit.Plan.all_ready_loop.body, e, bind_tc_ok, unc, sidx _ _ hi, hw]
    refine spec_bind (ready_spec P _ (h _ (List.mem_map_of_mem (last_mem sub)))) ?_
    rintro _ rfl
    refine spec_bind (larger_spec _ _) fun x hx => (spec_ok _).2 ⟨_, rfl, fun d => ?_⟩
    simp only [hx, max_le_iff, hs, nats_append, List.mem_append, or_imp, forall_and, and_assoc]
    simp [nats]
  · simp only [audit.Plan.all_ready_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem stands_at_spec (h : LinesOk P) (i : Usize) (hi : i.val < P.lines.val.length) : audit.Plan.stands_at P i ⦃ x => ∀ d < cap, x.val ≤ d ↔
    (∀ w ∈ readBy (line P i.val), (node P w).ready.val ≤ d) ∧ ((line P i.val).wire.isSome ∨ ∃ u ∈ (line P i.val).public, (shown P u.val).ready.val ≤ d) ⦄ := by
  have := umax W
  obtain ⟨h1, h2, h3⟩ := h.lines _ (line_eq hi ▸ List.getElem_mem hi)
  unfold audit.Plan.stands_at
  rw [idx _ _ hi, bind_tc_ok, ← line]
  refine spec_bind (Pₘ := fun x : Usize => ∀ d < cap, (∀ w ∈ readBy (line P i.val), (node P w).ready.val ≤ d) → (x.val ≤ d ↔
    ((line P i.val).wire.isSome ∨ ∃ u ∈ (line P i.val).public, (shown P u.val).ready.val ≤ d))) ?_ fun a ha => ?_
  · cases e : (line P i.val).wire with
    | some w =>
      have m : w.val ∈ readBy (line P i.val) := by simp [readBy, nats, e]
      exact spec_mono (ready_spec P w (h2 _ m)) fun x hx d _ c => by simpa [hx] using c _ m
    | none =>
      cases e' : (line P i.val).public with
      | some u => exact spec_mono (ready_public_spec P u (h3 u e')) fun x hx d _ _ => by simp [hx]
      | none => exact (spec_ok _).2 fun d hd _ => by rw [cap_eq] at hd; simp; omega
  refine spec_bind (reads_spec W i _ hi (by simp) h1) fun l hl => ?_
  have hl : nats l.deref.val = readBy (line P i.val) := by simpa [nats] using hl
  refine spec_mono (all_ready_spec _ _ (hl ▸ h2)) fun x hx d hd => ?_
  rw [hx, hl]
  exact ⟨fun c => ⟨c.2, (ha d hd c.2).1 c.1⟩, fun c => ⟨(ha d hd c.1).2 c.2, c.1⟩⟩
omit W in
theorem cover_spec (o : Slice Bool) (l : Slice Usize) (h : ∀ i ∈ nats l.val, i < o.val.length) :
    audit.cover o l ⦃ x => x.val.length = o.val.length ∧ ∀ i < o.val.length, (x.val[i]! = true ↔ o.val[i]! = true ∧ i ∉ nats l.val) ⦄ := by
  unfold audit.cover audit.cover_loop
  refine each_loop l.val _ (fun k (x : Slice Bool) => x.val.length = o.val.length ∧
    ∀ i < o.val.length, (x.val[i]! = true ↔ o.val[i]! = true ∧ i ∉ nats k)) _ _ _ (by simp) (by simp [nats])
    (fun i it it' s k w hi hw _ sub e hs => ?_) fun it it' s e hs => ?_
  · simp only [audit.cover_loop.body, e, bind_tc_ok, unc, sidx _ _ hi, hw]
    have := h _ (List.mem_map_of_mem (last_mem sub))
    step as ⟨x, hx⟩
    refine ⟨_, rfl, by simp [hx, hs.1], fun j hj => ?_⟩
    have b := hs.2 j hj
    by_cases c : w.val = j
    · subst c
      rw [hx, Slice.set_val_eq, getElem!_pos _ _ (by simp; omega)]
      simp [nats]
    · rw [hx, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c, ← List.getElem!_eq_getElem?_getD, b]
      simp [nats, Ne.symm c]
  · simp only [audit.cover_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem open_lines_spec (h : LinesOk P) (n d : Usize) (hn : n.val = P.lines.val.length) : audit.Plan.open_lines P n d ⦃ x => x.val.length = n.val ∧
    ∀ i < n.val, (x.val[i]! = true ↔ ∀ c < (tallies P).length, (tallies P)[c]!.commit.val < d.val → i ∉ under P c) ⦄ := by
  unfold audit.Plan.open_lines audit.Plan.open_lines_loop
  refine spec_bind (fromElem_spec _ _ rfl _) fun a ha => ?_
  rw [tallies_eq, bind_tc_ok]
  refine index_loop _ (fun k (x : alloc.vec.Vec Bool) => x.val.length = n.val ∧
    ∀ i < n.val, (x.val[i]! = true ↔ ∀ c < k, (tallies P)[c]!.commit.val < d.val → i ∉ under P c)) _ _ _ _ (by simp)
    ⟨by simp [ha], fun i hi => by simp [ha, hi]⟩ (fun c it it' s hc e hs => ?_) fun it it' s e hs => ?_
  · have hc : c.val < (tallies P).length := by simpa using hc
    simp only [audit.Plan.open_lines_loop.body, e, bind_tc_ok, unc, tallies_eq, sidx (tallySlice P) c (by simpa using hc), tallySlice_val, lift,
      UScalar.lt_equiv, Nat.forall_lt_succ_right]
    split <;> rename_i q
    · refine spec_bind (under_spec W c hc (h.checks _ hc).1) fun u hu => ?_
      refine spec_bind (cover_spec _ _ fun i hi => ?_) fun x hx => (spec_ok _).2 ⟨_, rfl, ?_⟩
      · have := (h.checks _ hc).2 i (by rwa [deref_val, hu] at hi)
        show i < s.val.length
        omega
      · rw [deref_val, hu] at hx
        refine ⟨hx.1.trans hs.1, fun i hi => ?_⟩
        rw [← hs.2 i hi, imp_iff_right q]
        exact hx.2 i (hs.1 ▸ hi :)
    · exact (spec_ok _).2 ⟨_, rfl, hs.1, fun i hi => by simp only [hs.2 i hi, q, false_imp_iff, and_true]⟩
  · simp only [audit.Plan.open_lines_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem audited_spec (h : LinesOk P) (d a : Usize) (hd : d.val < cap) : audit.Plan.audited P d a ⦃ l => nats l.val = audited P d.val a.val ⦄ := by
  unfold audit.Plan.audited audit.Plan.standing audit.Plan.standing_loop audited
  refine spec_bind (open_lines_spec W h _ d (by simp)) fun o ho => ?_
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ho
  suffices ∀ q : ℕ → Bool, (∀ i, q i = true ↔ (∀ c < (tallies P).length, (tallies P)[c]!.commit.val < d.val → i ∉ under P c) ∧
      (line P i).«name».val = a.val ∧ (∀ w ∈ readBy (line P i), (node P w).ready.val ≤ d.val) ∧
      ((line P i).wire.isSome ∨ ∃ u ∈ (line P i).public, (shown P u.val).ready.val ≤ d.val)) →
      _ ⦃ (l : alloc.vec.Vec Usize) => nats l.val = (List.range P.lines.val.length).filter q ⦄ from this _ fun _ => decide_eq_true_iff
  intro q hq
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize) => nats x.val = (List.range k).filter q) _ _ _ _ (by simp) rfl
    (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_
  · have hi : i.val < o.deref.val.length := by simpa using hi
    have hi' : i.val < P.lines.val.length := by simpa [ho.1] using hi
    have ls : s.val.length ≤ i.val := by rw [← nats_length, hs]; exact (List.length_filter_le ..).trans (by simp)
    have := P.lines.property
    have no : ¬ q i.val = true → (ok (.cont (it', s)) : Result (ControlFlow _ (alloc.vec.Vec Usize))) ⦃ r => ∃ s', r = .cont (it', s') ∧
        nats s'.val = (List.range (i.val + 1)).filter q ⦄ := fun c => (spec_ok _).2 ⟨_, rfl, by simp [List.range_succ, hs, c]⟩
    simp only [audit.Plan.standing_loop.body, e, bind_tc_ok, unc, sidx _ _ hi, idx _ _ hi', deref_val, ho.2 _ hi', ← line.eq_1, UScalar.eq_equiv]
    rw [hq] at no
    refine ite_spec (fun c1 => ite_spec (fun c2 => ?_) fun c2 => no fun c => c2 c.2.1) fun c1 => no fun c => c1 c.1
    refine spec_bind (stands_at_spec W h i hi') fun x hx => ite_spec (fun c3 => ?_) fun c3 => no fun c => c3 ((hx _ hd).2 c.2.2)
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, nats_append, hs, List.range_succ, List.filter_append, List.filter_cons_of_pos ((hq _).2 ⟨c1, c2, (hx _ hd).1 c3⟩)]
    rfl
  · simp only [audit.Plan.standing_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ho.1] using hs⟩

omit W in
theorem _root_.Refine.SeedEngineFirm.listed_holds : Listed := fun W _ h =>
  ⟨fun c hc => under_spec W c hc (h.checks _ hc).1, fun i out hi ho => reads_spec W i out hi ho (h.lines _ (line_eq hi ▸ List.getElem_mem hi)).1,
    audited_spec W h⟩

end Refine.SeedEngineFirm.Plans
