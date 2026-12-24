import Refine.SeedEngine.Proof.After.Grow
import Refine.SeedEngine.Proof.Draw.Serves
/-! # A run after the message: open and grow -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof

section Carry
variable {P P' : Plan} {d : ℕ} (E : Extends P' P d)
include E
theorem deg_grow : deg P' = deg P := by rw [deg, deg, E.runs.2.2.1]
theorem node_grow {w : ℕ} (h : w < P.nodes.val.length) : node P' w = node P w := cell_prefix E.earlier.1 h
theorem step_grow {p : ℕ} (h : p < P.steps.val.length) : step P' p = step P p := cell_prefix E.earlier.2.1 h
theorem line_grow {i : ℕ} (h : i < P.lines.val.length) : ∃ u, line P' i = { line P i with rule := u } := by
  have le : P.lines.val.length ≤ P'.lines.val.length := by simpa [bareLines] using E.earlier.2.2.2.2.1.length_le
  have := cell_prefix E.earlier.2.2.2.2.1 (i := i) (by simpa [bareLines] using h)
  rw [bareLines, bareLines, getElem!_pos _ i (by simp; omega), getElem!_pos _ i (by simpa using h), List.getElem_map, List.getElem_map] at this
  rw [line, line, getElem!_pos P.lines.val i h, getElem!_pos P'.lines.val i (by omega)]
  refine ⟨P'.lines.val[i].rule, ?_⟩
  generalize P'.lines.val[i] = a at *
  generalize P.lines.val[i] = b at *
  cases a; cases b; simpa using this
theorem check_grow {c : ℕ} (h : c < P.checks.val.length) : c < P'.checks.val.length ∧ (checkOf P' c).folds = (checkOf P c).folds := by
  have le : P.checks.val.length ≤ P'.checks.val.length := by simpa [bareChecks] using E.earlier.2.2.2.2.2.length_le
  have := cell_prefix E.earlier.2.2.2.2.2 (i := c) (by simpa [bareChecks] using h)
  rw [bareChecks, bareChecks, getElem!_pos _ c (by simp; omega), getElem!_pos _ c (by simpa using h), List.getElem_map, List.getElem_map] at this
  rw [checkOf, checkOf, getElem!_pos P.checks.val c h, getElem!_pos P'.checks.val c (by omega)]
  exact ⟨by omega, congrArg (·.folds) this⟩

theorem sides_grow {R T : Type} [CommRing R] {C : Check.Checks R} {f : Folds} {good : T → Prop} {el : T → R} {l : ℕ} {c : check.Side T}
    {σ : Check.Side R} (hf : ∀ i ∈ Check.order f, i < P.lines.val.length) (h : Check.Sides C P f good el l c σ) :
    Check.Sides C P' f good el l c σ := by
  have sm (i) (hi : i ∈ nats f.small.val) := line_grow E (hf i (List.mem_append_left _ hi))
  have has {w g} (a : Check.HasGroup C P w g) : Check.HasGroup C P' w g := by
    refine ⟨a.1.trans_le E.earlier.1.length_le, ?_⟩
    rw [node_grow E a.1]; exact a.2
  have fac {w} (a : Check.Factor P f w) : Check.Factor P' f w := by
    obtain ⟨i, hi, p, hp, e⟩ := a
    obtain ⟨u, hu⟩ := sm i hi
    exact ⟨i, hi, p, by rw [hu]; exact hp, e⟩
  have gr : Check.groups C P' f = Check.groups C P f := if_congr .rfl rfl (congrArg List.sum (List.map_congr_left fun i hi => by
    obtain ⟨u, hu⟩ := sm i hi
    simp only [Check.takes, hu]))
  obtain ⟨g1, g2, g3⟩ := h.grouped
  exact ⟨h.fine, h.lengths, ⟨⟨g1.weights, g1.size, fun e he => ⟨has (g1.entries e he).1, has (g1.entries e he).2.1, (g1.entries e he).2.2⟩⟩,
    gr ▸ g2, fun e he => ⟨fac (g3 e he).1, fac (g3 e he).2⟩⟩, h.first, h.others, h.main⟩

theorem claims_grow {f : Folds} {l : ℕ} {c : check.Claim} {σ : Check.Claimed} (hf : ∀ i ∈ Check.order f, i < P.lines.val.length)
    (hr : ∀ n, f.ring ≠ .L n) (h : Check.Claims P f l c σ) : Check.Claims P' f l c σ := by
  cases c <;> cases σ <;> first | exact h.elim | exact ⟨h.1, sides_grow E hf h.2⟩ | exact h.1.elim fun n c => (hr n c.1).elim

theorem pends_grow (h : Running P) {l : List run.after.Active} {a : List Pending} (p : Pends P l a) : Pends P' l a := by
  refine ⟨p.1, p.2.imp fun u v ⟨c1, c2, c3, c4, c5⟩ => ?_⟩
  obtain ⟨g1, g2⟩ := check_grow E c3
  have e : v.folds P' = v.folds P := by rw [Pending.folds, Pending.folds, foldsAt, foldsAt, g2]
  exact ⟨c1, c2, g1, g2 ▸ c4, e ▸ claims_grow E ((h.checks _ (check_mem c3)).2.2.2.2 _ (folds_mem c4)).2.1
    (fun n c => by
      have := (h.plain.1.rings.1 _ (check_mem c3)).subset (List.mem_map_of_mem (f := (·.ring)) (folds_mem c4))
      rw [show (foldsAt P v.check v.ring).ring = .L n from c] at this
      simp at this) c5⟩

theorem held_grow (h : Running P) (h' : Running P') {w : ℕ} (hw : w < P.nodes.val.length) : heldBits P' w = heldBits P w := by
  have big {Q : Plan} (h : Running Q) (hw : w < Q.nodes.val.length) : ¬ FromSmall Q w := fun ⟨r, a, e, u⟩ => by
    have := (h.plain.1.nodes w hw).2.2.2.2
    rw [e] at this
    have := h.draw.2 (region Q r.val) (by rw [region, getElem!_pos Q.regions.val _ this.1]; exact List.getElem_mem _)
    simp [u] at this
  simp only [heldBits, node_grow E hw, big h hw, big h' (hw.trans_le E.earlier.1.length_le), if_false, held, h.bits, h'.bits, E.runs.2.2.2.1]
end Carry

/-- Vectors under a list of shapes, filled with nothing. -/
theorem cells_grow {Q Q' : ℕ → store.Data → Vec → Prop} {l l' : List store.Data} {x : ℕ → Vec} {n n' : ℕ} (hl : l.length = n) (le : n ≤ n')
    (h : ∀ i (h : i < l.length), Q i l[i] (x i)) (same : ∀ i < n, Q' i = Q i) (none : ∀ i, Q' i .None .none)
    (e : l' = l ++ List.replicate (n' - l.length) .None) :
    l'.length = n' ∧ ∀ i (h : i < l'.length), Q' i l'[i] (if i < n then x i else .none) := by
  subst e
  refine ⟨by simp; omega, fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c, if_pos (hl ▸ c), same i (hl ▸ c)]; exact h i c
  · rw [List.getElem_append_right (by omega), List.getElem_replicate, if_neg (hl ▸ c)]; exact none i

variable {X : seed_engine.Ext} {aes : Cipher} {k : keys.Keys} {P : Plan}

theorem masks_keeps (y : Online) (a : ℕ) : (y.masks aes k a).2 = { y with mem := (y.masks aes k a).2.mem } := by
  unfold Online.masks; dsimp only; split <;> rfl

theorem room_waiting (h : Growing P) (x : Online) (hd : x.done ≤ rounds P) (le : x.plan.nodes.val.length ≤ P.nodes.val.length)
    (wl : x.waiting.length ≤ cap)
    (wb : ∀ l ∈ x.waiting, l.length ≤ x.plan.nodes.val.length ∧ ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) :
    rounds P < (x.room P).waiting.length ∧ (x.room P).waiting.length ≤ cap ∧
      ∀ l ∈ (x.room P).waiting, l.length ≤ P.nodes.val.length ∧ ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op := by
  obtain ⟨l1, l2⟩ := h.lengths
  simp only [Online.room, List.length_map, List.length_range]
  refine ⟨(Nat.lt_succ_self _).trans_le ((le_max_right ..).trans (le_foldr ..)), foldr_le (max_le wl l2) fun b hb => ?_, fun l hl => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
    have hw : w < P.nodes.val.length := by have := List.mem_range'_1.1 hw; omega
    have := h.ready (node P w) (by rw [node, getElem!_pos P.nodes.val _ hw]; exact List.getElem_mem hw)
    omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
    have old : (x.waiting.getD j []).length ≤ x.plan.nodes.val.length ∧ ∀ w ∈ x.waiting.getD j [], w < P.nodes.val.length ∧ Local (node P w).op := by
      rw [List.getD_eq_getElem?_getD]
      cases c : x.waiting[j]? with
      | none => simp
      | some l => exact wb l (List.mem_of_getElem? c)
    refine ⟨?_, fun w hw => (List.mem_append.1 hw).elim (old.2 w) fun c => ?_⟩
    · rw [List.length_append]
      refine (Nat.add_le_add old.1 (List.length_filter_le ..)).trans ?_
      rw [List.length_range']; omega
    · have := List.mem_filter.1 c
      have h1 := List.mem_range'_1.1 this.1
      exact ⟨by omega, (of_decide_eq_true this.2).1⟩

/-- extend on a plan that extends the present one, on the fields that it reads and writes. -/
theorem grown_spec (W : Words64) (h : Growing P) (S : DrawsMasks X aes k P) (r : run.Run) (x : Online) (E : Extends P x.plan x.done)
    (ht : k.terms = x.plan.terms) (hp : r.plan = x.plan) (dn : r.done.val = x.done) (hd : x.done ≤ rounds x.plan) (st : Stands x.plan r.store x.mem)
    (bits : ∀ w < x.plan.nodes.val.length, ∀ n l, x.mem.points w = .two n l → heldBits P w = heldBits x.plan w)
    (wt : r.waiting.val.map (nats ·.val) = x.waiting) (wl : x.waiting.length ≤ cap)
    (wb : ∀ l ∈ x.waiting, l.length ≤ x.plan.nodes.val.length ∧ ∀ w ∈ l, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op)
    (dr : r.dropped.val.map (nats ·.val) = List.replicate x.waiting.length []) (gv : nats r.given.val = givens x.plan)
    (nm : r.names.val.map (bytes ·.val) = x.names) : let y := (x.room P).masks aes k x.plan.regions.val.length
    run.after.Run.extend { r with plan := P } k r.plan.regions.len ⦃ o r' => Matches Done o y.1 ∧
      r' = { r with plan := P, store := r'.store, waiting := r'.waiting, dropped := r'.dropped, given := r'.given } ∧ Stands P r'.store y.2.mem ∧
      (r'.waiting.val.map (nats ·.val) = (x.room P).waiting ∧ rounds P < (x.room P).waiting.length ∧ (x.room P).waiting.length ≤ cap ∧
        ∀ l ∈ (x.room P).waiting, l.length ≤ P.nodes.val.length ∧ ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) ∧
      r'.dropped.val.map (nats ·.val) = List.replicate (x.room P).waiting.length [] ∧ nats r'.given.val = givens P ⦄ := by
  have n1 := E.earlier.1.length_le
  have hd : x.done ≤ rounds P := hd.trans E.runs.2.2.2.2
  have er : r.plan.regions.len.val = x.plan.regions.val.length := by simp [hp]
  have more := room_waiting h x hd n1 wl fun l hl => ⟨(wb l hl).1, fun w hw =>
    have := (wb l hl).2 w hw
    ⟨by omega, by rw [node_grow E this.1]; exact this.2⟩⟩
  rw [← er]
  refine spec_mono (extend_spec W h S (ht.trans E.runs.2.2.1.symm) { r with plan := P } x r.plan.regions.len rfl
    (er ▸ E.earlier.2.2.2.1.length_le) st.points.1 n1 (fun s e1 e2 e3 e4 e5 => ⟨?_, ?_, ?_, ?_, e5 ▸ .nil, fun w hw k l q => ?_⟩) dn hd wt
    (fun l hl => (wb l hl).1) dr ?_ nm) fun ⟨o, r'⟩ ⟨m, e, s1, s2, s3, s4⟩ => ⟨m, e, s1, ⟨s2, more⟩, s3, s4⟩
  · exact cells_grow st.points.1 n1 st.points.2 (fun i hi => by rw [deg_grow E, node_grow E hi]) (fun _ => trivial) e1
  · exact cells_grow st.values.1 n1 st.values.2 (fun i hi => by rw [deg_grow E, node_grow E hi]) (fun _ => trivial) e2
  · exact e3 ▸ shows_grow E st.publics
  · exact cells_grow st.handed.1 E.earlier.2.1.length_le st.handed.2 (fun i hi => by rw [deg_grow E, step_grow E hi]) (fun _ => trivial) e4
  · by_cases c : w < x.plan.nodes.val.length
    · have q : x.mem.points w = .two k l := by simpa [Online.room, c] using q
      rw [bits w c k l q]
      exact st.held w c k l q
    · simp [Online.room, c] at q
  · rw [show nats r.given.val = _ from gv, givens]
    exact List.filter_congr fun w hw => by rw [node_grow E (List.mem_range.1 hw)]

theorem grow_spec (W : Words64) (h : Running P) (S : Serves X aes k P) {r : run.Run} {x : Online} (h0 : Running x.plan) (R : Drives r x) :
    run.after.Run.grow r k P ⦃ o r' => Matches Done o (x.grow aes k P).1 ∧ Drives r' (x.grow aes k P).2 ⦄ := by
  unfold run.after.Run.grow Online.grow
  rw [if_neg (by simp [R.seals.1]), stageEq_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun y : run.Run × core.result.Result Unit Abort =>
    let a : Online.Move Unit := if x.stage = .Ready ∧ x.On k ∧ Extends P x.plan x.done then (x.room P).masks aes k x.plan.regions.val.length
      else (.error .Order, x)
    Matches Done y.2 a.1 ∧ Drives y.1 a.2) ?_ fun y hy => ends_spec hy.1 hy.2
  have no (c : ¬ (x.stage = .Ready ∧ x.On k ∧ Extends P x.plan x.done)) : (ok (r, .Err .Order) : Result (run.Run × core.result.Result Unit Abort)) ⦃ y =>
      let a : Online.Move Unit := if x.stage = .Ready ∧ x.On k ∧ Extends P x.plan x.done then (x.room P).masks aes k x.plan.regions.val.length
        else (.error .Order, x)
      Matches Done y.2 a.1 ∧ Drives y.1 a.2 ⦄ := (spec_ok _).2 (by simp only [if_neg c]; exact ⟨rfl, R⟩)
  split
  swap
  · rename_i c; exact no fun d => c (by simp [R.view.2.1, d.1])
  rename_i c1
  have c1 : x.stage = .Ready := by simpa [R.view.2.1] using c1
  refine spec_bind (fits_spec W R k) fun b hb => ?_
  split
  swap
  · rename_i c; exact no fun d => c (hb.2 d.2.1)
  rename_i c2
  refine spec_bind (extending_holds _ _ _) fun b2 hb2 => ?_
  rw [R.fixed.1, R.view.2.2.1] at hb2
  split
  swap
  · rename_i c; exact no fun d => c (hb2.2 d.2.2)
  rename_i c3
  have E := hb2.1 c3
  refine spec_bind (grown_spec W h.growing S.masks r x E (hb.1 c2).2.2.1 R.fixed.1 R.view.2.2.1 R.bounds.2 R.store
    (fun w hw _ _ _ => held_grow E h0 h hw) R.waiting.1 R.waiting.2.2.1 R.waiting.2.2.2 R.tables.1 R.tables.2 R.names)
    fun ⟨o, r'⟩ ⟨m, e, s1, s2, s3⟩ => (spec_ok _).2 ?_
  simp only [if_pos (⟨c1, hb.1 c2, E⟩ : _ ∧ _ ∧ _)]
  refine ⟨m, ?_⟩
  rw [masks_keeps, e]
  obtain ⟨f1, f2, f3, f4, f5⟩ := R.fixed
  exact ⟨⟨rfl, f2, f3, f4, (deg_grow E).symm ▸ f5⟩, R.view, s1, R.coins, s2, s3, ⟨R.panels.1, E.runs.2.2.1.symm ▸ R.panels.2⟩,
    ⟨by rw [show preparers (x.room P).plan = preparers x.plan by rw [preparers, preparers, ← E.runs.2.2.2.1]; rfl]; exact R.bounds.1,
      R.bounds.2.trans E.runs.2.2.2.2⟩, R.unused, R.names, ⟨pends_grow E h0 R.pending.1, R.pending.2⟩, R.seals⟩

theorem empty_spec (W : Words64) (id : Array U8 64#usize) (ht : Valid P.terms) (hf : P.folds.val = []) (s kept u) :
    run.Run.empty k id P s kept u ⦃ r => ∃ e z p a, IsSmall e (deg P) ∧ z.val = [] ∧ p.map (bytes ·.val.val) = printOf k ∧
      bytes a.val.val = List.replicate 32 0 ∧ r = ⟨P, k.me, k.«name», e, id, id, .Joined, 0#usize, s, none, .new _, none, kept, .new _, .new _,
        .new _, .new _, .new _, z, .new _, .new _, u, none, none, p, a⟩ ⦄ := by
  have key : run.Run.empty_loop ⟨0#usize, P.folds.len⟩ P.terms P.folds (.new _) ⦃ z => z.val = [] ⦄ := by
    unfold run.Run.empty_loop
    refine index_loop _ (fun _ (z : alloc.vec.Vec lam.Lam) => z.val = []) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' z hi e I
      simp [hf] at hi
    · intro it it' z e I
      simp only [run.Run.empty_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  unfold run.Run.empty
  step with key as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  exact spec_bind (small_spec P.terms ht) fun e he => spec_bind ((tags_holds W).1 k).1 fun p hp =>
    (spec_ok _).2 ⟨e, z, p, ⟨Array.repeat 32#usize 0#u8⟩, he, hz, hp, rfl, rfl⟩

/-- The start of a run, on plans of either kind. -/
theorem opened_spec (W : Words64) (F : Either k) (h : Growing P) (hc : P.covered = false) (S : DrawsMasks X aes k P) (id : Array U8 64#usize)
    (names : Slice (Array U8 64#usize)) (without : U64) : run.after.Run.opened k id names P without ⦃ o =>
      Matches (fun r x => Drives r x ∧ r.dead = none) o (Online.start aes k (bytes id.val) (names.val.map (bytes ·.val)) P) ⦄ := by
  have me : k.me.val < 32 := by have := F.fit.me; have := F.fit.valid.2.2.1; dsimp only at *; omega
  unfold run.after.Run.opened Online.start
  have no (c : ¬ ((names.val.map (bytes ·.val)).Nodup ∧ P.run = true ∧ P.terms = k.terms ∧ (preparers P).testBit k.me.val ∧ GuardedAs P k)) {a} :
      (ok (.Err .Order) : Result (core.result.Result run.Run Abort)) ⦃ o => Matches (fun r x => Drives r x ∧ r.dead = none) o
        (if (names.val.map (bytes ·.val)).Nodup ∧ P.run = true ∧ P.terms = k.terms ∧ (preparers P).testBit k.me.val ∧ GuardedAs P k then a
          else .error .Order) ⦄ :=
    (spec_ok _).2 (by rw [if_neg c]; rfl)
  simp only [rule.NAMES]
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  simp only [hb, Bool.false_eq_true, if_false, bind_tc_ok]
  refine spec_bind (twice_spec names) fun t ht => ?_
  split
  · rename_i c; exact no fun d => ht.1 c d.1
  rename_i c1
  split
  swap
  · rename_i c; exact no fun d => c d.2.1
  rename_i c2
  have t1 : k.tag.digest.val = [] := F.fit.tag.1
  have t2 : k.tag.signers.val = 0 := F.fit.tag.2.2.1
  rw [serves_eq, bind_tc_ok]
  split
  swap
  · rename_i c; exact no fun d => by simp [d.2.2.1, d.2.2.2.2, hc, t1, t2] at c
  rename_i c3
  obtain ⟨c5, c3, -⟩ := of_decide_eq_true c3
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  have bit := bit_one ha ha1
  split
  · rename_i c; exact no fun d => by have := d.2.2.2.1; simp_all [preparers]
  rename_i c4
  have c4 : (preparers P).testBit k.me.val := by
    by_contra d
    exact c4 (UScalar.eq_of_val_eq (by simp_all [preparers]))
  rw [if_pos ⟨not_not.1 fun d => c1 (ht.2 d), c2, c3, c4, c5⟩]
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 128#usize rfl as ⟨v, hv⟩
  refine spec_bind (empty_spec W id h.terms h.folds _ _ _) ?_
  rintro _ ⟨e, z, p, sum, he, hz, hp, hs, rfl⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  refine spec_bind (Pₘ := fun u : alloc.vec.Vec (Array U8 64#usize) => u.val = names.val) (spec_mono
    (alloc.slice.Slice.to_vec_spec _ names fun a _ => by
      obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 a fun _ _ => rfl)
      exact e) fun u hu => by rw [hu]; rfl) fun u hu => ?_
  generalize hx : (⟨⟨{ P with nodes := .new _ }, k.me.val, bytes k.«name».val, bytes id.val, bytes id.val, .Ready, 0,
    ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩, none, [], none, [], [], [], printOf k, List.replicate 32 0⟩,
    names.val.map (bytes ·.val), []⟩ : Online) = x
  have wt := room_waiting h x (by simp [← hx]) (by simp [← hx]) (by simp [← hx]) (by simp [← hx])
  refine spec_bind (extend_spec W h S c3.symm _ x 0#usize rfl (Nat.zero_le _) (by simp [← hx]) (by simp [← hx])
    (fun s e1 e2 e3 e4 e5 => ?_) (by simp [← hx]) (by simp [← hx]) (by simp [← hx]) (by simp [← hx]) (by simp [← hx]) (by simp [← hx, nats])
    (by simp [← hx, hu])) fun ⟨o, r'⟩ ⟨m, er, s1, s2, s3, s4⟩ => ?_
  · subst hx
    refine ⟨⟨by simp [e1], fun w hw => ?_⟩, ⟨by simp [e2], fun w hw => ?_⟩, ⟨by simp [e3], fun w hw => ?_⟩, ⟨by simp [e4], fun w hw => ?_⟩,
      e5 ▸ .nil, fun w hw k l => ?_⟩ <;>
      simp [e1, e2, e3, e4, Online.room]
  · dsimp only at m er s1 s2 s3 s4 ⊢
    have D : Drives r' ((x.room P).masks aes k 0).2 ∧ r'.dead = none := by
      rw [masks_keeps, er]
      subst hx
      exact ⟨⟨⟨rfl, rfl, rfl, rfl, he⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, s1, .none, ⟨s2, wt⟩, ⟨s3, s4⟩, by simp, ⟨mem_listed.2 ⟨me, c4⟩, Nat.zero_le _⟩,
        ⟨rfl, rfl, rfl, rfl, hz⟩, by simp [hu, Online.room], ⟨⟨.nil, .nil⟩, by simp [Online.room, cap]⟩, rfl, hp, hs⟩, rfl⟩
    show _ ⦃ o => Matches (fun r x => Drives r x ∧ r.dead = none) o (((x.room P).masks aes k 0).1.map fun _ => ((x.room P).masks aes k 0).2) ⦄
    change Matches Done o ((x.room P).masks aes k 0).1 at m
    generalize (x.room P).masks aes k 0 = y at *
    obtain ⟨y1, y2⟩ := y
    cases o <;> cases y1 <;> simp only [Matches] at m
    · simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches, Except.map] using D
    · simpa [core.result.Result.Insts.CoreOpsTry.branch, Matches, Except.map,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using m

theorem open_spec (W : Words64) (F : Either k) (h : Running P) (S : Serves X aes k P) (id : Array U8 64#usize) (names : Slice (Array U8 64#usize)) :
    run.after.Run.open k id names P ⦃ o => Matches Drives o (Online.start aes k (bytes id.val) (names.val.map (bytes ·.val)) P) ⦄ := by
  unfold run.after.Run.open
  simp only [firm.Plan.is_firm, h.plain.1.kind.1, core.option.Option.is_some, Option.isSome_none, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_mono (opened_spec W F h.growing h.plain.1.whole.1 S.masks id names _) fun o m => ?_
  generalize Online.start _ _ _ _ _ = y at *
  cases o <;> cases y <;> first | exact m.1 | exact m

end Refine.SeedEngine.Batch.Proof.After
