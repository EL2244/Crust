import Refine.SeedEngineFirm.Proof.Sheet.Run.Base
import Refine.SeedEngineFirm.Proof.Record
/-! # The tests of a check on the plan of a mirror -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Tallied)
open seed_engine.firm.account.course (Left)
open Mirror
variable {P B : Plan} {b : Bool} {t : Test} {k : Tallied}

theorem bent_lineOk (h : Mirrored P) {L} (l : Slots.LineOk P L) : Slots.LineOk (bent P b) L := by
  obtain ⟨l1, l2, l3, l4⟩ := l
  refine ⟨l1, by simpa only [DotFits, SideOk, bent_len, bent_ring, bent_count] using l2,
    by simpa only [IsWire, bent_len, bent_ring, bent_count, bent_slot, bent_terms] using l3, ?_⟩
  split at l4
  · obtain ⟨a1, a2, a3, a4, a5⟩ := l4
    refine ⟨by simpa using a1, by simpa only [FormOk, StarOk, IsWire, bent_len, bent_ring, bent_count] using a2, a3,
      by simpa only [IsWire, bent_len, bent_ring, bent_count] using a4, fun u m => ?_⟩
    obtain ⟨lt, e⟩ := bent_shownLow (b := b) h (a5 u m).1
    exact ⟨lt, e ▸ (a5 u m).2⟩
  · simpa only [IsWire, bent_len, bent_ring, bent_count, bent_terms] using l4
theorem bent_testOk {R T} [CommRing R] {C : Field R T} (h : Mirrored P) (k : Slots.TestOk C P t) : Slots.TestOk C (bent P b) t := by
  have e1 : line (bent P b) = line P := by cases b <;> rfl
  have e2 : (bent P b).lines = P.lines := by cases b <;> rfl
  have e3 : (bent P b).parties = P.parties := by cases b <;> rfl
  have e4 : starLanes (bent P b) = starLanes P := by funext i; simp only [starLanes, e1, bent_count]
  have e5 : Check.joined (bent P b) = Check.joined P := by cases b <;> rfl
  refine ⟨by simpa only [preparers, bent_terms, e3, bent_len, bent_count] using k.plan, k.ring, by simpa only [e1, e2] using k.small,
    by simpa only [e1, e2] using k.whole, fun i m => e1 ▸ bent_lineOk h (k.lines i m), by simpa only [e1, e4, e5] using k.size,
    by simpa only [e1] using k.counts, by simpa only [IsWire, bent_steps, bent_step, bent_len, bent_ring, bent_count] using k.levels,
    ⟨k.lasts.1, k.lasts.2.1, by simpa only [e1] using k.lasts.2.2.1, fun a m => ?_⟩, by simpa only [Slots.Ends, e1, e4, e5] using k.ends,
    by simpa only [IsWire, bent_terms, bent_len, bent_ring, bent_count] using k.blinds⟩
  obtain ⟨a1, a2, a3, a4, u, eu, hu⟩ := k.lasts.2.2.2 a m
  exact ⟨by simpa using a1, by simpa only [IsWire, bent_len, bent_ring, bent_count] using a2,
    by simpa only [IsWire, bent_len, bent_ring, bent_count] using a3, by simpa using a4, u, by simpa using eu, (bent_isShown h hu).1⟩
/-- What the rows of test t of the check k need of the plan. -/
structure Fits (B : Plan) (k : Tallied) (t : Test) : Prop where
  rules : Slots.TestOk fieldK B t ∨ Slots.TestOk fieldF B t ∨ Slots.TestOk fieldP B t ∨ ∃ n ≤ 22, Slots.TestOk (fieldL (deg B) n) B t
  weighed : t.weighed.val + t.levels.val.length < k.commit.val ∧ t.levels.val.length ≤ 64
  levels : ∀ l < t.levels.val.length, let q := (nats t.levels.val)[l]!
    IsPlace B q .Kept t.ring (2 * Slots.blocks t l - 2) ∧ (step B q).round.val = t.weighed.val + 1 + l
  lasts : (t.lasts.val.map (·.slot.val)).Pairwise (· < ·) ∧ ∀ a ∈ t.lasts.val, IsPlace B a.place.val .Open t.ring 1 ∧
    (step B a.place.val).slot.val = a.slot.val ∧ (step B a.place.val).round.val < k.commit.val
  plain : ∀ L ∈ B.lines.val, L.form.products.val = []
theorem Online.fits (h : Online B) (hk : k ∈ tallies B) : (k.tests.val.map (·.ring)).Nodup ∧ ∀ t ∈ k.tests.val, Fits B k t := by
  obtain ⟨P, b, F, -, run, rfl⟩ := h
  have O : OnlineOk P := by simpa [run] using F.mode
  have M := firmMirrored_holds P F
  have T := F.tallies.2 k (by cases b <;> exact hk)
  refine ⟨T.rings.2.nodup (by simp), fun t ht => ?_⟩
  have I := T.tests t ht
  have both : t.levels.val.length = t.blocks.val.length ∧ t.blocks.val.length ≤ 64 ∧ (t.lasts.val.map (·.slot.val)).Pairwise (· < ·) := by
    rcases I.rules with r | r | r | ⟨-, r⟩ <;> exact ⟨r.levels.1, r.counts.1, r.lasts.1⟩
  refine ⟨I.rules.imp (bent_testOk M) (·.imp (bent_testOk M) (·.imp (bent_testOk M) fun r => ⟨_, F.rings.1, by
    rw [bent_deg]; exact bent_testOk M r.2⟩)), ⟨both.1 ▸ I.weighed.1, by omega⟩, fun l hl => ?_, ⟨both.2.2, fun a m => ?_⟩, fun L m => (O.lines L (by cases b <;> exact m)).2.1⟩
  · simpa only [IsPlace, bent_steps, bent_step] using And.intro (I.levels l (both.1 ▸ hl)).1.1 (I.levels l (both.1 ▸ hl)).2
  · obtain ⟨a1, -, a2, -⟩ := I.lasts a m
    simpa only [IsPlace, bent_steps, bent_step] using And.intro a1.1 ⟨a1.2.2.2, a2⟩
theorem Online.opens (W : Words64) (h : Online B) : OpensOk B := by
  obtain ⟨P, b, F, -, -, rfl⟩ := h
  obtain ⟨k1, k2⟩ := Record.opensOk W F
  have e : tallies (bent P b) = tallies P := by cases b <;> rfl
  refine ⟨e ▸ k1, fun c m => ⟨(k2 c (e ▸ m)).1, fun t m' => ⟨((k2 c (e ▸ m)).2 t m').1, fun a m'' => ?_⟩⟩⟩
  obtain ⟨a1, a2, a3, a4⟩ := ((k2 c (e ▸ m)).2 t m').2 a m''
  simp only [bent_steps, bent_step]
  exact ⟨a1, a2, a3, fun u eu => (bent_isShown (firmMirrored_holds P F) (a4 u eu)).1⟩

/-! ## The places of a test -/
def placesOf (t : Test) : List ℕ := nats t.levels.val ++ t.lasts.val.map (·.place.val)
theorem Fits.level (h : Fits B k t) {q} (m : q ∈ nats t.levels.val) : ∃ c, IsPlace B q .Kept t.ring c := by
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem m
  exact ⟨_, getElem!_pos (nats t.levels.val) l hl ▸ (h.levels l (by simpa using hl)).1⟩
theorem Fits.place (h : Fits B k t) {q} (m : q ∈ placesOf t) : q < B.steps.val.length ∧ (step B q).ring = t.ring := by
  rcases List.mem_append.1 m with m | m
  · obtain ⟨_, a⟩ := h.level m; exact ⟨a.1, a.2.2.1⟩
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m; exact ⟨(h.lasts.2 a ma).1.1, (h.lasts.2 a ma).1.2.2.1⟩
theorem Fits.nodup (h : Fits B k t) : (placesOf t).Nodup := by
  refine List.nodup_append.2 ⟨List.pairwise_iff_getElem.2 fun i j hi hj lt e => ?_, List.pairwise_map.2 ?_, fun q m q' m' e => ?_⟩
  · have a := (h.levels i (by simpa using hi)).2
    have b := (h.levels j (by simpa using hj)).2
    rw [getElem!_pos (nats t.levels.val) _ hi, e] at a
    rw [getElem!_pos (nats t.levels.val) _ hj] at b
    omega
  · exact (List.pairwise_map.1 h.lasts.1).imp_of_mem fun {a b} ma mb lt e => by
      have := (h.lasts.2 a ma).2.1; have := (h.lasts.2 b mb).2.1; rw [e] at *; omega
  · obtain ⟨_, a⟩ := h.level m
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m'
    exact nomatch (e ▸ a.2.1).symm.trans (h.lasts.2 x mx).1.2.1
/-- After the commit, all places of Open of check n have their replies. -/
theorem opens_of (h : Online B) {n done} (hn : n < (tallies B).length) (hd : (tallies B)[n].commit.val ≤ done) :
    (opensBy B done).filter (·.1 = n) = (tallies B)[n].tests.val.flatMap fun t => t.lasts.val.map fun a => (n, a.place.val) := by
  have F := (h.fits (List.getElem_mem hn)).2
  have split : (tallies B).zipIdx = ((tallies B).take n).zipIdx ++ ((tallies B)[n], n) :: ((tallies B).drop (n + 1)).zipIdx (n + 1) := by
    conv_lhs => rw [← List.take_append_drop n (tallies B), List.drop_eq_getElem_cons hn, List.zipIdx_append, List.zipIdx_cons]
    simp [min_eq_left hn.le]
  have none {l : List (Tallied × ℕ)} (k : ∀ c ∈ l, c.2 ≠ n) : (l.flatMap fun c => c.1.tests.val.flatMap fun t =>
      ((t.lasts.val.map (·.place.val)).filter fun p => (step B p).round.val ≤ done).map (c.2, ·)).filter (·.1 = n) = [] := by
    simp only [List.filter_eq_nil_iff, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
    rintro _ ⟨c, m, -, -, -, -, rfl⟩; exact k c m
  rw [opensBy, split, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
    none fun c m => by have := List.snd_lt_of_mem_zipIdx m; simp at this; omega,
    none fun c m => by have := List.le_snd_of_mem_zipIdx m; omega, List.nil_append, List.append_nil, List.filter_eq_self.2 (by simp +contextual)]
  refine List.flatMap_congr fun t m => ?_
  rw [List.filter_eq_self.2 (by simpa using fun a ma => ((F t m).lasts.2 a ma).2.2.le.trans hd), List.map_map]; rfl

/-! ## Left.of -/
theorem set_other {α : Type} [Inhabited α] {l : List α} {i j : ℕ} {a : α} (h : i ≠ j) : (l.set i a)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
theorem take_loop {T : Type} (W : Words64) (l : Slice T) (f : T → Usize) (rest : Slice store.Data) (out : alloc.vec.Vec store.Data)
    (h : (l.val.map (f · |>.val)).Nodup) (hl : ∀ a ∈ l.val, (f a).val < rest.val.length) (ho : out.val.length + l.val.length < 2 ^ 60) {body}
    (hb : ∀ it r o, body (it, r, o) = do
      let (x, it') ← nextOf it
      match x with
      | none => ok (done (r, o))
      | some i => do
        let a ← Slice.index_usize l i
        let (d, back) ← Slice.index_mut_usize r (f a)
        let o' ← o.push d
        ok (cont (it', back .None, o'))) : loop body ((⟨0#usize, l.len⟩ : Span), rest, out) ⦃ (r : Slice store.Data × alloc.vec.Vec store.Data) =>
      r.1.val.length = rest.val.length ∧ r.2.val = out.val ++ l.val.map (fun a => rest.val[(f a).val]!) ∧
        ∀ q ∉ l.val.map (f · |>.val), r.1.val[q]! = rest.val[q]! ⦄ := by
  have := umax W
  refine Batch.Proof.list_loop l.val _ (fun k (r : Slice store.Data × alloc.vec.Vec store.Data) => r.1.val.length = rest.val.length ∧
    r.2.val = out.val ++ k.map (fun a => rest.val[(f a).val]!) ∧ ∀ q ∉ k.map (f · |>.val), r.1.val[q]! = rest.val[q]!) _ _ (rest, out) (by simp)
    (by simp) ?_ ?_
  · rintro i it it' ⟨r, o⟩ hi e ⟨k1, k2, k3⟩ -
    have := hl _ (List.getElem_mem hi)
    have new : (f l.val[i.val]).val ∉ (l.val.take i.val).map (f · |>.val) := by
      rw [← List.take_append_drop i.val l.val, List.drop_eq_getElem_cons hi, List.map_append] at h
      exact fun m => (List.nodup_append.1 h).2.2 _ m _ List.mem_cons_self rfl
    have := congrArg List.length k2
    simp only [List.length_append, List.length_map, List.length_take] at this k1
    simp only [hb, e, bind_tc_ok]
    step as ⟨a, ha⟩
    subst ha
    step as ⟨d, back, hd, eb⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [eb, k1], by rw [ho', k2, hd, ← getElem!_pos r.val, k3 _ new, List.map_append, List.append_assoc]; rfl,
      fun q m => ?_⟩
    simp only [List.map_append, List.mem_append, not_or, List.map_singleton, List.mem_singleton] at m
    rw [eb, Slice.set_val_eq, set_other (Ne.symm m.2), k3 q m.1]
  · rintro it it' ⟨r, o⟩ e k
    simp only [hb, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k⟩
theorem of_spec (W : Words64) (left : Left) (i : Usize) (h : (placesOf t).Nodup) (hl : ∀ q ∈ placesOf t, q < left.rest.val.length)
    (hn : (placesOf t).length < 2 ^ 50) (hi : i.val < left.ends.val.length) : firm.account.course.Left.of left t i ⦃ out left' =>
      out.val = (placesOf t).map (left.rest.val[·]!) ++ [left.ends.val[i.val]!] ∧ left'.rest.val.length = left.rest.val.length ∧
      (∀ q ∉ placesOf t, left'.rest.val[q]! = left.rest.val[q]!) ∧ left'.ends.val = left.ends.val.set i.val .None ⦄ := by
  have := umax W
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 h
  simp only [placesOf, List.forall_mem_append, List.length_append, List.length_map, nats, List.forall_mem_map] at hl hn
  simp only [firm.account.course.Left.of, firm.account.course.take_levels, firm.account.course.take_levels_loop, firm.account.course.take_lasts,
    firm.account.course.take_lasts_loop, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (take_loop W t.levels.deref id left.rest.slice _ (by rw [deref_val]; exact n1) (by rw [deref_val]; exact hl.1) (by simp; omega) fun _ _ _ => rfl) ?_
  rintro ⟨r, o⟩ ⟨a1, a2, a3⟩
  simp only [deref_val, id, show left.rest.slice.val = left.rest.val from rfl] at a1 a2 a3
  have lo : o.val.length = t.levels.val.length := by simp [a2]
  simp only [uncurry_apply_pair]
  refine spec_bind (take_loop W t.lasts.deref (·.place) r o (by simpa using n2) (by simpa [a1] using hl.2) (by simp; omega) fun _ _ _ => rfl) ?_
  rintro ⟨r', o'⟩ ⟨b1, b2, b3⟩
  simp only [deref_val] at b1 b2 b3
  have lo' : o'.val.length = t.levels.val.length + t.lasts.val.length := by simp [b2, lo]
  simp only [uncurry_apply_pair]
  refine write_in _ i hi fun back hb => ?_
  simp only [uncurry_apply_pair, core.mem.replace]
  step as ⟨z, hz⟩
  refine ⟨?_, b1.trans a1, fun q m => ?_, hb _⟩
  · rw [hz, b2, a2, getElem!_pos left.ends.val _ hi, placesOf, List.map_append, nats, List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left fun a m => a3 _ fun c => n3 _ c _ (List.mem_map_of_mem m) rfl
  · simp only [placesOf, List.mem_append, not_or] at m
    exact (b3 q m.2).trans (a3 q m.1)

end Refine.SeedEngineFirm.Proof.Sheet.Run
