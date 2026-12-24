import Refine.FrazilRobust.Proof.Coordinator.Lanes
import Refine.FrazilRobust.Proof.Coordinator.Dispute
import Refine.FrazilRobust.Proof.Coordinator.Values
/-! # The answers to List or to a step -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
/-- The list after a further step. -/
def noted (c : Course) (d : Bytes) (l : List Chosen) (sums : List ℕ) (shown : Bytes) : Course := { c with picks := c.picks ++ l, tale := { c.tale with
  steps := c.tale.steps ++ [Stride.mk d l.length c.masks], hashes := c.tale.hashes ++ l.map (·.pick.ct), numbers := c.tale.numbers ++ sums, shown } }
omit X in
theorem noted_waits (h : Stage g c c .refused) (ho : c.opened = c.tale.released) (d : Bytes) {l sums shown} (hl : c.picks.length + l.length ≤ c.positions.length)
    (pos : 0 < l.length + c.masks) (ct : ∀ x ∈ l, x.pick.ct.length = 48) (hs : Bounded c.masks Large.P sums) (h64 : shown.length = 64) :
    Waits g (noted c d l sums shown) := by
  have hc := h.ended.1; have sz := hc.sizes; have p := hc.tale.1
  obtain ⟨r1, r2, r3⟩ := h.refused rfl
  have old (k) (hk : k ≤ c.tale.steps.length) : (noted c d l sums shown).tale.maskedIn k = c.tale.maskedIn k ∧
      (noted c d l sums shown).tale.releasedIn k = c.tale.releasedIn k := by
    simp only [Tale.maskedIn, Tale.releasedIn, noted, List.take_append_of_le_length hk, and_self]
  have e1 : (noted c d l sums shown).tale.masked = c.tale.masked + l.length := by simp [Tale.masked, Tale.maskedIn, noted]
  have e2 : (noted c d l sums shown).tale.released = c.tale.released + c.masks := by simp [Tale.released, Tale.releasedIn, noted]
  have e3 : (noted c d l sums shown).bodies = c.masks := by simp [Course.bodies, noted]
  have turn : (noted c d l sums shown).tale.InTurn := fun s m => by
    rw [show (noted c d l sums shown).tale.steps = c.tale.steps ++ [_] from rfl, List.zipIdx_append, List.mem_append] at m
    rcases m with m | m
    · have := old s.2 (by have := List.snd_lt_of_mem_zipIdx m; omega)
      rw [this.1, this.2]; exact p.counts.2.1 s m
    · obtain rfl : s = (_, c.tale.steps.length) := by simpa using m
      have := old _ le_rfl
      rw [this.1, this.2]
      exact ⟨by unfold Tale.masked Tale.released at sz; dsimp only at *; omega, pos⟩
  refine ⟨⟨⟨⟨⟨⟨p.signers, p.counts.1, turn, by omega, by omega, p.counts.2.2.2.2⟩, ⟨e1 ▸ (by show _ ≤ c.tale.seats.length; omega), p.seats.2⟩,
      ⟨by rw [e1]; simp [noted]; omega, fun x m => ?_⟩, by rw [e2]; simp [noted, hs.1]; omega, fun x m => ?_⟩, fun _ => h64, p.terms⟩,
      hc.tale.2.1, by simpa [noted] using h64, hc.signers_lt⟩, hc.names, ⟨by rw [e1]; simp [noted]; omega, hc.picks.2⟩, hc.voices.1, fun v m => ?_⟩,
    by rw [e2, e3]; exact ho.trans (by omega), r1, r2, r3⟩
  · rcases List.mem_append.1 m with m | m
    · exact p.hashes.2 x m
    · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m; exact ct y my
  · exact (List.mem_append.1 m).elim (p.numbers.2 x) (hs.2 x)
  · obtain ⟨v1, v2, v3⟩ := hc.voices.2 v m
    refine ⟨v1, v2, v3.trans ?_⟩
    simp only [noted, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left', List.take_length, ne_eq, List.append_eq_nil_iff,
      List.cons_ne_nil, and_false, not_false_eq_true]
    rfl
omit X in
theorem goOn_eq (g : Group) (O : Office) (c : Course) : O.goOn g c = let sums := sumsOf c c.masks; let reply := replyOf c sums
    let shown := if c.tale.steps = [] then reply else c.tale.shown
    let count := min (if 0 < c.masks then O.schedule.ahead.val else O.schedule.width.val) (c.positions.length - c.picks.length)
    if c.opened = c.positions.length then some ((O.finish c c.positions.length).dismiss g c {}) else
    ((List.range' c.picks.length count).mapM (pickOf g O c shown)).map fun l => (l.mapM id).elim (O.dispute g c) fun l =>
      O.send (.list { noted c (stepDigest c.tale.d count (l.flatMap (challengeBytes ·.pick)) reply) l sums shown with
        tale.steps := c.tale.steps ++ [Stride.mk (stepDigest c.tale.d count (l.flatMap (challengeBytes ·.pick)) reply) count c.masks] })
        c.tale.signers 9 [nameBytes 8 c.coin ++ le 1 count ++ reply] := by
  unfold Office.goOn
  dsimp only
  split
  · rfl
  · exact bind_pure_comp ..
omit X in
theorem all_some {α : Type} (l : List (Option α)) : l.mapM id = if l.reduceOption.length = l.length then some l.reduceOption else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := List.reduceOption_length_le l
    rw [List.mapM_cons, ih]
    cases a
    · rw [if_neg (show ¬ (none :: l).reduceOption.length = _ by rw [List.reduceOption_cons_of_none, List.length_cons]; omega)]; rfl
    · by_cases c : l.reduceOption.length = l.length <;> simp [c]
theorem go_on_spec (h : St g t B R a none C O (tags c)) (ha : a < 2 ^ 53) (hr : IsCourse r c) (hc : Stage g c c .refused) (ho : c.opened = c.tale.released)
    (h0 : c.cut = 0) (n : Usize) (hn : n.val = c.masks) {z} (e : O.goOn g c = some z) : coordinator.run.Coordinator.go_on C r n ⦃ Gave g t B R z ⦄ := by
  unfold coordinator.run.Coordinator.go_on
  have G := h.ground; have f := hc.ended.1; have sz := f.sizes; have gs := G.sizes; have M := G.max; have l1 := hr.1.length_eq
  have lp : r.positions.len.val = c.positions.length := by simp [← hr.reads.positions, Desk.pairs]
  have lk : r.picks.len.val = c.picks.length := by simpa using l1
  obtain ⟨f0, -, -, -, f4⟩ := sentBy_forms (p := g.profile) (y := c.tale) le_rfl
  have es : r.story.steps.val.isEmpty = true ↔ c.tale.steps = [] := by rw [← hr.reads.tale]; simp [tale]
  rw [goOn_eq] at e
  dsimp only at e ⊢
  step with numbers_spec hr n (by omega) (fun v m => by
    rw [(f.voice m).2.2.p (by omega), if_pos (by simp [OverP]), if_pos trivial, f4]; exact f.picks.1.symm) as ⟨sums, hs⟩
  rw [hn] at hs
  have fs := hs ▸ sumsOf_fit c c.masks
  have ls : sums.val.length = c.masks := by simpa using fs.1
  step with reply_spec G.words hr (fun v m => by rw [(f.voice m).2.2.k (by omega), if_neg (by simp [OverP]), if_pos trivial, f0]) sums.deref
    (by rw [deref_val]; omega) (by rw [deref_val]; exact Large.redP_of_nats fs.2) as ⟨reply, hy⟩
  rw [deref_val, hs] at hy
  have ly := replyOf_length c (sumsOf c c.masks)
  rw [(sumsOf_fit ..).1, ← hy, bytes_length] at ly
  rw [← hy] at e
  step with opened_spec hr (by omega) as ⟨o, eo⟩
  split
  · rw [if_pos (by rw [← eo, ← lp, ‹o = _›])] at e
    cases e
    step with end_spec (E := []) (by simpa using h) (by omega) hr.ends (by omega) r.positions.len as ⟨C1, h1⟩
    step with default_spec as ⟨b, hb⟩
    exact lp ▸ dismiss_spec h1 (by omega) hr.ends f.cut_lt b hb (Nat.two_pow_pos _)
  have ne : c.opened ≠ c.positions.length := fun k => ‹¬ _› (UScalar.eq_of_val_eq (by omega))
  rw [if_neg ne, Option.map_eq_some_iff] at e
  obtain ⟨l, el, rfl⟩ := e
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun s : alloc.vec.Vec U8 => bytes s.val = if c.tale.steps = [] then bytes reply.val else c.tale.shown) (by
    split <;> rw [vec_clone, spec_ok]
    · rw [if_pos (es.1 (hb ▸ ‹_›))]
    · rw [if_neg (mt es.2 (hb ▸ ‹_›))]; exact congrArg Tale.shown hr.reads.tale) fun shown hw => ?_
  refine spec_bind (Pₘ := fun k : Usize => k.val = if 0 < c.masks then O.schedule.ahead.val else O.schedule.width.val) (by
    rw [← h.fields.schedule, ← hn]
    split <;> rename_i k <;> rw [spec_ok]
    · rw [if_pos (show 0 < n.val from k)]
    · rw [if_neg (show ¬ 0 < n.val from k)]) fun k hk => ?_
  have : r.picks.len.val ≤ r.positions.len.val := by omega
  step as ⟨left, hl⟩
  step with min_spec as ⟨count, ec⟩
  rw [hk, hl, lp, lk] at ec
  rw [← ec, ← hw] at el ⊢
  have ll : l.length = count.val := by simpa using (congrArg List.length (Desk.Proof.mapM_eq el)).symm
  step with picks_spec h hr shown.deref count (by omega) (by omega) (by rwa [deref_val]) as ⟨picks, ch, p1, p2⟩
  have l2 := p1.length_eq
  rw [all_some]
  split
  · rw [if_neg (by rename_i k'; rw [← l2, ll]; simpa [bne_iff_ne, UScalar.eq_equiv] using k')]
    exact dispute_spec h (by omega) hr hc.ended
  have l3 : l.reduceOption.length = count.val := by rename_i k'; rw [← l2]; simpa [bne_iff_ne, UScalar.eq_equiv] using k'
  rw [if_pos (l3.trans ll.symm), Option.elim_some]
  step with ((tales_holds G.words).2.2 r.story).1 as ⟨d0, hd0⟩
  step with ((Frazil.Proof.digests_holds G.words).2.2.2.2.2 d0 d0 count count ch.deref reply.deref).1 as ⟨d, hd⟩
  rw [hd0, hr.reads.tale, deref_val, deref_val, p2] at hd
  step with note_spec G.words hr f ⟨d, count, n⟩ picks p1 (by omega) sums.deref (by rw [deref_val]; omega) shown as ⟨r1, h1⟩
  simp only [Std.lift, bind_tc_ok]
  step with body_at G.words r1.coin count reply.deref (by rw [deref_val]; split at ly <;> omega) as ⟨next, e1, e2⟩
  rw [deref_val] at e1 e2
  rw [deref_val, hs, hn, ← l3] at h1
  have w := noted_waits hc ho (bytes d.val) (l := l.reduceOption) (shown := bytes shown.val) (by omega) (by
      have := h.inv.fixed.2.2.2.2.1.1
      split at ec <;> omega) (fun x m => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      rw [← show _ = l.reduceOption[i].pick.ct from ((List.forall₂_iff_get.1 p1).2 i (by omega) hi).2.2.2.1]; simp) (sumsOf_fit c c.masks) (by
      have := f.tale.2.2.1
      rw [hw]; split <;> rename_i k'
      · rw [bytes_length, ly, if_pos k', Course.masks, k']; rfl
      · rwa [if_neg k'] at this)
  have := send_spec (w := .list (noted c (bytes d.val) l.reduceOption (sumsOf c c.masks) (bytes shown.val))) h (by omega) (.List r1) r1.story.signers letter.NEXT
    (Array.make 1#usize [next]).to_slice h1 ⟨w, h1.reads.signers.symm, h0, nofun⟩ (h1.reads.signers ▸ f.signers_lt) (by simp [letter.NEXT, Answered])
    ⟨.inl (by simp [owned]), by simp [owned]; split at ly <;> omega⟩
  rw [h1.reads.signers, show letter.NEXT.val = 9 by simp [letter.NEXT],
    show owned (Array.make 1#usize [next]).to_slice.val = [nameBytes 8 c.coin ++ le 1 count.val ++ bytes reply.val] by
      simp [owned, e1, h1.reads.coin]] at this
  rw [← hd]
  simp only [noted, l3] at this ⊢
  exact this
theorem show_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 58) (hr : IsCourse r c) (hc : HasPassed g c) (i : Usize) (hi : i.val = c.opened - 1) :
    coordinator.run.Coordinator.show C r i ⦃ C' =>
      St g t B R (a + 32) β C' ((c.all.zip (c.showings c.tale.signers [])).foldl (fun N x => N.owe (2 ^ x.1) 10 x.2) O) E ⦄ := by
  unfold coordinator.run.Coordinator.show coordinator.run.Coordinator.show_loop
  have sz := hc.1.1.sizes; have lv := hr.2.1.length_eq; have gs := h.ground.sizes
  step with members_spec as ⟨all, hall⟩
  rw [hr.reads.signers] at hall
  have la : all.val.length = c.all.length := by simpa [Course.all] using congrArg List.length hall
  have ls : (c.showings c.tale.signers []).length = c.all.length := List.length_map ..
  refine over_loop (c.all.zip (c.showings c.tale.signers [])) _ (fun l C' => St g t B R (a + l.length) β C' (l.foldl (fun N x => N.owe (2 ^ x.1) 10 x.2) O) E)
    _ _ _ (by simp; omega) h ?_ ?_
  · intro j it it' C1 hj e h1
    simp only [coordinator.run.Coordinator.show_loop.body, e, bind_tc_ok, Std.lift]
    have hj' : j.val < all.val.length := by simp at hj; omega
    have jr : j.val < r.signers.val.length := by omega
    obtain ⟨l1, e1, -, e2, -⟩ := member_at hall hc.1.1.signers_lt _ hj'
    step as ⟨k, hk⟩
    step with bit_spec k (hk ▸ e2) as ⟨U, hU⟩
    step as ⟨s, hs⟩
    have ea := (rel_at hr.2.1 _ jr).says.accept
    have l32 : s.accept.val.length = 32 := by rw [← bytes_length, hs, ea]; exact (hc.2.2.2 _ (get_mem (by omega))).1
    step with body_at h.ground.words r.coin i s.accept.deref (by rw [deref_val]; omega) as ⟨b, b1, b2⟩
    rw [deref_val] at b1 b2
    rw [List.length_take] at h1
    step with owe_spec h1 (by omega) U letter.SHOW b.deref (by simp [letter.SHOW]) (by rw [deref_val]; omega) as ⟨C2, h2⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.foldl_concat, List.length_append, List.length_take, List.getElem_zip]
    rw [hU, hk, e1, deref_val, b1, show letter.SHOW.val = 10 by simp [letter.SHOW]] at h2
    simp only [Course.showings, List.getElem_map, rankIn_get, ← ea, ← hs, ← hr.reads.coin, ← hi, List.append_nil] at h2 ⊢
    exact h2
  · intro it it' C1 e h1
    simp only [coordinator.run.Coordinator.show_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.mono (by simp; omega)⟩
theorem refuse_spec (h : St g t B R a none C O (tags c)) (ha : a < 2 ^ 54) (hr : IsCourse r c) (hc : HasPassed g c) (keep : Usize) :
    coordinator.run.Coordinator.refuse C r keep ⦃
      let M := { O with score.refused := O.score.refused + 1, owed := .replicate g.profile.n.val [] }.finish c keep.val
      let x := { M with owed := O.owed }.lanes g c
      Gave g t B R ({ x.1 with owed := List.zipWith (· ++ ·) x.1.owed M.owed }, x.2) ⦄ := by
  unfold coordinator.run.Coordinator.refuse
  have sz := hc.1.1.sizes; have M := h.ground.max
  have : C.counts.refused.val + (1#u64).val ≤ U64.max := by have := h.counter C.counts.refused (by simp); simp [U64.max_eq]; omega
  step as ⟨k, hk⟩
  step with empties_spec _ clone_pair _ as ⟨v, hv⟩
  show (coordinator.run.Coordinator.end { C with owed := v, counts := { C.counts with refused := k } } r keep >>= _) ⦃ _ ⦄
  have h1 := (h.counts { C.counts with refused := k } (s := { O.score with refused := O.score.refused + 1 })
    (by rw [← h.fields.score]; simp only [scoreIn, hk]) (h.inv.score.bump (n := 1) rfl (by simp)) (by omega)).owing v (L := .replicate g.profile.n.val [])
    (by simp [partsOf, hv, h.group, partsIn]) (by simp) (Light.empty _) le_rfl
  step with end_spec (E := []) (by simpa using h1) (by omega) hr.ends (by omega) keep as ⟨C1, h2⟩
  have h3 := h2.owing C.owed h.fields.owed h.inv.holders.2.1 (h.inv.owed.mono (show a ≤ a + 1 + 33 by omega)) le_rfl
  show (coordinator.after.Coordinator.lanes { C1 with owed := C.owed } r >>= _) ⦃ _ ⦄
  step with lanes_spec h3 (by omega) hr hc as ⟨u, C2, g0⟩
  obtain ⟨g1, g2⟩ := g0
  generalize Office.lanes _ _ _ = x at g1 g2 ⊢
  have e1 := h2.fields.owed; have l1 := h2.inv.holders.2.1; have w1 := h2.inv.owed
  generalize Office.owed (Office.finish _ _ _) = L at e1 l1 w1 ⊢
  have e2 := g1.2.1.fields.owed; have l2 := g1.2.2.2.holders x.1.owed.length (by simp)
  clear h1 h2 h3
  have lz : (x.1.owed.zip L).length = g.profile.n.val := by simp [l1, l2]
  refine spec_bind (Pₘ := fun C3 => ∃ w, C3 = { C2 with owed := w } ∧ partsOf w = List.zipWith (· ++ ·) x.1.owed L) ?_ ?_
  · unfold coordinator.run.Coordinator.refuse_loop
    refine index_loop _ (fun k C3 => ∃ w, C3 = { C2 with owed := w } ∧ partsOf w = changedTo k (fun _ y => y.1 ++ y.2) (·.1) (x.1.owed.zip L)) _ _ _ _ (by simp)
      ⟨C2.owed, rfl, by rw [changedTo_zero, zip_fst (by omega)]; exact e2⟩ ?_ ?_
    · rintro j it it' _ hj e ⟨w, rfl, hw⟩
      simp only [coordinator.run.Coordinator.refuse_loop.body, e, bind_tc_ok]
      rw [h.group] at hj
      have jw : j.val < w.val.length := by have := congrArg List.length hw; simp at this; omega
      have j1 : j.val < C1.owed.val.length := by have := congrArg List.length e1; simp at this; omega
      step as ⟨y, back, hy, hb⟩
      step as ⟨z, hz⟩
      have ey : partsIn y.val = x.1.owed[j.val] := by rw [hy, map_at! hw _ jw, changedTo_at (by omega), List.getElem_zip]
      have ez : partsIn z.val = L[j.val] := hz ▸ map_at e1 _ j1
      have b1 := g2 _ (List.getElem_mem (show j.val < _ by omega)); have b2 := (w1 _ (List.getElem_mem (show j.val < _ by omega))).1
      rw [← ey, partsIn, List.length_map] at b1
      rw [← ez, partsIn, List.length_map] at b2
      step with extend_spec' (BuiltinClone _) clone_pair y z.deref (by rw [deref_val]; omega) as ⟨y1, hy1⟩
      refine ⟨_, rfl, _, rfl, ?_⟩
      rw [changedTo_succ (by omega), ← hw, hb, partsOf, alloc.vec.Vec.set_val_eq, List.map_set, hy1, List.getElem_zip, ← ey, ← ez, deref_val]
      simp [partsIn, partsOf]
    · rintro it it' _ e ⟨w, rfl, hw⟩
      simp only [coordinator.run.Coordinator.refuse_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, w, rfl, by rw [hw, changedTo_all (by rw [h.group]; omega), mapIdx_const, List.map_zip_eq_zipWith]; rfl⟩
  · rintro _ ⟨w, rfl, hw⟩
    exact (spec_ok _).2 (g1.more w hw ⟨l1, fun l m y my => ((w1 l m).2 y my).1⟩)
theorem passed_spec (h : St g t B R a none C O (tags c)) (ha : a < 2 ^ 53) (hr : IsCourse r c) (hc : Stage g c c .passed) :
    coordinator.run.Coordinator.passed C r ⦃ Gave g t B R (O.passed g c) ⦄ := by
  unfold coordinator.run.Coordinator.passed Office.passed
  have sz := hc.ended.1.sizes; have gs := h.ground.sizes; have := hc.ended.2; have M := h.ground.max
  obtain ⟨p1, p2⟩ := hc.passed rfl
  dsimp only
  step with opened_spec hr (by omega) as ⟨o, ho⟩
  have : (1#usize).val ≤ o.val := by simp; omega
  step as ⟨i, hi⟩
  have ei : i.val = c.opened - 1 := by simpa [ho] using hi
  have : i.val < r.positions.val.length := by rw [← List.length_map (f := fun x => (ident x.1, ident x.2)), show List.map _ _ = _ from hr.reads.positions]; omega
  step as ⟨x, x', hx⟩
  have ex : ident x = c.positions[c.opened - 1]!.1 := by rw [← ei, ← position_name hr this, ← hx]
  obtain ⟨k, hk, he, -⟩ := h.inv.kept (mem_tags (O := O) (show c.opened - 1 < _ by omega))
  rw [hk, Option.elim_some]
  refine spec_bind (Pₘ := fun r1 => r1 = { r with e := k.e }) (by
    unfold coordinator.run.Coordinator.sum_of
    step with attempt_spec h x (ex ▸ mem_tags (by omega)) as ⟨u, hu⟩
    rw [hu, ex, hk]
    simp [clone_vec core.clone.CloneU32 fun _ => rfl]) ?_
  rintro _ rfl
  have hr1 : IsCourse { r with e := k.e } { c with e := nats k.e.val } := Reads.course { hr.reads with e := rfl }
  have hp : HasPassed g { c with e := nats k.e.val } := ⟨⟨{ hc.ended.1 with }, hc.ended.2⟩, p1,
    ⟨by simp [he.1], fun y m => by obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m; exact he.2 z mz⟩, p2⟩
  have : C.counts.passed.val + (1#u64).val ≤ U64.max := by have := h.counter C.counts.passed (by simp); simp [U64.max_eq]; omega
  step as ⟨n, hn⟩
  have h1 := h.counts { C.counts with passed := n } (s := { O.score with passed := O.score.passed + 1 })
    (by rw [← h.fields.score]; simp only [scoreIn, hn]) (h.inv.score.bump (n := 1) rfl (by simp)) (by omega)
  rw [show tags c = tags { c with e := nats k.e.val } from rfl] at h1
  step with signed_by_spec h.ground h1.is hr1 hp as ⟨σ, hσ⟩
  rw [← hσ]
  have : i.val + (1#usize).val ≤ Usize.max := by simp; omega
  cases σ with
  | none =>
    step as ⟨j, hj⟩
    rw [show c.opened - 1 + 1 = j.val by rw [hj, ei]]
    exact refuse_spec h1 (by omega) hr1 hp j
  | some σ =>
    step with show_spec h1 (by omega) hr1 hp i ei as ⟨C1, h2⟩
    step with erase_spec h2 (by omega) hr1.ends as ⟨C2, h3⟩
    step as ⟨j, hj⟩
    step with end_spec (E := []) (by simpa using h3) (by omega) hr1.ends (show c.positions.length ≤ 16 by omega) j as ⟨C3, h4⟩
    step with signed_spec h4 (by omega) σ as ⟨l, C4, h5⟩
    rw [show c.opened - 1 + 1 = j.val by rw [hj, ei]]
    exact h5
theorem step_spec (h : St g t B R a none C O (tags c)) (ha : a < 2 ^ 52) (hr : IsCourse r c) (hc : Waits g c) (h0 : c.cut = 0) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8)))
    (hg : FitGot g (gotIn got.val)) {z} (e : O.step g c (gotIn got.val) = some z) :
    coordinator.run.Coordinator.step C r got ⦃ Gave g t B R z ⦄ := by
  unfold coordinator.run.Coordinator.step
  have G := h.ground; have sz := hc.1.sizes
  step with (show Run.read r C.group.profile got ⦃ _ ⦄ from h.group ▸ read_spec G hr hc got hg) as ⟨x, r1, hx⟩
  rw [h.group] at hx
  unfold Office.step at e
  change (match (c.all.zip c.voices).mapM (hearing g c (gotIn got.val)) with | none => _ | some voices => _) = _ at e
  rcases el : (c.all.zip c.voices).mapM (hearing g c (gotIn got.val)) with _ | l <;> rw [el] at e hx
  · obtain ⟨b, rfl, e1, e2⟩ := hx
    cases e
    have lp : r1.positions.len.val = c.positions.length := by simp [← e1.positions, Desk.pairs]
    step with end_spec (E := []) (by simpa using h) (by omega) e1 (by omega) r1.positions.len as ⟨C1, h1⟩
    exact lp ▸ dismiss_spec h1 (by omega) e1 hc.1.cut_lt b e2 (blame_lt _ _ fun j m => rising_lt hc.1.signers_lt m)
  obtain ⟨i, rfl, hi, h1⟩ := hx
  obtain ⟨f1, f2, f3, f4⟩ := heard_fit G.robust hc el
  obtain ⟨-, -, l3, l4⟩ := parts_le G.robust hc.1
  have st : Stage g { c with voices := l } { c with voices := l } .refused :=
    ⟨rfl, ⟨f1, by rw [f2, hc.2.1]; exact Nat.sub_le ..⟩, fun _ => ⟨hc.2.2.1, hc.2.2.2.1, f2 ▸ f3⟩, nofun⟩
  step with last_spec h1 as ⟨masks, bodies, m1, m2⟩
  replace m1 : masks.val = c.masks := m1
  replace m2 : bodies.val = c.bodies := m2
  simp only [Std.lift, bind_tc_ok]
  have c1 : (UScalar.cast .U64 masks).val = c.masks := by rw [Desk.Proof.cast64, m1]
  have c2 : (UScalar.cast .U64 bodies).val = c.bodies := by rw [Desk.Proof.cast64, m2]
  have := h.counter C.counts.masked (by simp); have := h.counter C.counts.bodies (by simp); have := h.counter C.counts.tested (by simp)
  have : C.counts.masked.val + (UScalar.cast .U64 masks).val ≤ U64.max := by rw [c1, U64.max_eq]; omega
  step as ⟨n1, e1⟩
  have : C.counts.bodies.val + (UScalar.cast .U64 bodies).val ≤ U64.max := by rw [c2, U64.max_eq]; omega
  step as ⟨n2, e2⟩
  dsimp only at e
  generalize hy : (if 0 < c.bodies then Course.opening g { c with voices := l } (gotIn got.val) else ({ c with voices := l }, .refused, 0)) = y at e
  refine spec_bind (Pₘ := fun w : Coordinator × Run × coordinator.run.End => outcome w.2.2 = y.2.1 ∧ IsCourse w.2.1 y.1 ∧
    (∃ k : U64, w.1 = { C with counts := { C.counts with masked := n1, bodies := n2, tested := k } } ∧ k.val = C.counts.tested.val + y.2.2) ∧
    y.2.2 ≤ 16 ∧ Stage g { c with voices := l } y.1 y.2.1 ∧ (y.2.1 = .refused → y.1.opened = c.tale.released)) ?_ ?_
  · split
    · have pos : 0 < c.bodies := m2 ▸ (show 0 < bodies.val from ‹_›)
      rw [if_pos pos] at hy
      step with opening_spec (C := { C with counts := { C.counts with masked := n1, bodies := n2 } }) G h.group (by dsimp only; omega) h1 st (f2.trans hc.2.1) pos got hg i hi
        (f4 fun k => by simp [Course.bodies, k] at pos) as ⟨u, C1, r2, k1, k2, k, k3, k4, k5, k6, k7⟩
      subst hy
      exact ⟨k1, k2, ⟨k, k3, k4⟩, k5, k6, k7⟩
    · have zero : ¬ 0 < c.bodies := m2 ▸ (show ¬ 0 < bodies.val from ‹_›)
      rw [if_neg zero] at hy
      subst hy
      exact (spec_ok _).2 ⟨rfl, h1, ⟨_, rfl, rfl⟩, by simp, st, fun _ => by rw [f2, hc.2.1]; omega⟩
  rintro ⟨_, r2, u⟩ ⟨k1, k2, ⟨k, rfl, k3⟩, k4, k5, k6⟩
  have h2 := h.counts { C.counts with masked := n1, bodies := n2, tested := k }
    (s := { O.score with masked := O.score.masked + c.masks, bodies := O.score.bodies + c.bodies, tested := O.score.tested + y.2.2 })
    (by rw [← h.fields.score]; simp only [scoreIn, e1, e2, c1, c2, k3]) (h.inv.score.bump (n := 16) rfl (by simp; omega)) (by omega)
  rw [show tags c = tags y.1 from k5.tags.symm] at h2
  have again {o} (s : Stage g { c with voices := l } y.1 o) : Stage g y.1 y.1 o := { s with same := rfl }
  dsimp only at k1 k2
  rw [← k1] at e k5 k6
  cases u <;> simp only [outcome] at e k5 k6
  · exact go_on_spec h2 (by omega) k2 (again k5) (by rw [k6 trivial, k5.tale]) (by rw [k5.same]; exact h0) masks (by rw [m1, Course.masks, Course.masks, k5.tale]) e
  · cases e; exact dispute_spec h2 (by omega) k2 k5.ended
  · cases e; exact passed_spec h2 (by omega) k2 (again k5)

end Refine.FrazilRobust.Proof.Bureau
