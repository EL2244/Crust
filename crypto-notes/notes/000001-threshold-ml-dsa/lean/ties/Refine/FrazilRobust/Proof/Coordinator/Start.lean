import Refine.FrazilRobust.Proof.Coordinator.Send
import Refine.FrazilRobust.Proof.Coordinator.StartParts
/-! # The start of a list -/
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
theorem pick_facts (g : Group) (O : Office) (U : ℕ) (h : g.profile.t.val ≤ card U) : card (O.pick g U) = g.profile.t.val := by
  have n : (rising (U &&& O.choice.signers.val) ++ rising (U.ldiff O.choice.signers.val)).Nodup :=
    List.nodup_append.2 ⟨rising_nodup _, rising_nodup _, fun x m y m' e => by subst e; simp_all [mem_rising]⟩
  have p : (rising (U &&& O.choice.signers.val) ++ rising (U.ldiff O.choice.signers.val)).Perm (rising U) :=
    (List.perm_ext_iff_of_nodup n (rising_nodup U)).2 fun x => by by_cases c : O.choice.signers.val.testBit x <;> simp [mem_rising, c]
  rw [Office.pick, card_setOf (n.sublist (List.take_sublist ..)) fun j m => (mem_rising.1 (p.mem_iff.1 (List.mem_of_mem_take m))).1,
    List.length_take, p.length_eq]
  exact min_eq_left h
theorem pick_spec (h : St g t B R a β C O E) (U : U32) : Coordinator.pick C U ⦃ r => r.val = O.pick g U.val ⦄ := by
  unfold Coordinator.pick Coordinator.pick_loop Office.pick
  have M := h.ground.max
  simp only [Std.lift, bind_tc_ok]
  step with members_spec _ as ⟨x, hx⟩
  step with members_spec _ as ⟨y, hy⟩
  rw [and_not] at hy
  rw [UScalar.val_and] at hx
  have := congrArg List.length hx; have := congrArg List.length hy
  have := rising_le (U.val &&& C.choice.signers.val); have := rising_le (U.val.ldiff C.choice.signers.val)
  step with extend_spec' core.clone.CloneUsize (fun _ => rfl) x y.deref (by simp at *; omega) as ⟨z, hz⟩
  step with min_spec _ _ as ⟨n, hn⟩
  rw [← h.fields.choice, ← hx, ← hy, ← h.group, ← nats_append, ← deref_val y, ← hz]
  have hb : ∀ j ∈ z.val, j.val < 32 := fun j m => by
    have : j.val ∈ nats z.val := List.mem_map_of_mem m
    rw [hz, nats_append, deref_val, hx, hy, List.mem_append, mem_rising, mem_rising] at this
    tauto
  refine index_loop _ (fun k (o : U32) => o.val = setOf ((nats z.val).take k)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e k
    simp only [Coordinator.pick_loop.body, e, bind_tc_ok]
    have : i.val < z.val.length := by simp at hn; omega
    step as ⟨j, hj⟩
    step with bit_spec j (hb j (hj ▸ List.getElem_mem _)) as ⟨b, eb⟩
    simp only [Std.lift, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [UScalar.val_or, k, eb, take_step _ (by simpa), setOf_concat, hj]; simp [nats]⟩
  · intro it it' o e k
    simp only [Coordinator.pick_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [k, hn, ← List.take_take, List.take_of_length_le (l := nats z.val) (by simp)]⟩
theorem usable_spec (h : St g t B R a β C O E) (kind : Usize) (hk : kind.val < 3) (S : U32) :
    Coordinator.usable C kind S ⦃ r => r.val.map ident = O.usable kind.val S.val ⦄ := by
  unfold Coordinator.usable Coordinator.usable_loop Office.usable
  obtain ⟨v, ev, hv, -⟩ := spec_imp_exists (free_spec h kind hk)
  have := v.property
  rw [ev, bind_tc_ok, ← hv]
  refine over_loop v.val _ (fun k (o : alloc.vec.Vec Name) => o.val.map ident = (k.map ident).filter (fun x => S.val &&& O.left x = S.val) ∧
    o.val.length ≤ k.length) _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ⟨k, n⟩
    simp only [Coordinator.usable_loop.body, e, ev, bind_tc_ok, Std.lift]
    rw [List.length_take] at n
    step as ⟨x, hx⟩
    step with left_spec h x as ⟨l, hl⟩
    have c : (S &&& ~~~l) = 0#u32 ↔ S.val &&& O.left (ident x) = S.val := by rw [UScalar.eq_equiv, and_not, ← hl]; exact ldiff_zero
    rw [← hx, List.map_append, List.filter_append, ← k, List.map_singleton]
    split
    · step as ⟨x', hx'⟩
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [List.filter_cons_of_pos (by simpa using c.1 ‹_›), hw, hx', ← hx]; simp, by simp [hw]; omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa using mt c.2 ‹_›)]; simp, by simp; omega⟩
  · intro it it' o e k
    simp only [Coordinator.usable_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k.1⟩
theorem start_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (μ : Digest) (S : U32) (hS : card S.val = g.profile.t.val) :
    coordinator.run.Coordinator.start C μ S ⦃ x C' => match x, O.start g (bytes μ.val) S.val with
      | none, none => C' = C
      | some x, some y => IsCourse x.1 y.2.1 ∧ bytes x.2.val = y.2.2 ∧ y.2.2.length < 2 ^ 10 ∧ St g t B R (a + 1) β C' y.1 (tags y.2.1 ++ E) ∧
          (Waits g y.2.1 ∧ y.2.1.tale.steps = [] ∧ y.2.1.cut = 0) ∧ y.2.1.tale.signers = S.val
      | _, _ => False ⦄ := by
  unfold coordinator.run.Coordinator.start
  have W := h.ground.words; have M := h.ground.max
  step with usable_spec h 0#usize (by simp) S as ⟨u0, h0⟩
  step with usable_spec h 1#usize (by simp) S as ⟨u1, h1⟩
  step with usable_spec h 2#usize (by simp) S as ⟨u2, h2⟩
  step with min_spec _ _ as ⟨i, hi⟩
  step with min_spec _ _ as ⟨n, hn⟩
  replace h0 : _ = O.usable 0 S.val := h0
  replace h1 : _ = O.usable 1 S.val := h1
  replace h2 : _ = O.usable 2 S.val := h2
  have en : n.val = startCount O S.val := by simp [hn, hi, startCount, ← h0, ← h1, h.fields.schedule]
  have sc := h.inv.fixed.2.2.2.2.1.2.2.2.2.2
  have le : n.val ≤ 16 ∧ n.val ≤ u0.val.length ∧ n.val ≤ u1.val.length := by rw [← h.fields.schedule] at sc; simp at hn hi; omega
  rw [start_eq, ← h.fields.schedule, ← en]
  split
  · rw [if_pos (by scalar_tac)]; simp
  rw [if_neg (by scalar_tac)]
  have least : O.schedule.least.val ≤ startCount O S.val := by rw [← h.fields.schedule]; scalar_tac
  step as ⟨b, hb⟩
  split
  · rw [← h2, List.isEmpty_iff.1 (hb.symm.trans ‹_›)]; simp
  have : 0 < u2.val.length := List.length_pos_iff.2 fun c => ‹¬ _› (hb.trans (List.isEmpty_iff.2 c))
  step as ⟨coin, hc⟩
  have head : (O.usable 2 S.val).head? = some (ident coin) := by rw [← h2, hc, List.head?_eq_getElem?]; simp [this]
  step with pairs_spec u0.deref u1.deref n (by simpa using le.2.1) (by simpa using le.2.2) as ⟨p, hp⟩
  rw [deref_val, deref_val, h0, h1, en, ← startSeats] at hp
  have lp : p.val.length = n.val := by simpa [Desk.pairs, seats_length, en] using congrArg List.length hp
  have mc := List.mem_of_mem_head? head
  obtain ⟨-, s, es, -⟩ := h.inv.usable (by omega) mc
  obtain ⟨y, ey, hy⟩ := h.inv.enters _ (fun x => mem_seats) (h.inv.entered mc es)
  refine spec_bind (story_spec h S coin p.deref (by simp; omega) mc (by rw [deref_val, hp]; exact fun x => mem_seats) es) ?_
  rintro _ ⟨⟨st, d⟩, rfl, hst⟩
  rw [deref_val, hp, ey, Option.some.injEq] at hst
  subst hst
  rw [zero_add, seats_length] at hy
  have fin := h.inv.started hS (μ := bytes μ.val) (by simp) least head hy
  simp only [head, es, ey, Option.bind_some, Option.map_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, uncurry_apply_pair]
  obtain ⟨f0, f1, f2, ef⟩ := List.length_eq_three.1 C.free.property
  step as ⟨v0, e0⟩
  step with vecTo_spec u0 n le.2.1 as ⟨s0, k0⟩
  step with without_spec _ _ as ⟨w0, q0⟩
  step; step as ⟨_, b0, r0, t0⟩
  step as ⟨a1, ea1⟩
  step as ⟨v1, e1⟩
  step with vecTo_spec u1 n le.2.2 as ⟨s1, k1⟩
  step with without_spec _ _ as ⟨w1, q1⟩
  step; step as ⟨_, b1, r1, t1⟩
  step as ⟨a3, ea3⟩
  step as ⟨v2, e2⟩
  step with vecTo_spec u2 1#usize this as ⟨s2, k2⟩
  step with without_spec _ _ as ⟨w2, q2⟩
  step; step as ⟨_, b2, r2, t2⟩
  step as ⟨a5, ea5⟩
  have ld : d.val.length = startCount O S.val := by simpa using hy.seats.2.1
  step with (Frazil.Proof.digests_holds W).2.2.2.1 C.group S μ coin d.deref (by simp; omega) as ⟨first, hf⟩
  step with Desk.Proof.list_entry_spec W C.group.profile S coin p.deref (by simp; omega) as ⟨entry, he⟩
  step with silent_spec W _ as ⟨v, hv⟩
  have := h.inv.score.plain _ List.mem_cons_self
  have el : C.counts.lists.val = O.score.lists := congrArg Score.lists h.fields.score
  step with count_up C.counts.lists (by omega) as ⟨c, hc'⟩
  rw [deref_val, hp, h.group, Desk.sent] at he
  have : 1 ≤ entry.val.length := by rw [← bytes_length, he]; simp [Desk.listEntry]
  step with vecFrom_spec entry 1#usize this as ⟨z, hz⟩
  step as ⟨z', hz'⟩
  rw [deref_val, h.group] at hf
  rw [h.group] at hv
  refine ⟨Reads.course ⟨?_, rfl, rfl, hp, rfl, .nil, hv, rfl, rfl, rfl, rfl⟩, ?_, fin.1, h.move { h.fields with free := ?_, score := ?_ } fin.2.1, by simpa only [and_assoc] using fin.2.2⟩
  · simp only [begun, ← hf]; rfl
  · rw [hz', hz, bytes_drop, he]; simp [begun]
  · have x1 : a1.val = [w0, f1, f2] := by simp [ea1, t0, ef]
    have x3 : a3.val = [w0, w1, f2] := by simp [ea3, t1, x1]
    have x5 : a5.val = [w0, w1, w2] := by simp [ea5, t2, x3]
    simp only [ef, x1, x3, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2
    rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem ‹0 < u2.val.length›, ← hc] at k2
    simp only [begun, seats_fst, seats_snd, ← h.fields.free, ← h0, ← h1, ← en, freeOf, x5, ef, List.map_cons, List.map_nil, q0, q1, q2, k0, k1, k2,
      deref_val, e0, e1, e2, List.map_take]
    rfl
  · simp only [begun, ← h.fields.score, scoreIn, hc']
/-- What the search for a list has found. -/
def Found (g : Group) (t : Terms) (B : Board) (R : Roster) (a : ℕ) (C : Coordinator) :
    Option (Office × Course × Bytes) → Option (Run × alloc.vec.Vec U8) → Coordinator → Prop
  | none, none, C' => C' = C
  | some y, some x, C' => IsCourse x.1 y.2.1 ∧ bytes x.2.val = y.2.2 ∧ y.2.2.length < 2 ^ 10 ∧ St g t B R (a + 1) none C' y.1 (tags y.2.1 ++ []) ∧
      Waits g y.2.1 ∧ y.2.1.tale.steps = [] ∧ y.2.1.cut = 0
  | _, _, _ => False
theorem list_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 58) (μ : Digest) :
    coordinator.run.Coordinator.list C μ ⦃ Gave g t B R (O.list g (bytes μ.val)) ⦄ := by
  unfold coordinator.run.Coordinator.list coordinator.run.Coordinator.list_loop Office.list
  have M := h.ground.max
  obtain ⟨v, ev, hv, lv⟩ := spec_imp_exists (free_spec h 0#usize (by simp))
  replace hv : _ = O.free[0]! := hv
  rw [ev, bind_tc_ok, ← hv]
  set F := fun x => if card (O.left x) < g.profile.t.val then none else O.start g (bytes μ.val) (O.pick g (O.left x)) with hF
  refine spec_bind (Pₘ := fun y => Found g t B R a C ((v.val.map ident).findSome? F) y.2 y.1) ?_ ?_
  · refine over_loop v.val _ (fun k (y : Coordinator × alloc.vec.Vec U32 × _) => Found g t B R a C ((k.map ident).findSome? F) y.2.2 y.1 ∧
      y.2.1.val.length ≤ k.length ∧ (y.2.2 = none → ∀ U ∈ y.2.1.val, O.start g (bytes μ.val) (O.pick g U.val) = none)) _ _ _ (by simp)
      ⟨rfl, by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨C1, tried, found⟩ hi e ⟨k, n, old⟩
      simp only [coordinator.run.Coordinator.list_loop.body, e, bind_tc_ok]
      dsimp only at k n old
      rw [List.length_take] at n
      rw [List.map_append, List.findSome?_append, List.length_append]
      rcases found with _ | x <;> rcases e' : ((v.val.take i.val).map ident).findSome? F with _ | y <;> rw [e'] at k <;> simp only [Found] at k
      swap; · exact (spec_ok _).2 ⟨_, rfl, k, by simp; omega, nofun⟩
      subst k
      simp only [core.option.Option.is_none, Option.isNone_none, if_true, coordinator.run.Coordinator.try_at, ev, bind_tc_ok, bind_assoc, Std.lift,
        Option.none_or, List.map_singleton, List.findSome?_singleton]
      step as ⟨x, hx⟩
      step with left_spec h x as ⟨U, hU⟩
      step with has_set_spec _ U as ⟨b, hb⟩
      rw [← hx, hF]
      simp only [← hU]
      split
      · have := old rfl U (by simpa using hb.1 ‹_›)
        simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, by simp [this, Found], by simp; omega, old⟩
      step with ones_spec U as ⟨c, hc, _⟩
      split
      · simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, by rw [if_pos (by rw [← h.group]; scalar_tac)]; simp [Found], by simp; omega, old⟩
      have ge : g.profile.t.val ≤ card U.val := by rw [← h.group]; scalar_tac
      rw [if_neg (not_lt.2 ge)]
      simp only [bind_assoc]
      step with alloc.vec.Vec.push_spec tried U (by simp at n; omega) as ⟨tried', ht⟩
      step with pick_spec h U as ⟨S, hS⟩
      refine spec_bind (start_spec h (by omega) μ S (hS ▸ pick_facts g O _ ge)) ?_
      rintro ⟨o, C2⟩ k
      simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]
      rw [← hS]
      refine ⟨_, rfl, by revert k; cases o <;> cases O.start g (bytes μ.val) S.val <;> simp +contextual [Found], by simp [ht] at n ⊢; omega, ?_⟩
      rintro rfl U' m
      rcases List.mem_append.1 (ht ▸ m) with m | m
      · exact old rfl U' m
      · rw [List.mem_singleton.1 m, ← hS]
        revert k; cases O.start g (bytes μ.val) S.val <;> simp
    · rintro it it' ⟨C1, tried, found⟩ e k
      simp only [coordinator.run.Coordinator.list_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, k.1⟩
  rintro ⟨C1, _ | ⟨x, b⟩⟩ k <;> rcases e' : (v.val.map ident).findSome? F with _ | y <;> rw [e'] at k <;> simp only [Found] at k
  · subst k
    exact (spec_ok _).2 ⟨rfl, h.is, h.roster, h.inv.fit (.inl rfl)⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  simp only [Std.lift, bind_tc_ok, Option.elim_some]
  have s := k1.reads.signers
  have := send_spec (w := .list y.2.1) (by simpa [listedIn] using k4) (by omega) (.List x) x.story.signers letter.LIST
    (Array.make 1#usize [b]).to_slice k1 ⟨k5.1, s.symm, k5.2.2, by simp⟩ (s ▸ k5.1.1.signers_lt) (by simp [letter.LIST, Answered])
    ⟨.inl (by simp [owned]), by simp [owned, k2]; omega⟩
  simpa [s, letter.LIST, owned, k2] using this

end Refine.FrazilRobust.Proof.Bureau
