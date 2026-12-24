import Refine.Yedoma.Proof.Coordinator.Batches
/-! # The start of a run follows its step -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)
variable [Engine] {x y : coordinator.Coordinator} {c : Yedoma.Coordinator}

omit [Engine] in
theorem copies_spec (v : alloc.vec.Vec U8) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v n ⦃ r => owned r.val = .replicate n.val (bytes v.val) ⦄ := by
  obtain ⟨w, e, hw⟩ := spec_imp_exists (vec_clone (I := core.clone.CloneU8) (fun _ => rfl) v)
  subst hw
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) w n e as ⟨r, hr⟩
  simp [owned, hr]

omit [Engine] in
theorem bool_spec (b : Bool) : (lift (UScalar.cast_fromBool .Usize b) : Result _) ⦃ i => i.val = b.toNat ⦄ := by
  step as ⟨i, hi⟩
  cases b <;> simp_all
omit [Engine] in
theorem close_byte : (lift (Std.Array.to_slice (Array.make 1#usize [party.CLOSE] : Array U8 1#usize)) : Result _) ⦃ s =>
    bytes (alloc.slice.Slice.into_vec s).val = [2] ⦄ := by
  step as ⟨s, hs⟩
  subst hs
  simp [alloc.slice.Slice.into_vec, party.CLOSE, bytes]; decide
omit [Engine] in
theorem cast64 (n : Usize) : (lift (UScalar.cast .U64 n) : Result _) ⦃ k => k.val = n.val ⦄ := by
  step as ⟨k, hk⟩; subst hk; simp
omit [Engine] in
theorem cast32 (n : U32) : (lift (UScalar.cast .Usize n) : Result _) ⦃ k => k.val = n.val ⦄ := by
  step as ⟨k, hk⟩; subst hk; simp
omit [Engine] in
theorem names_spec (v : alloc.vec.Vec items.Name) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice items.Name) v { start := n } ⦃ s => s.val = v.val.drop n.val ⦄ := by
  step*
omit [Engine] in
theorem names_vec (s : Slice items.Name) : alloc.slice.Slice.to_vec items.Name.Insts.CoreCloneClone s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec items.Name.Insts.CoreCloneClone s fun _ _ => rfl)
  simp [e]

theorem closed_fit (fault : Bool) (hs : c.books.Sound c.p) (hsm : c.books.Small)
    (ht : ∀ l ∈ c.live, l.request.attempts.length ≤ 16 ∧ l.request.gates.length ≤ 2 ∧ l.kept.length ≤ 16) :
    (c.close fault).p = c.p ∧ (c.close fault).books.Sound (c.close fault).p ∧ Loose (c.close fault).books := by
  unfold Coordinator.close
  cases hl : c.live with
  | none => exact ⟨rfl, hs, loose_of_small hsm⟩
  | some l => exact ⟨rfl, (close_keeps hs).1, close_loose hsm (ht l hl).1 (ht l hl).2.1 (ht l hl).2.2⟩

theorem start_follows (hw : Words64) (h : IsCoordinator x c) (hp : c.p.Valid) (hs : c.books.Sound c.p) (hl : Loose c.books) (closes : Bool) :
    Follows (x.start closes) (Coordinator.start closes c) (Matches (Turn.of · = ·)) IsCoordinator := by
  rintro r t e
  unfold coordinator.Coordinator.start
  have hb := h.books
  have em : c.books.message = x.message := by simp [← hb, Books.of]
  have el := h.live
  cases hm : x.message with
  | none => rw [start_idle (.inl (em.trans hm))] at e; obtain ⟨rfl, rfl⟩ := e; exact spec_of_eq rfl ⟨rfl, h⟩
  | some m =>
  cases hv : x.live with
  | some l => rw [start_idle (.inr (by simp [← el, hv]))] at e; obtain ⟨rfl, rfl⟩ := e; exact spec_of_eq rfl ⟨rfl, h⟩
  | none =>
  rw [start_on (em.trans hm) (by simp [← el, hv])] at e
  obtain ⟨mu, msg⟩ := m
  have hy : IsCoordinator { x with ended := none } { c with books.ended := none } :=
    ⟨h.key, h.fixed, by simp [← hb, Books.of], h.work, h.live⟩
  have hBs : Books.Sound c.p { c.books with ended := none } := ⟨hs.sets, hs.numbers, hs.parts, hs.ready, nofun⟩
  have hBl : Loose { c.books with ended := none } := hl
  rw [show c.books.gated = Books.gated { c.books with ended := none } from rfl] at e
  have l1 : x.ready.val.length = (Books.ready { c.books with ended := none }).length := by simp [← hb, Books.of]
  have l2 : x.gates.val.length = (Books.gates { c.books with ended := none }).length := by simp [← hb, Books.of]
  have l3 : x.at_once.val = Books.atOnce { c.books with ended := none } := by simp [← hb, Books.of]
  generalize ({ c.books with ended := none } : Books) = B at e hy hBs hBl l1 l2 l3
  have hwant : (if x.at_once = 0#usize then ok 1#usize else coordinator.lesser x.at_once profile.MOST_AT_ONCE) ⦃ k =>
      k.val = min (max B.atOnce 1) 16 ⦄ := by
    clear e
    split
    · exact spec_of_eq rfl (by scalar_tac)
    · exact spec_mono (lesser_spec _ _) fun k hk => by simp only [profile.MOST_AT_ONCE] at hk; scalar_tac
  dsimp only
  step with hwant as ⟨k, hk⟩
  step as ⟨n, hn⟩
  step as ⟨i, hi⟩
  step as ⟨g, hg⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hn hi
  have hn' : n.val = B.wanted := by simp only [Books.wanted]; omega
  have hg' : g.val = B.gated := by simp only [Books.gated]; omega
  have ht : x.group.profile.t.val = c.p.t := by rw [← prof_eq h]; rfl
  have sz := hp.sizes
  have big := max64 hw
  rw [hm, hv] at hy
  refine ite_spec (fun h0 => ?_) fun h0 => ?_
  · rw [if_pos (by rw [← hg', h0]; rfl)] at e
    obtain ⟨rfl, rfl⟩ := e
    step with close_byte as ⟨s, hs⟩
    step with bool_spec as ⟨j0, hj0⟩
    step with Usize.mul_spec (x := j0) (y := x.group.profile.t) (by rw [hj0, ht]; cases closes <;> simp <;> omega) as ⟨j, hj⟩
    step with copies_spec as ⟨v, hv⟩
    exact ⟨by simp only [Matches, Turn.of, hv, hs, hj, ht, hj0], hy⟩
  rw [if_neg fun k : B.gated = 0 => h0 (UScalar.eq_of_val_eq (hg'.trans k))] at e
  simp only [Coordinator.launch, get_bind, reply_bind] at e
  obtain ⟨o, ho, e⟩ := e
  have hgl : B.gated ≤ B.gates.length := by simp only [Books.gated]; omega
  step with Usize.sub_spec (x := alloc.vec.Vec.len x.gates) (y := g) (by simp; omega) as ⟨left, hleft⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hleft
  step with next_spec _ n (by rw [hy.books]; exact hn') as ⟨att, facts, kept, y, q1, q2, q3, hy'⟩
  have hy' := holds_of hy hy'
  rw [hy.books] at q1 q2 q3 hy'
  dsimp only at q1 q2 q3 hy'
  have ey : Profile.of y.group.profile = c.p := by have := prof_eq hy'; exact this
  have eg : y.gates.val.map Name.of = B.gates := congrArg Books.gates hy'.books
  have lg : y.gates.val.length = B.gates.length := by simp [← eg]
  obtain ⟨-, -, -, k1, k2, k3⟩ := taken_keeps hBs
  step with names_spec y.gates left (by omega) as ⟨s, hs'⟩
  step with names_vec as ⟨named, hnamed⟩
  step as ⟨v, hv'⟩
  have o1 : x.online = B.online := congrArg Books.online hy.books
  have o2 : x.approvers = B.approvers := congrArg Books.approvers hy.books
  have o3 : x.approved = B.approved := congrArg Books.approved hy.books
  have hr : Request.of ⟨x.online, x.approvers, mu, msg, x.approved, att, named⟩ = B.request (mu, msg) := by
    simp only [Request.of, Books.request, o1, o2, o3, q1, hnamed, hs', List.map_drop, eg, hleft, l2, hg']
  have hz : IsCoordinator { y with gates := v } { c with books := B.taken } := by
    refine ⟨hy'.key, hy'.fixed, ?_, hy'.work, hy'.live⟩
    have := hy'.books
    simp only [Books.of, Books.taken, Books.mk.injEq, hv', List.map_take, eg, hleft, l2, hg'] at this ⊢
    tauto
  have la : att.val.length = B.wanted := by rw [← k1]; simpa using congrArg List.length q1
  have lf : facts.val.length = B.wanted := by rw [← k1]; simpa using congrArg List.length q2
  have ln : named.val.length = B.gated := by rw [← k3 (mu, msg), ← hr]; simp [Request.of]
  have hon : card x.online = c.p.t := by rw [o1]; exact hBs.sets.2.2.1
  have := (scriptFollows hw).1 y.group y.terms ⟨x.online, x.approvers, mu, msg, x.approved, att, named⟩ facts.deref y.limits
    (by rw [ey]; exact hp) (by dsimp only; omega) (by rw [deref_val]; omega) o (by
      rw [ey, hy'.fixed.1, hy'.fixed.2.2, deref_val, q2, ← ho, ← hr]; simp [Request.of])
  step with this as ⟨r1, hr1⟩
  rcases matches_cases hr1 with ⟨⟨s1, P⟩, ⟨s2, P'⟩, rfl, rfl, h1, rfl⟩ | ⟨a, rfl, rfl⟩
  · simp only [branch_ok, bind_tc_ok]
    simp only [reply_bind, set_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨relay, hrel, rfl, rfl⟩ := e
    have hgl' : B.gated ≤ 2 := by simp only [Books.gated]; omega
    have req := (onRequests hw).2.1 ⟨x.online, x.approvers, mu, msg, x.approved, att, named⟩ (by simp only [lanes]; omega) (by simp only [lanes]; omega)
    step with req.2 as ⟨nm, hnm⟩
    step with req.1 as ⟨out, hout⟩
    have kid : y.group.kid = c.group.kid := by rw [← hy'.key.1.2]; rfl
    rw [hr, kid, hy'.fixed.2.1] at hnm
    rw [← hnm, tagOf_bytes, Pass.open, returns_eq_some] at hrel
    have hrel' : yedoma.seed_engine.relay.Relay.open P nm = ok relay := hrel
    rw [hrel', bind_tc_ok]
    have c1 : y.counts.runs.val = B.counts.runs := congrArg (·.counts.runs) hy'.books
    have c2 : y.counts.started.val = B.counts.started := congrArg (·.counts.started) hy'.books
    have b1 := hBl.2 B.counts.runs (by simp)
    have b2 := hBl.2 B.counts.started (by simp)
    step with U64.add_spec (x := y.counts.runs) (y := 1#u64) (by simp [U64.max_eq]; omega) as ⟨i4, hi4⟩
    step with cast64 as ⟨i5, hi5⟩
    step with U64.add_spec (x := y.counts.started) (y := i5) (by simp [U64.max_eq]; omega) as ⟨i6, hi6⟩
    step with count_ones_spec as ⟨i7, hi7⟩
    step with cast32 as ⟨i8, hi8⟩
    step with copies_spec as ⟨v1, hv1⟩
    refine ⟨by simp only [Matches, Turn.of, hv1, hi8, hi7, hout, ← hr]; rfl, hz.key, hz.fixed, ?_, hz.work, ?_⟩
    · have ec : Used.of y.counts = B.counts := congrArg Books.counts hy'.books
      have eb := hz.books
      dsimp only at eb ⊢
      rw [← eb, ← ec, ← hn', ← hi5]
      simp only [Books.of, Used.of, hi4, hi6]
    · have : y.group.profile.approval = c.p.approval := by rw [← ey]; rfl
      simp only [Option.map_some, Live.of, hr, q3, ← hnm, tagOf_bytes, this, ← show Sign.Script.of s1 = s2 from h1]
      rw [← hr]; rfl
  · simp only [branch_err, bind_tc_ok, residual_err]
    obtain ⟨rfl, rfl⟩ := e
    exact spec_of_eq rfl ⟨rfl, hz⟩

theorem begin_follows (hw : Words64) (h : IsCoordinator x c) (ht : c.Tidy) (ctx message : Slice U8) :
    Follows (x.begin ctx message) (Coordinator.begin (bytes ctx.val) (bytes message.val) c) (Matches (Turn.of · = ·)) IsCoordinator := by
  rintro r t e
  obtain ⟨hp, hs, hsm⟩ := ht.books
  unfold coordinator.Coordinator.begin
  simp only [Coordinator.begin, get_bind] at e
  step with ((onRequests hw).2.2.2.2 _ _ h.key.1 ctx message).1 as ⟨o, ho⟩
  rw [← ho] at e
  cases o with
  | none => obtain ⟨rfl, rfl⟩ := e; exact spec_of_eq rfl ⟨rfl, h⟩
  | some m =>
    simp only [set_bind] at e
    have ht' : ∀ l ∈ c.live, l.request.attempts.length ≤ 16 ∧ l.request.gates.length ≤ 2 ∧ l.kept.length ≤ 16 :=
      fun l hl => ⟨(ht.live l hl).1, (ht.live l hl).2.1, (ht.live l hl).2.2.1⟩
    step with close_follows hw h true (loose_of_small hsm) ht' as ⟨y, hy⟩
    obtain ⟨k1, k2, k3⟩ := closed_fit true hs hsm ht'
    rw [← live_some h] at e
    refine start_follows hw (x := { y with message := some m, approved := none }) ?_ ?_ ?_ ?_ _ r t e
    exacts [⟨hy.key, hy.fixed, by simp [← hy.books, Books.of], hy.work, hy.live⟩, k1 ▸ hp,
      ⟨k2.sets, k2.numbers, k2.parts, k2.ready, k2.ended⟩, k3]

end Refine.Yedoma.Proof.Coordinator
