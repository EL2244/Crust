import Refine.FrazilLarge.Proof.Coordinator.Resume
/-! # Resume and begin -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
open Board (without)
variable [W : Fact Words64] {c : Coordinator}

omit W in
theorem zip_take {α β γ : Type} (f : α → β → γ) (a : List α) (b : List β) (m : ℕ) :
    List.zipWith f (a.take (min (min m a.length) (min m b.length))) (b.take (min (min m a.length) (min m b.length))) = List.zipWith f (a.take m) b := by
  rw [← List.take_zipWith]
  exact List.ext_getElem (by simp; omega) fun i _ _ => by simp
theorem resume_spec (h : FitDesk c) (room : Room (board c)) : Coordinator.resume c ⦃ Gave next c ((board c).resume c.group) ⦄ := by
  have big := LargeEngine.Calls.wide
  unfold Coordinator.resume Board.resume
  rw [clone_option, bind_tc_ok]
  rcases et : c.task with _ | ⟨S, μ⟩
  · rw [show (board c).task = none by simp [board, et]]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  rcases er : c.run with _ | r
  swap
  · rw [show (board c).task = some (nats S.val, bytes μ.val) by simp [board, et], show (board c).run = some (live r) by simp [board, er]]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  obtain ⟨hS, lS⟩ := h.signers et
  dsimp only at hS lS
  have sz := h.listed.seated.sizes
  have sched := h.fit.schedule
  rw [show (board c).task = some (nats S.val, bytes μ.val) by simp [board, et], show (board c).run = none by simp [board, er]]
  generalize hp : (fun x : view.Name × coordinator.Kept => decide ((board c).Serving (nats S.val) (ident x.1).1)) = p
  generalize hq : (fun x : view.Name => decide ((board c).Serving (nats S.val) (ident x).1)) = q
  have ea : (board c).attempts.filter ((board c).Serving (nats S.val) ·.1.1) = (c.attempts.val.filter p).map fun x => (ident x.1, held x.2) := by
    rw [← hp]; exact List.filter_map
  have ek : (board c).kits.filter ((board c).Serving (nats S.val) ·.1) = (c.kits.val.filter q).map ident := by rw [← hq]; exact List.filter_map
  have ec : (board c).coins.find? ((board c).Serving (nats S.val) ·.1) = (c.coins.val.filter q)[0]?.map ident := by
    rw [← List.head?_eq_getElem?, List.head?_filter, ← hq]; exact List.find?_map
  have at0 (a b d : alloc.vec.Vec Usize) : Array.index_usize (Array.make 3#usize [a, b, d]) 0#usize = ok a := by simp [Array.index_usize, Array.make]
  have at1 (a b d : alloc.vec.Vec Usize) : Array.index_usize (Array.make 3#usize [a, b, d]) 1#usize = ok b := by simp [Array.index_usize, Array.make]
  have at2 (a b d : alloc.vec.Vec Usize) : Array.index_usize (Array.make 3#usize [a, b, d]) 2#usize = ok d := by simp [Array.index_usize, Array.make]
  simp only [unpair, at0, at1, at2, bind_tc_ok, alloc.vec.Vec.is_empty, ea, ek, ec]
  refine spec_bind (first_attempts_spec h _) fun g0 h0 => spec_bind (first_names_spec h _ _ _) fun g1 h1 => ?_
  refine spec_bind (first_names_spec h _ _ _) fun g2 h2 => spec_bind (min_spec _ _) fun n hn => ?_
  simp only [deref_val, hp, hq] at h0 h1 h2
  have l0 := congrArg List.length h0
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  simp only [nats_length, List.length_take, gaps_length, UScalar.ofNatCore_val_eq] at l0 l1 l2
  have m : (board c).schedule.1 = c.schedule.1.val := rfl
  have hn : n.val = min g0.val.length g1.val.length := by simpa using hn
  generalize hP : List.zipWith (fun x y => (x.1, x.2, y)) (((c.attempts.val.filter p).map fun x => (ident x.1, held x.2)).take (board c).schedule.1)
    ((c.kits.val.filter q).map ident) = P
  have lP : P.length = n.val := by rw [← hP]; simp; omega
  have part : Part c.group.profile c.next := h.fit.parts.1
  have stop (e : n.val = 0 ∨ g2.val = []) : (do
      let b ← Profile.holds c.next S.deref
      if b then
        if g0.val.isEmpty then ok (core.result.Result.Ok (coordinator.Turn.Empty false), c)
        else ok (core.result.Result.Ok (coordinator.Turn.Empty (¬ g2.val.isEmpty)), c)
      else ok (core.result.Result.Err Abort.Order, c) : Result _) ⦃ Gave next c (if ∀ j ∈ nats S.val, j ∈ membersOf (board c).next then
        .ok (.empty (((c.attempts.val.filter p).map fun x => (ident x.1, held x.2)).take (board c).schedule.1 ≠ [] ∧
          ((c.coins.val.filter q)[0]?.map ident).isSome)) else .error .Order, board c) ⦄ := by
    refine spec_bind (Calls.Profile.holds_spec _ _ (part.seated h.listed)) fun b hb => ?_
    rw [deref_val] at hb
    have e0 : g0.val = [] ↔ ((c.attempts.val.filter p).map fun x => (ident x.1, held x.2)).take (board c).schedule.1 = [] := by
      simp only [← List.length_eq_zero_iff, List.length_take, List.length_map]; omega
    have e2 : g2.val ≠ [] ↔ ((c.coins.val.filter q)[0]?.map ident).isSome := by
      simp only [ne_eq, ← List.length_eq_zero_iff, Option.isSome_map, isSome_getElem?]; omega
    split <;> rename_i k
    · rw [if_pos (show ∀ j ∈ nats S.val, j ∈ membersOf (board c).next from hb.1 k)]
      simp only [← e2, ne_eq, ← e0]
      split <;> rename_i u <;> refine (spec_ok _).2 ⟨?_, .refl h⟩ <;> rw [List.isEmpty_iff] at u <;> simp [Matches, next, u]
    · rw [if_neg (show ¬ ∀ j ∈ nats S.val, j ∈ membersOf (board c).next from mt hb.2 k)]
      exact (spec_ok _).2 ⟨rfl, .refl h⟩
  split <;> rename_i k
  · have k : n.val = 0 := by scalar_tac
    rw [show Option.filter _ _ = none by simp [List.length_eq_zero_iff.1 (lP.trans k)]]
    exact stop (.inl k)
  have k : n.val ≠ 0 := by scalar_tac
  split <;> rename_i u
  · have u : g2.val = [] := by simpa using u
    rw [show Option.filter _ _ = none by rw [List.getElem?_eq_none (by rw [u, List.length_nil] at l2; omega)]; rfl]
    exact stop (.inr u)
  obtain ⟨j, coin, v, s1, s2, s3, s4⟩ := take_out q c.coins.val c.coins g2 h2 0#usize (by simpa [List.length_pos_iff] using u) (without_zero ..).symm
  rw [show (c.coins.val.filter q)[0]? = some coin from s3, Option.map_some, Option.filter_some,
    if_pos (by simp only [decide_eq_true_eq]; rintro rfl; exact k lP.symm)]
  simp only [s1, s2, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Calls.Profile.put_set_spec _ _ h.listed.seated) fun set hset => spec_bind (opening_spec _ coin) fun o ⟨o1, o2⟩ => ?_
  rw [deref_val] at hset
  refine spec_bind (draw_loop _ _ p q g0 g1 g2 h0 h1 n (by omega) (by omega) (by omega) o o2) ?_
  rintro ⟨a', k', x, y, u'⟩ ⟨e1, e2, e3, e4, e5, e6⟩
  have ex : x.val.map (fun x => (ident x.1, held x.2.1, ident x.2.2)) = P := by
    rw [← hP, e3, hn, l0, l1, zip_take, m, ← List.map_take, List.zipWith_map, List.map_zipWith]
  have lset := congrArg List.length hset
  have := h.listed.seated.setLength_le
  simp only [bytes_length, length_setBytes] at lset
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun L hL => ?_
  have eb : board { c with attempts := a', coins := v, kits := k' } = { board c with
      attempts := without ((board c).Serving (nats S.val) ·.1.1) P.length (board c).attempts
      coins := without ((board c).Serving (nats S.val) ·.1) 1 (board c).coins
      kits := without ((board c).Serving (nats S.val) ·.1) P.length (board c).kits } := by
    have w1 := without_map (fun x : Ident × Held => (board c).Serving (nats S.val) x.1.1) (fun x => (ident x.1, held x.2)) n.val c.attempts.val
    have w2 := without_map (fun x : Ident => (board c).Serving (nats S.val) x.1) ident 1 c.coins.val
    have w3 := without_map (fun x : Ident => (board c).Serving (nats S.val) x.1) ident n.val c.kits.val
    subst hp hq
    rw [lP]
    conv_lhs => simp only [board, e1, e2, s4]
    congr 1
    exacts [w1.symm, w2.symm, w3.symm]
  have fit : FitDesk { c with attempts := a', coins := v, kits := k' } :=
    ⟨h.fixed, eb ▸ { h.fit with attempts := fun x hx => h.fit.attempts x (mem_without _ hx) }⟩
  rw [show ({ c with attempts := a', coins := v, kits := k', task := some (S, μ), run := none } : Coordinator) =
    { c with attempts := a', coins := v, kits := k' } by rw [← et, ← er]]
  refine spec_bind (send_loop fit S (h.owed_length ▸ hS) L (by simp [hL]; omega) fun o ho => by have := room.owed o ho; omega) ?_
  rintro ⟨c1, out⟩ ⟨k1, k2, k3⟩
  dsimp only at k1 k2 k3
  have lx : x.val.length = n.val := by rw [← lP, ← ex, List.length_map]
  refine spec_bind (View.list_spec _ _ μ coin _ W.out (by simp [e4]; omega)) fun d hd => ?_
  have lists : c1.counts = c.counts := by rw [k1]
  refine spec_bind (add64 _ _ (by have := room.lists; simp [lists, board] at this ⊢; omega)) fun z hz => (spec_ok _).2 ?_
  have eL : bytes L.val = (if c.group.profile.chain then entry 0 (ident coin) [] else le 1 0) ++
      P.flatMap (fun x => nameBytes 8 x.1 ++ nameBytes 8 x.2.2) ++ setBytes c.group.profile (nats S.val) := by
    rw [hL, bytes_append, deref_val, hset, e6, o1, ← ex, List.flatMap_map]
  have ed : bytes d.val = listDigest c.group (setBytes c.group.profile (nats S.val)) (bytes μ.val) (ident coin) (P.map fun x => (x.2.1.d, x.2.2)) := by
    rw [hd, deref_val, deref_val, hset, k2.group, e4, ← ex, List.map_map, List.map_map]; rfl
  have eb' := k2.board
  rw [eb] at eb' k3
  refine ⟨by simp only [Matches, next, k3, eL]; rfl, ⟨k2.1.fixed, { k2.1.fit with run := ?_ }⟩, ?_, k2.2.2⟩
  · rintro _ ⟨⟩
    refine ⟨by rw [k1]; simp [board, et], ⟨?_, ?_, fun y hy => ?_⟩, ⟨.inl rfl, nofun⟩, ⟨rfl, rfl⟩⟩
    · rw [live_length]; show 1 ≤ x.val.length; omega
    · rw [live_length]; show x.val.length ≤ 16; omega
    · have hy : y ∈ P := ex ▸ hy
      rw [← hP, ← ea] at hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
      rw [k2.group, List.getElem_zipWith]
      exact h.fit.attempts _ (List.mem_of_mem_filter (List.mem_of_mem_take (List.getElem_mem _)))
  · show ({ board c1 with counts := { (board c1).counts with lists := z.val }, run := some ⟨ident coin, _, bytes d.val, [], [], 0, 0⟩ } : Board) = _
    rw [eb', ex, ed, hz, lists]; rfl
theorem rising_spec (p : Profile) (hp : Seated p) (S : Slice Usize) :
    coordinator.rising p S ⦃ r => (r = true ↔ Rising p.terms.n.val (nats S.val) ∧ (nats S.val).length = p.t.val) ⦄ := by
  have := hp.setLength_le
  unfold coordinator.rising
  refine spec_bind (Calls.Profile.put_set_spec p S hp) fun v hv => ?_
  have l := congrArg List.length hv
  refine spec_bind (Calls.Profile.signers_spec p _ hp (by simp at l ⊢; omega)) fun o ho => ?_
  rw [deref_val, hv] at ho
  have key : signersOf p (setBytes p (nats S.val)) = some (nats S.val) ↔ Rising p.terms.n.val (nats S.val) ∧ (nats S.val).length = p.t.val := by
    refine ⟨fun e => ⟨(signersOf_some e).2.2.2, (signersOf_some e).2.2.1⟩, fun e => ?_⟩
    simp only [signersOf, Calls.setOf_setBytes p hp e.1]
    exact if_pos (by simpa using ⟨by simpa using e.2, e.1.2⟩)
  rw [← key, ← ho]
  cases o with
  | none => simp
  | some m =>
    have inj : nats m.val = nats S.val ↔ m.val = S.val := ⟨fun e => List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) e, fun e => by rw [e]⟩
    simp only [alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq, Option.map_some, Option.some.injEq, inj]
    split <;> rename_i k
    · rw [core.cmp.listEq_lawful _ fun x y => by simp]; simp
    · simpa using fun e => k (congrArg _ e)
theorem begin_spec (h : FitDesk c) (room : Room (board c)) (S : Slice Usize) (ctx M : Slice U8) :
    Coordinator.begin c S ctx M ⦃ Gave next c ((board c).begin c.group (nats S.val) (bytes ctx.val) (bytes M.val)) ⦄ := by
  unfold Coordinator.begin Board.begin muOf
  refine spec_bind (Refine.Mldsa.mu_spec c.group.tr ctx M) fun o ⟨ho, ho'⟩ => ?_
  rw [bytes_length]
  rcases o with _ | μ
  · rw [if_neg (by simpa using mt ho.2)]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  rw [if_pos (ho.1 rfl), show Fips204.real.h (bytes c.group.tr.val ++ (le 1 0 ++ le 1 ctx.val.length ++ bytes ctx.val ++ bytes M.val)) 64 =
    bytes μ.val from (ho' μ rfl).symm]
  refine spec_bind (rising_spec _ h.listed.seated S) fun b hb => ?_
  dsimp only
  split <;> rename_i k
  swap
  · rw [if_neg (mt hb.2 k)]; exact (spec_ok _).2 ⟨rfl, .refl h⟩
  rw [if_pos (hb.1 k)]
  refine spec_bind (abandon_spec h room) fun c1 h1 => ?_
  rw [LargeEngine.Calls.to_vec core.clone.CloneUsize fun _ => rfl, bind_tc_ok, ← h1.1.board, ← h1.1.group]
  have f1 := h1.1.1
  have fit : FitDesk { c1 with task := some (⟨S⟩, μ) } := ⟨f1.fixed, { f1.fit with
    task := by rintro _ ⟨⟩; exact h1.1.group ▸ hb.1 k
    run := fun f hf => ⟨rfl, (f1.fit.run f hf).2⟩ }⟩
  exact spec_mono (resume_spec fit { h1.room with }) fun r hr => Gave.after (c' := { c1 with task := some (⟨S⟩, μ) }) ⟨fit, rfl, h1.1.2.2⟩ hr

end Refine.FrazilLarge.Desk
