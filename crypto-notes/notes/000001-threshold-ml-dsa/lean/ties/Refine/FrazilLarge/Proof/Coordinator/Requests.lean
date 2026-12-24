import Refine.FrazilLarge.Proof.Coordinator.Batches
/-! # Requests, rounds of a batch and Commit -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open large_engine.keys (Request)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang)

variable {c : Coordinator}
theorem ok_then {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem err_then {α β : Type} (e : Abort) (f : α → Except Abort β) : (Except.error e >>= f) = .error e := rfl
alias tryBranch := core.result.Result.Insts.CoreOpsTry.branch.eq_def
alias tryBack := core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual.eq_def
abbrev reading (x : view.Name × coordinator.Kept) : Ident × Held := (ident x.1, held x.2)
theorem startAt_mono (p : Profile) {a n : ℕ} (h : a ≤ n) (j : ℕ) : startAt p a j ≤ startAt p n j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

variable [X : frazil.Ext]
theorem add_loop (hX : Real X) (c : Coordinator) (hg : FitGroup c.group) (s : Seat) (hp : Part c.group.profile s.profile) (γ : Digest) (n : Usize)
    (hn : n.val ≤ 144) (m : Messages) (hm : m.val.length = s.profile.terms.n.val)
    (room : ∀ j < s.profile.terms.n.val, (owned m.val)[j]!.length = startAt s.profile n.val j) (u : alloc.vec.Vec Usize)
    (hu : u.val = List.replicate s.profile.terms.n.val 0#usize) (out : alloc.vec.Vec U8) (lo : out.val.length = 8) :
    Coordinator.add_loop0 s ⟨0#usize, n⟩ c.group c.table c.verifier c.counts c.schedule c.attempts c.coins c.kits c.owed c.taken c.next c.seats c.loads
      c.work c.task c.run c.without γ m u out (.new _) (.Ok ()) ⦃ out' made r =>
        match (List.range n.val).mapM (keptAt c.group s.profile (bytes γ.val) (owned m.val)) with
        | .ok all => r = .Ok () ∧ made.val.map reading = all ∧ made.val.length = n.val ∧ (∀ x ∈ all, FitKept c.group.profile x.2) ∧
          bytes out'.val = bytes out.val ++ all.flatMap (pack 14 ·.2.w)
        | .error e => r = .Err e ⦄ := by
  unfold Coordinator.add_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec Usize × alloc.vec.Vec U8 × alloc.vec.Vec (view.Name × coordinator.Kept) × core.result.Result Unit Abort) =>
    match (List.range k).mapM (keptAt c.group s.profile (bytes γ.val) (owned m.val)) with
    | .ok all => (z.2.2.2 = .Ok () ∧ z.2.2.1.val.map reading = all ∧ z.2.2.1.val.length = k ∧ (∀ x ∈ all, FitKept c.group.profile x.2) ∧
        bytes z.2.1.val = bytes out.val ++ all.flatMap (pack 14 ·.2.w)) ∧ z.2.1.val.length = 8 + 2688 * k ∧
        nats z.1.val = (List.range s.profile.terms.n.val).map (startAt s.profile k)
    | .error e => z.2.2.2 = .Err e) _ _ _ _ (by simp) ⟨⟨rfl, rfl, rfl, nofun, by simp⟩, lo, ?_⟩ ?_ ?_
  · rw [hu]; exact List.ext_getElem (by simp) fun i _ _ => by simp [nats]
  · rintro a it it' ⟨u, o, made, r⟩ ha e h
    simp only [Coordinator.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair, List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil]
    rcases ek : (List.range a.val).mapM (keptAt c.group s.profile (bytes γ.val) (owned m.val)) with x | all <;> rw [ek] at h
    · obtain rfl : r = .Err x := h
      simp [core.result.Result.is_ok, err_then]
    obtain ⟨⟨rfl, h1, h2, h3, h4⟩, h5, h6⟩ := h
    dsimp only at h1 h2 h4 h5 h6
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, ok_then]
    refine spec_bind (sum_spec hX c hg s.profile hp ⟨γ, a⟩ (by dsimp only; omega) m hm
      (fun j hj => room j hj ▸ startAt_mono _ ha j) _ h6 made (by omega) o (by omega)) ?_
    rintro ⟨r, u', made', o'⟩ ⟨g1, g2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at g2
    rcases ey : keptAt c.group s.profile (bytes γ.val) (owned m.val) a.val with x | y <;> rw [ey] at g2
    · exact g2
    obtain ⟨rfl, ⟨k, g3, rfl, g4⟩, g5, g6⟩ := g2
    refine ⟨⟨rfl, by simp [g3, h1], by simp [g3, h2], fun x hx => ?_, ?_⟩, g6.trans (by rw [h5, Nat.mul_succ, Nat.add_assoc]), g1⟩
    · rcases List.mem_append.1 hx with hx | hx
      exacts [h3 x hx, List.mem_singleton.1 hx ▸ g4]
    · rw [List.flatMap_append, ← List.append_assoc, ← h4, List.flatMap_singleton]; exact g5
  · rintro it it' ⟨u, o, made, r⟩ e h
    simp only [Coordinator.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [uncurry'_pair]
    split <;> rename_i ek <;> rw [ek] at h
    exacts [h.1, h]

theorem add_spec (hX : Real X) (h : FitDesk c) (small : Small (board c)) (γ : Digest) (o : Order) (ho : Bounded o) (s : Seat)
    (hp : Part c.group.profile s.profile) (m : Messages) :
    Coordinator.add c γ (o, s) m ⦃ r c' => match (board c).add c.group (bytes γ.val) o s (owned m.val) with
      | .ok x => (∃ v, r = .Ok v ∧ bytes v.val = x.1) ∧ Moved c c' x.2
      | .error e => r = .Err e ∧ c' = c ⦄ := by
  have W : Fact Words64 := ⟨hX.words⟩
  have big := LargeEngine.Calls.wide
  have cl := ho.count_le
  obtain ⟨-, sm, -⟩ := small
  simp only [board, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_map, digests] at sm
  unfold Coordinator.add Board.add
  obtain ⟨n, en, hn⟩ := spec_imp_exists (Usize.mul_spec (x := o.count) (y := UScalar.cast_fromBool .Usize (decide (¬ o.kits = true)))
    (by rw [flag_val]; exact (Nat.mul_le_mul cl.1 (Bool.toNat_le _)).trans (by omega)))
  have hn : n.val = if o.kits then 0 else o.count.val := by rw [hn, flag_val]; cases o.kits <;> simp
  have n144 : n.val ≤ 144 ∧ n.val ≤ o.count.val := by
    cases k : o.kits <;> simp only [k] at hn <;> simp at hn <;> have := cl.2 <;> simp_all
  simp only [uncurry_apply_pair, lift, bind_tc_ok, en, meets_eq, to_vec_eq, ← hn, test, owned_length]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun u ⟨hu, _⟩ => ?_
  step as ⟨t, ht, lt⟩
  have ht : bytes t.val = (bytes γ.val).take 8 := by simp [ht, List.slice, bytes_take]
  by_cases a1 : (board c).Took (bytes γ.val)
  · simp [a1, err_then]
  simp only [a1, decide_false, Bool.false_eq_true, if_false, not_false_eq_true, if_true, ok_then]
  split
  · rw [if_neg (fun z => by scalar_tac)]; simp [err_then]
  have lm : m.val.length = s.profile.terms.n.val := by scalar_tac
  refine spec_bind (whole_spec _ (hp.seated h.listed) n (by omega) m lm) fun b hb => ?_
  split
  swap; · rw [if_neg fun z => ‹¬ _› (hb.2 z.2)]; simp [err_then]
  rw [if_pos ⟨lm, hb.1 ‹_›⟩, ok_then]
  refine spec_bind (add_loop hX c h.fixed.1 s hp γ n n144.1 m lm (hb.1 ‹_›) u hu ⟨t⟩ (by simpa using lt)) ?_
  rintro ⟨out, made, r⟩ g
  simp only [uncurry'_pair] at g
  rcases ek : (List.range n.val).mapM (keptAt c.group s.profile (bytes γ.val) (owned m.val)) with x | all <;> rw [ek] at g
  · obtain rfl : r = .Err x := g
    simp [tryBranch, tryBack, err_then]
  obtain ⟨rfl, rfl, g2, g3, g4⟩ := g
  simp only [uncurry_apply_pair, tryBranch, bind_tc_ok, ok_then]
  refine spec_bind (Pₘ := fun v => v.val.map ident = c.coins.val.map ident ++ (made.val.map reading).map (·.1)) ?_ fun coins hc => ?_
  · unfold Coordinator.add_loop1
    refine spec_mono (push_loop ident (fun i => ((made.val.map reading).map (·.1))[i]!) _ _ _ ?_
      fun it it' o e => by simp [Coordinator.add_loop1.body, e]) fun r hr => by
        rw [hr, ← g2, ← List.length_map reading, ← List.length_map (·.1), map_range]
    intro i it it' v hi e lv _
    simp only [Coordinator.add_loop1.body, e, bind_tc_ok, unpair, index_eq made i (by omega)]
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v' hv => (spec_ok _).2 ⟨_, _, rfl, hv, by rw [bang (by simp; omega)]; simp⟩
  obtain ⟨att, _, ea, ha⟩ := append_eq c.attempts made (by omega)
  obtain ⟨tk, et, htk⟩ := push_eq c.taken γ (by omega)
  obtain ⟨l, el, hl⟩ := spec_imp_exists (Calls.Order.loads_spec o)
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (Usize.sub_spec (x := o.count) (y := n) n144.2)
  simp only [ea, et, el, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r => r.1.val.map (fun x => (bytes x.1.val, x.2)) = (board c).seats ++ (if Loads o then [] else [(bytes γ.val, s)]) ∧
    r.2.val.map (fun x => (bytes x.1.val, x.2)) = (board c).loads ++ if Loads o then [(bytes γ.val, s.profile)] else []) ?_ ?_
  · split <;> rename_i z
    · exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v hv => (spec_ok _).2 (by simp [hl.1 z, hv, board])
    · exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v hv => (spec_ok _).2 (by simp [mt hl.2 z, hv, board])
  rintro ⟨se, lo⟩ ⟨hse, hlo⟩
  simp only [ek, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun v => v.val.map ident = c.kits.val.map ident ++ (List.range (o.count.val - n.val)).map (bytes γ.val, ·)) ?_ fun kits hkits => ?_
  · unfold Coordinator.add_loop2
    refine spec_mono (push_loop ident (bytes γ.val, ·) _ _ _ ?_ fun it it' o e => by simp [Coordinator.add_loop2.body, e]) fun r hr => by rw [hr, hk.1]
    intro i it it' v hi e lv _
    simp only [Coordinator.add_loop2.body, e, bind_tc_ok, unpair]
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v' hv => (spec_ok _).2 ⟨_, _, rfl, hv, rfl⟩
  dsimp only at hse hlo
  have eb : board { c with attempts := att, coins := coins, kits := kits, taken := tk, seats := se, loads := lo } = { board c with
      attempts := (board c).attempts ++ made.val.map reading, coins := (board c).coins ++ (made.val.map reading).map (·.1)
      kits := (board c).kits ++ (List.range (o.count.val - n.val)).map (bytes γ.val, ·), taken := (board c).taken ++ [bytes γ.val]
      loads := (board c).loads ++ (if Loads o then [(bytes γ.val, s.profile)] else []), seats := (board c).seats ++ if Loads o then [] else [(bytes γ.val, s)] } := by
    rw [← hse, ← hlo]
    simp only [board, ha, hc, hkits, digests, htk, List.map_append, List.map_singleton]
  refine (spec_ok _).2 ⟨⟨_, rfl, by rw [g4, vec_mk_val, ht]⟩, ⟨h.fixed, eb ▸ { h.fit with attempts := fun x hx => ?_, parts := ⟨h.fit.parts.1, fun x hx => ?_,
    fun x hx => ?_, h.fit.parts.2.2.2⟩ }⟩, eb, rfl, rfl, rfl, rfl⟩ <;> rcases List.mem_append.1 hx with hx | hx
  exacts [h.fit.attempts x hx, g3 x hx, h.fit.parts.2.1 x hx, by split at hx <;> simp_all, h.fit.parts.2.2.1 x hx, by split at hx <;> simp_all]

omit X in
theorem idle (h : FitDesk c) : FitDesk { c with work := none } :=
  ⟨h.fixed, { h.fit with parts := ⟨h.fit.parts.1, h.fit.parts.2.1, h.fit.parts.2.2.1, nofun⟩ }⟩
theorem committed_spec (hX : Real X) (h : FitDesk c) (small : Small (board c)) (m : Messages) :
    Coordinator.committed c m ⦃ Gave sent c ((board c).committed c.group (owned m.val)) ⦄ := by
  have W : Fact Words64 := ⟨hX.words⟩
  have no : Gave sent c (.error .Order, { board c with work := none }) (.Err .Order, { c with work := none }) := ⟨rfl, idle h, rfl, rfl, rfl, rfl, rfl⟩
  unfold Coordinator.committed Board.committed
  rw [show (board c).work = c.work from rfl]
  rcases e : c.work with _ | ⟨R, o, s⟩ <;> simp only [core.option.Option.take, uncurry_apply_pair]
  · exact (spec_ok _).2 no
  obtain ⟨f1, f2, f3⟩ := h.fit.parts.2.2.2 _ e
  refine spec_bind (ended_spec R f1) fun b hb => ?_
  split
  swap
  · rw [Option.filter_some, if_neg (by simpa using mt hb.2 ‹_›)]; exact (spec_ok _).2 no
  rw [Option.filter_some, if_pos (by simpa using hb.1 ‹_›)]
  simp only [Relay.digest, bind_tc_ok]
  refine spec_bind (add_spec hX (idle h) small R.view o f2 s f3 m) ?_
  rintro ⟨r, c'⟩ g
  simp only [uncurry'_pair] at g
  rw [show Board.add c.group { board c with work := none } (lastOf R) o s (owned m.val) =
    (board { c with work := none }).add c.group (bytes R.view.val) o s (owned m.val) from rfl]
  rcases ea : (board { c with work := none }).add c.group (bytes R.view.val) o s (owned m.val) with x | y <;> rw [ea] at g
  · obtain ⟨rfl, rfl⟩ := g
    have owe := owe_spec (idle h) R.view _ f3 fun o ho => by have := small.2.2 o ho; omega
    cases x <;> simp only [uncurry_apply_pair, core.result.Result.is_err, coordinator.used, bind_tc_ok, if_true, Bool.false_eq_true, if_false, reduceCtorEq]
    case Used => exact (spec_ok _).2 ⟨rfl, no.2⟩
    all_goals exact spec_bind owe fun c' hc => (spec_ok _).2 ⟨rfl, hc⟩
  · obtain ⟨⟨v, rfl, hv⟩, g⟩ := g
    simp only [uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨hv, g⟩

omit X in
theorem plan_bounded [Fact Words64] {p o P} (e : batch.plan p o = ok (.Ok P)) : Bounded o := by
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Calls.Order.fits_spec o)
  by_contra z
  simp [batch.plan, batch.layout, eb, Bool.eq_false_iff.2 (mt hb.1 z), tryBranch, tryBack] at e
omit X in
theorem body_length (k : Profile) (hk : Listed k) (o : Order) (s : Seat) : (bodyOf k o s).length ≤ 100 := by
  have := hk.seated.setLength_le
  unfold bodyOf
  split_ifs <;> simp <;> omega

theorem batches : Batches := fun hX c m h small => by
  have W : Fact Words64 := ⟨hX.words⟩
  refine ⟨fun o => ?_, ?_, committed_spec hX h small m, spec_mono (fail_spec h small.room) fun _ k => k.1⟩
  · obtain ⟨_, es, rfl⟩ := spec_imp_exists (seat_of_spec h o)
    obtain ⟨v, ev, -, lv⟩ := spec_imp_exists (alloc.vec.from_elem_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) (Array.repeat 64#usize 0#u8) m.len
      (array_clone _))
    unfold Coordinator.request
    rcases e : (board c).seat c.group o with _ | s <;> simp only [e, Option.elim] at es <;> simp only [es, tryBranch, bind_tc_ok, ev]
    · simp [tryBack]
    have part : Part c.group.profile s.profile := by
      simp only [Board.seat, Option.map_eq_some_iff] at e
      obtain ⟨_, -, rfl⟩ := e
      exact h.fit.parts.1
    have sz := (part.seated h.listed).sizes
    have ne : (m.len != s.profile.terms.n) = true ↔ ¬ m.val.length = s.profile.terms.n.val := by scalar_tac
    by_cases a1 : m.val.length = s.profile.terms.n.val
    swap; · simp only [ne, a1, false_and, if_false, not_false_eq_true, if_true]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    obtain ⟨⟨all, good⟩, el, g1, g2⟩ := spec_imp_exists (salts_loop m v (by simpa using lv))
    simp only [ne, a1, true_and, not_true, if_false, el, bind_tc_ok, uncurry_apply_pair, ← g1]
    cases good
    · simp
    obtain ⟨body, eb, hb⟩ := spec_imp_exists (Calls.Seat.body_spec s _ o h.listed part)
    simp only [if_true, eb, bind_tc_ok]
    refine ⟨⟨c.group.kid, c.group.setup, body, all⟩, rfl, rfl, hb, g2 rfl, fun x ex => ?_⟩
    rcases x with P | x <;> simp only [ex, bind_tc_ok]
    swap; · simp [tryBack]
    intro y ey fy
    rcases y with R | x <;> simp only [ey, bind_tc_ok]
    swap; · simp only [tryBack, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, .refl h⟩
    have la : all.val.length = m.val.length := by simpa [digests] using congrArg List.length (g2 rfl)
    have lb := body_length _ h.listed o s
    refine spec_bind (LargeEngine.Calls.Request.encode_spec _ (by rw [← hb, bytes_length] at lb; dsimp only; omega) (by dsimp only; omega)) fun w hw => ?_
    refine (spec_ok _).2 ⟨hw, ⟨h.fixed, { h.fit with parts := ⟨h.fit.parts.1, h.fit.parts.2.1, h.fit.parts.2.2.1, ?_⟩ }⟩, rfl, rfl, rfl, rfl, rfl⟩
    rintro _ ⟨⟩
    exact ⟨fy R rfl, plan_bounded ex, part⟩
  · rw [show (board c).work = c.work from rfl]
    unfold Coordinator.batch
    rcases e : c.work with _ | ⟨R, o, s⟩
    · exact (spec_ok _).2 ⟨rfl, rfl⟩
    intro x R' ex f
    have moved : Moved c { c with work := some (R', o, s) } { board c with work := some (R', o, s) } := by
      refine ⟨⟨h.fixed, { h.fit with parts := ⟨h.fit.parts.1, h.fit.parts.2.1, h.fit.parts.2.2.1, ?_⟩ }⟩, rfl, rfl, rfl, rfl, rfl⟩
      rintro _ ⟨⟩
      exact ⟨f, (h.fit.parts.2.2.2 _ e).2⟩
    rcases x with x | x <;> simp only [uncurry_apply_pair, ex, bind_tc_ok, tryBranch]
    · exact spec_bind (ended_spec R' f) fun b hb => (spec_ok _).2 ⟨moved, rfl, hb⟩
    · simpa [tryBack] using moved

end Refine.FrazilLarge.Desk
