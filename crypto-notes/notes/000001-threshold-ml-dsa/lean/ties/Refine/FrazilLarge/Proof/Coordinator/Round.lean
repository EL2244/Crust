import Refine.FrazilLarge.Proof.Coordinator.Body
import Refine.FrazilLarge.Proof.Coordinator.Release
/-! # The bodies of a step, and a round -/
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
variable {c : Coordinator}

theorem onAt_congr (g : Group) {f f' : Live} (h : f.positions = f'.positions) (i : ℕ) : Board.onAt g f i = Board.onAt g f' i := by
  simp only [Board.onAt, h]
/-- The place of body b in each answer. -/
abbrev endAt (g : Group) (f : Live) (b : ℕ) : ℕ := ∑ i ∈ Finset.range b, bodyBytes (Board.onAt g f (f.opened + i))
theorem endAt_mono (g : Group) (f : Live) {a b : ℕ} (h : a ≤ b) : endAt g f a ≤ endAt g f b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
variable [W : Fact Words64]
theorem ends_loop (h : FitDesk c) (r : coordinator.Run) (fit : ∀ x ∈ (live r).positions, FitKept c.group.profile x.2.1)
    (le : r.opened.val + r.asked.val ≤ r.positions.val.length) (h16 : r.positions.val.length ≤ 16) (v : alloc.vec.Vec Usize) (hv : v.val = [0#usize]) :
    Coordinator.open_loop0 ⟨0#usize, r.asked⟩ c.group.profile r.positions r.opened v ⦃ e =>
      nats e.val = (List.range (r.asked.val + 1)).map (endAt c.group (live r)) ⦄ := by
  have big := usize_big
  unfold Coordinator.open_loop0
  refine spec_mono (state_loop _ (fun k (e : alloc.vec.Vec Usize) => nats e.val = (List.range (k + 1)).map (endAt c.group (live r)) ∧
    endAt c.group (live r) k ≤ 2 ^ 14 * k) _ _ ⟨by simp [hv, nats], by simp⟩ ?_ fun it it' x e => by simp [Coordinator.open_loop0.body, e]) fun _ h => h.1
  rintro b it it' x hb e ⟨h1, h2⟩
  have lx : x.val.length = b.val + 1 := by simpa using congrArg List.length h1
  have old : (x.val[b.val]'(by omega)).val = endAt c.group (live r) b.val := by
    simpa [nats] using List.getElem_of_eq h1 (i := b.val) (by simp; omega)
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (Usize.add_spec (x := r.opened) (y := b) (by omega))
  have li : i.val < r.positions.val.length := by omega
  obtain ⟨on, kept⟩ := on_at c.group rfl r fit li
  have hp := (h.listed.part_onSlots kept.2.2.1 kept.2.2.2).seated h.listed
  simp only [Coordinator.open_loop0.body, e, bind_tc_ok, unpair, index_eq x b (by omega), ei, index_eq _ i li]
  refine spec_bind (Calls.Profile.on_spec _ _ h.listed kept.2.2.1 kept.2.2.2) ?_
  rintro _ ⟨rfl, -⟩
  refine spec_bind (View.body_bytes_spec _ W.out hp) fun l hl => ?_
  have small : l.val ≤ 2 ^ 14 := by
    have := hp.sizes
    have := hp.bundles_le
    have := Nat.mul_le_mul (show 32 * c.group.profile.t.val ≤ 3200 by have := h.listed.seated.sizes; omega)
      (show 1 + c.group.profile.chain.toNat ≤ 2 by have := Bool.toNat_le c.group.profile.chain; omega)
    rw [hl, bodyBytes]
    exact (Nat.add_le_add this (Nat.div_le_div_right (Nat.mul_le_mul_left 23 hp.bundles_le.2.1))).trans (by norm_num)
  have next : endAt c.group (live r) (b.val + 1) = endAt c.group (live r) b.val + l.val := by
    rw [endAt, Finset.sum_range_succ, show (live r).opened + b.val = i.val from hi.symm, on, hl]
  refine spec_bind (Usize.add_spec (by omega)) fun y hy => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x' hx => ?_
  exact (spec_ok _).2 ⟨_, rfl, by rw [List.range_succ, List.map_append, ← h1, hx, List.map_singleton, next, ← old, ← hy]; simp [nats], by omega⟩
/-- What the bodies of a step leave of the list. -/
structure Read (c c' : Coordinator) (r r' : coordinator.Run) (o : Option (Option (alloc.vec.Vec U8) × Option (alloc.vec.Vec U8))) (k : ℕ) : Prop where
  desk : c' = { c with counts := { c.counts with bodies := c'.counts.bodies, tested := c'.counts.tested, passed := c'.counts.passed } }
  run : r' = { r with opened := r'.opened, chains := r'.chains }
  chains : r'.chains.val.length = r.chains.val.length
  opened : r'.opened.val ≤ r.opened.val + k ∧ (o = none → r'.opened.val = r.opened.val + k)
  keys : ∀ x ∈ o, 1 ≤ r'.opened.val ∧ ∀ y ∈ x.1, 32 * c.group.profile.t.val ≤ y.val.length
omit W in
theorem opens_counts (g : Group) (b : Board) (S μ f m a) : let x := (b.opens g S μ f m a).2.2.counts
    x.lists = b.counts.lists ∧ x.spent = b.counts.spent := by
  unfold Board.opens
  dsimp only
  split <;> exact ⟨rfl, rfl⟩
theorem open_spec (h : FitDesk c) (r : coordinator.Run) (fit : FitLive c.group.profile (live r)) (h0 : r.asked.val ≠ 0)
    (S : Slice Usize) (hS : Rising c.group.profile.terms.n.val (nats S.val)) (lS : S.val.length = c.group.profile.t.val) (μ : Digest) (m : Messages)
    (room : c.counts.bodies.val < 2 ^ 63 ∧ c.counts.tested.val < 2 ^ 63 ∧ c.counts.passed.val < 2 ^ 63) :
    Coordinator.open c r S μ m ⦃ y c' r' => if Sizes c.group.profile (owned m.val) (endAt c.group (live r) r.asked.val) 0 then
      ∃ o, y = .Ok o ∧ Read c c' r r' o r.asked.val ∧ (passed o, live r', board c') = Board.opensAll c.group (nats S.val) (bytes μ.val) (owned m.val)
        r.asked.val 0 (live r) { board c with counts := { (board c).counts with bodies := (board c).counts.bodies + r.asked.val } }
      else y = .Err .Malformed ∧ c' = c ∧ r' = r ⦄ := by
  have big := usize_big
  have l16 : r.positions.val.length ≤ 16 := live_length r ▸ fit.positions.2.1
  have steps := fit.steps
  rw [if_neg (by exact h0), live_length] at steps
  obtain ⟨some, le, lc⟩ := steps
  have le : r.opened.val + r.asked.val ≤ r.positions.val.length := le
  have lc : r.chains.val.length = c.group.profile.t.val := by simpa [live, digests] using lc
  have lp : r.picks.val.length = r.positions.val.length := by simpa [live] using fit.picks.1.resolve_left some
  simp only [Coordinator.open, lift, bind_tc_ok]
  refine spec_bind (ends_loop h r fit.positions.2.2 le l16 _ (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.make])) fun e he => ?_
  have le' : e.val.length = r.asked.val + 1 := by simpa using congrArg List.length he
  have at' (b : ℕ) (hb : b < e.val.length) : e.val[b].val = endAt c.group (live r) b := by
    simpa [nats] using List.getElem_of_eq he (i := b) (by simpa using hb)
  rw [index_eq e _ (by omega), bind_tc_ok]
  refine spec_bind (sized_spec c m _ _ (by simp)) ?_
  rintro _ rfl
  rw [at', UScalar.ofNatCore_val_eq]
  split <;> rename_i sized
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (add64 _ _ (by rw [cast64]; omega)) fun n hn => ?_
  rw [cast64] at hn
  generalize hG : Board.opensAll c.group (nats S.val) (bytes μ.val) (owned m.val) r.asked.val 0 (live r) _ = G
  unfold Coordinator.open_loop1
  refine spec_bind (state_loop _ (fun k (s : Coordinator × coordinator.Run × Option (Option (alloc.vec.Vec U8) × Option (alloc.vec.Vec U8))) =>
      Read c s.1 r s.2.1 s.2.2 k ∧ s.1.counts.tested.val ≤ c.counts.tested.val + k ∧ s.1.counts.passed.val ≤ c.counts.passed.val + k ∧
      G = if s.2.2 = none then Board.opensAll c.group (nats S.val) (bytes μ.val) (owned m.val) (r.asked.val - k) (endAt c.group (live r) k)
        (live s.2.1) (board s.1) else (passed s.2.2, live s.2.1, board s.1)) _ _
    ⟨⟨rfl, rfl, rfl, ⟨le_rfl, fun _ => rfl⟩, nofun⟩, le_rfl, le_rfl, by rw [← hG, if_pos rfl, ← show n.val = (board c).counts.bodies + _ from hn]; rfl⟩
    ?_ fun it it' s e => by simp only [Coordinator.open_loop1.body, e, bind_tc_ok, uncurry_apply_pair]) ?_
  · rintro b it it' ⟨s, u, o⟩ hb e' ⟨k1, k2, k3, k4⟩
    dsimp only at k1 k2 k3 k4
    simp only [Coordinator.open_loop1.body, e', bind_tc_ok, uncurry_apply_pair]
    cases o with
    | some x =>
      exact (spec_ok _).2 ⟨_, rfl, { k1 with opened := ⟨k1.opened.1.trans (Nat.le_succ _), nofun⟩ }, k2.trans (Nat.le_succ _),
        k3.trans (Nat.le_succ _), k4⟩
    | none =>
      obtain ⟨b', eb, hb'⟩ := succ_eq b hb (by omega)
      have eo := k1.opened.2 rfl
      have group : s.group = c.group := by rw [k1.desk]
      have same : u.positions = r.positions ∧ u.picks = r.picks := by rw [k1.run]; exact ⟨rfl, rfl⟩
      have pos : (live u).positions = (live r).positions := by simp only [live, same.1]
      have on : Board.onAt c.group (live u) u.opened.val = Board.onAt c.group (live r) ((live r).opened + b.val) := by rw [onAt_congr _ pos, eo]; rfl
      have fs : FitDesk s := by rw [k1.desk]; exact ⟨h.fixed, { h.fit with }⟩
      rw [if_pos (by rfl), index_eq e b (by omega), bind_tc_ok, eb, bind_tc_ok, index_eq e b' (by omega), bind_tc_ok]
      refine spec_bind (body_spec fs u (group ▸ pos ▸ fit.positions.2.2) ⟨by rw [same.1, same.2, lp], by simpa only [live, same.2] using fit.picks.2⟩
        (by rw [group, k1.chains, lc]) (by rw [same.1]; omega) S (group ▸ hS) (group ▸ lS) μ m (group ▸ sized.at.1) _ _
        (by rw [at', at', hb', group, on, endAt, Finset.sum_range_succ]) (fun x hx => ?_) (by omega)) ?_
      · rw [at']
        exact (endAt_mono _ _ (by omega)).trans (sized.all x hx)
      rintro ⟨o, s', u'⟩ ⟨⟨p1, p2, p3, p4, p5, p6⟩, p7, p8⟩
      have stay := opens_counts s.group (board s) (nats S.val) (bytes μ.val) (live u) (owned m.val) e.val[b.val].val
      rw [← p8] at stay
      rw [group, at'] at p8
      rw [group] at p7
      refine (spec_ok _).2 ⟨_, rfl, ⟨?_, by rw [p2, k1.run], p4.trans k1.chains, ⟨by dsimp only; omega, fun _ => by dsimp only; omega⟩,
        fun x hx => ⟨by dsimp only; omega, p7 x hx⟩⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
      · have e1 : s'.counts.lists = s.counts.lists := UScalar.eq_of_val_eq stay.1
        have e2 : s'.counts.spent = s.counts.spent := Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) stay.2)
        rw [k1.desk] at e1 e2 p1
        dsimp only at e1 e2 ⊢
        rw [p1, ← e1, ← e2]
      · rw [k4, if_pos rfl, show r.asked.val - b.val = r.asked.val - (b.val + 1) + 1 by omega, Board.opensAll, ← p8]
        cases o with
        | none => rw [if_pos rfl, endAt, endAt, Finset.sum_range_succ, ← on]; rfl
        | some x => rfl
  · rintro ⟨s, u, o⟩ ⟨k1, -, -, k4⟩
    refine (spec_ok _).2 ⟨o, rfl, k1, ?_⟩
    rw [k4, Nat.sub_self]
    cases o <;> rfl
omit W in
theorem round_eq (g : Group) {b : Board} (f : Live) (m : List Bytes) {S μ} (ht : b.task = some (S, μ)) (hr : b.run = none) :
    Board.round g { b with run := some f } m = if 0 < f.asked then some (b.bodies g S μ f m) else
      (if f.picks = [] then Board.number g μ f m else some <$> sure (b.release g S f m)).run.map (goes g b f) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := b
  cases ht; cases hr
  simp only [Board.round]
  congr 2
omit W in
theorem round_spec [X : frazil.Ext] (hX : Real X) (h : FitDesk c) (small : Small (board c)) (m : Messages) (x)
    (hx : (board c).round c.group (owned m.val) = some x) : Coordinator.round c m ⦃ Gave next c x ⦄ := by
  have : Fact Words64 := ⟨hX.words⟩
  have room := small.room
  unfold Coordinator.round
  rw [clone_option, bind_tc_ok]
  have none (e : c.run = none) : ({ c with run := none } : Coordinator) = c := by rw [← e]
  simp only [core.option.Option.take, uncurry_apply_pair]
  rcases et : c.task with _ | ⟨S, μ⟩
  · have er : c.run = .none := by
      rcases e : c.run with _ | r
      · rfl
      · simpa [board, et] using (h.fit.run (live r) (by simp [board, e])).1
    rw [Board.round.eq_def, show (board c).task = .none by simp [board, et]] at hx
    obtain rfl := Option.some.inj hx
    rw [← et, none er, et]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  have et' : (board c).task = some (nats S.val, bytes μ.val) := by simp [board, et]
  rcases er : c.run with _ | r
  · rw [Board.round.eq_def, et', show (board c).run = .none by simp [board, er]] at hx
    obtain rfl := Option.some.inj hx
    rw [← et, none er, et]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  have el : (board c).run = some (live r) := by simp [board, er]
  obtain ⟨hS, lS⟩ := h.signers et
  have fit := (h.fit.run _ el).2
  rw [← et]
  generalize hc : ({ c with run := .none } : Coordinator) = c0
  have h0 : FitDesk c0 := hc ▸ ⟨h.fixed, { h.fit with run := nofun }⟩
  have move : Moved c c0 { board c with run := .none } := hc ▸ ⟨hc ▸ h0, rfl, rfl, rfl, rfl, rfl⟩
  have run : c0.run = .none := by rw [← hc]
  have task : c0.task.isSome := by rw [← hc, et]; rfl
  have room0 : Room { board c0 with run := some (live r) } := by rw [move.board, ← el]; exact room
  have counts : c0.counts = c.counts := by rw [← hc]
  rw [← move.group] at hS lS fit hx
  rw [show board c = { board c0 with run := some (live r) } by rw [move.board, ← el],
    round_eq _ _ _ (show (board c0).task = _ by rw [move.board]; exact et') (by rw [move.board])] at hx
  refine spec_mono (P₀ := Gave next c0 x) ?_ fun _ k => Gave.after move k
  rw [et]
  simp only [unpair]
  split <;> rename_i asked
  · have asked : 0 < r.asked.val := asked
    rw [if_pos (by exact asked)] at hx
    obtain rfl := Option.some.inj hx
    refine spec_bind (open_spec h0 r fit (by omega) S.deref (by rwa [deref_val]) (by rwa [deref_val]) μ m (by
      have := small.1; simp [board] at this; rw [counts]; omega)) ?_
    rintro ⟨y, c1, r1⟩ hy
    rw [Board.bodies]
    dsimp only at hy
    split at hy <;> rename_i sized
    swap
    · obtain ⟨rfl, rfl, rfl⟩ := hy
      rw [if_neg (by exact sized)]
      exact go_on_spec h0 run task _ room0 fit.positions.2 (.error .Malformed) _ _ ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨o, rfl, rd, ho⟩ := hy
    rw [deref_val] at ho
    rw [if_pos (by exact sized), show (live r).asked = r.asked.val from rfl, ← ho]
    have h1 : FitDesk c1 := by rw [rd.desk]; exact ⟨h0.fixed, { h0.fit with }⟩
    have move1 : Moved c0 c1 (board c1) := ⟨h1, rfl, by rw [rd.desk], by rw [rd.desk], by rw [rd.desk], by rw [rd.desk]⟩
    have run1 : c1.run = .none := by rw [rd.desk]; exact run
    have pos : r1.positions = r.positions := by rw [rd.run]
    have pos' : (live r1).positions = (live r).positions := by simp only [live, pos]
    have room1 : Room { board c1 with run := some (live r1) } := by rw [rd.desk]; exact { room0 with }
    have steps := fit.steps
    rw [if_neg (show ¬ (live r).asked = 0 from asked.ne'), live_length] at steps
    have le : r.opened.val + r.asked.val ≤ r.positions.val.length := steps.2.1
    have l16 : r.positions.val.length ≤ 16 := live_length r ▸ fit.positions.2.1
    have op := rd.opened
    rw [← move1.group] at fit ⊢
    refine spec_mono (P₀ := Gave next c1 _) ?_ fun _ k => Gave.after move1 k
    rcases o with _ | ⟨keys, sig⟩
    · refine spec_bind (next_spec hX.words c1 r1 (by rw [pos]; omega) (by rw [pos]; exact l16)) ?_
      rintro ⟨o, r2⟩ ⟨e1, e2⟩
      dsimp only at e1 e2
      simp only [passed, Option.map_none, uncurry_apply_pair]
      generalize hn : min (board c1).schedule.2 ((live r1).positions.length - (live r1).opened) = n at *
      have go := go_on_spec h1 run1 (by rw [rd.desk]; exact task) (live r1) room1 (pos' ▸ fit.positions.2)
      split <;> rename_i z
      · rw [if_pos z, Option.map_eq_none_iff] at e2
        exact go (.ok .none) _ _ ⟨by rw [e2], by rw [Alike, e1]; exact ⟨rfl, rfl, rfl⟩⟩
      · rw [if_neg z] at e2
        obtain ⟨out, rfl, e3⟩ := Option.map_eq_some_iff.1 e2
        refine go (.ok (some (_, _))) _ _ ⟨out, rfl, e3, e1, pos' ▸ fit.positions, ?_, ?_⟩
        · have := fit.picks
          rw [rd.run]; exact this
        · rw [if_neg z]
          refine ⟨by rw [rd.run]; exact steps.1, by dsimp only; omega, ?_⟩
          simpa [live, digests, rd.chains, move1.group] using steps.2.2
    · have hk := rd.keys _ rfl
      simp only [passed, Option.map_some, uncurry_apply_pair]
      refine spec_bind (end_spec h1 run1 r1 keys room1 (pos ▸ l16) (pos' ▸ fit.positions.2.2) fun k e =>
        ⟨hk.1, by rw [pos]; omega, move1.group ▸ hk.2 k e⟩) fun c2 h2 => ?_
      cases sig <;> simp only [Option.map_none, Option.map_some, ← h2.1.board]
      case none => rw [← h2.1.group]; exact spec_mono (resume_spec h2.1.1 h2.room) fun _ k => Gave.after h2.1 k
      case some sig =>
        have run2 : (board c2).run = .none := by rw [h2.1.board, (ends_keeps ..).1]; simp [board, run1]
        exact (spec_ok _).2 ⟨rfl, ⟨h2.1.1.fixed, { h2.1.1.fit with task := nofun, run := fun _ hf => nomatch run2.symm.trans hf }⟩,
          rfl, h2.1.2.2⟩
  have asked : r.asked.val = 0 := by scalar_tac
  rw [if_neg (show ¬ 0 < (live r).asked from asked.not_gt)] at hx
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
  rw [alloc.vec.Vec.is_empty, bind_tc_ok]
  refine spec_bind (Pₘ := fun s => Stepped c0.group.profile (live r) z s.2 s.1) ?_ ?_
  · split <;> rename_i e
    · have e : r.picks.val = [] := List.isEmpty_iff.1 e
      rw [if_pos (by simp [live, e])] at hz
      exact spec_bind (number_spec hX h0 r fit asked e μ m z hz) fun _ k => (spec_ok _).2 k
    · have e : (live r).picks ≠ [] := by simpa [live] using e
      rw [if_neg e] at hz
      refine spec_bind (release_spec h0 r fit asked e S.deref (by rwa [deref_val]) (by rwa [deref_val]) m) ?_
      rintro ⟨y, r1⟩ k
      rw [deref_val] at k
      generalize Board.release c0.group (board c0) (nats S.val) (live r) (owned m.val) = w at hz k
      rcases w with a | w <;> obtain rfl := Option.some.inj hz
      · obtain ⟨rfl, rfl⟩ := k
        simp only [uncurry_apply_pair, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨out, rfl, k⟩ := k
        simp only [uncurry_apply_pair, bind_tc_ok]
        exact (spec_ok _).2 ⟨out, rfl, k⟩
  · rintro ⟨r1, y⟩ k
    exact go_on_spec h0 run task _ room0 fit.positions.2 z y r1 k

end Refine.FrazilLarge.Desk
