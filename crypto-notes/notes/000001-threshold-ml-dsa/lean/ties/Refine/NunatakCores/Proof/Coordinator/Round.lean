import Refine.NunatakCores.Proof.Coordinator.Signing
/-! # A round, and the claims on signing -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (real)

theorem round_congr {c c' : Coordinator} (h : Same c c') : Board.answered c' = Board.answered c := by
  funext b answers
  simp only [Board.answered, h.1, h.eqs.2.2.2.2.2.2.1, h.eqs.2.2.2.2.2.2.2]

theorem round_live (W : Words64) (c : Coordinator) (f : coordinator.Live) (mu : Array U8 64#usize) (answers : Messages)
    (hc : FitCoordinator c) (hr : Room (board c)) (hf : FitLive c.group.profile f) (hm : c.mu = some mu) (h0 : c.current = none)
    (hg : c.group.profile.stages.val + 1 < f.sent.val → 1280 ≤ f.g.val.length) (hn : f.sent.val < 2 ^ 30) :
    Coordinator.answered { c with current := some f } answers ⦃ r c' =>
      Turns c (Board.answered c { board c with current := some (live f) } (strings answers.val)) r c' ⦄ := by
  have big := usize_big
  have hb := hc.group.row.block_eq
  have hl := hr.1
  simp only [board, List.length_map] at hl
  have eta : ({ c with mu := some mu, current := none } : Coordinator) = c := by rw [← hm, ← h0]
  unfold Coordinator.answered
  simp only [core.option.Option.take, hm]
  have tk := take_live_spec W c f mu answers hc hr hf hm h0 hg
  have tk : Coordinator.take { c with mu := some mu, current := none } f mu answers ⦃ r c' f' => Took c f (strings answers.val) r c' f' ⦄ := by
    rw [eta]; exact tk
  refine spec_bind tk fun x hx => ?_
  clear tk
  obtain ⟨r, d, f'⟩ := x
  have hx : Took c f (strings answers.val) r d f' := hx
  have sd := hx.same
  have fd := hx.fit
  have sent := hx.sent
  have cl := hx.closing
  have ⟨sp, cur⟩ := hx.spare
  have spec := hx.spec
  clear hx
  dsimp only at spec
  generalize Board.answered c _ _ = s at spec ⊢
  have st : d.group = c.group := sd.1
  rcases r with ⟨_ | _, o⟩ | e
  · rcases o with _ | sig
    · show (do let i ← d.group.profile.stages + 1#usize
                let self2 ← if f'.sent <= i then Coordinator.close d f' else ok d
                Coordinator.go_on self2) ⦃ _ ⦄
      rw [st]
      step as ⟨i, hi⟩
      split
      · rename_i le
        have le : f.sent.val ≤ c.group.profile.stages.val + 1 := by rw [← sent, ← hi]; exact le
        step with close_becomes d f' fd (by omega) as ⟨d', sd', _⟩
        rw [if_pos le] at spec
        subst spec
        exact spec_mono (go_on_spec W d' sd'.2.1 (sd'.2.2 ▸ sp) (by rw [sd'.2.2]; simp [Board.close, cur])) fun x h =>
          turns_of (sd.trans sd'.1) sd'.2.2 h
      · rename_i le
        have le : ¬ f.sent.val ≤ c.group.profile.stages.val + 1 := by rw [← sent, ← hi]; exact le
        rw [if_neg le] at spec
        subst spec
        simp only [bind_tc_ok]
        exact spec_mono (go_on_spec W d fd sp (by simp [cur])) fun x h => turns_of sd rfl h
    · subst spec
      exact (spec_ok _).mpr ⟨rfl, sd, ⟨fd.group, fd.key, fd.limits, fd.roles, fd.approvers, fd.asked, fd.parts, fd.ready, fd.current,
        fd.ahead, fd.macs, fd.work, fd.ended⟩, rfl⟩
  · obtain ⟨fit, rfl⟩ := spec
    have fe : FitCoordinator { d with current := some f' } := ⟨fd.group, fd.key, fd.limits, fd.roles, fd.approvers, fd.asked, fd.parts,
      fd.ready, fun x hx => by cases hx; exact st ▸ fit, fd.ahead, fd.macs, fd.work, fd.ended⟩
    exact spec_mono (go_on_spec W _ fe sp fun x hx => by cases hx; simp only [live, sent]; omega) fun x h =>
      turns_of (d := { d with current := some f' }) sd rfl h
  · obtain ⟨e1, e2, rfl⟩ := spec
    exact spec_bind (refuse_spec d f' e fd (by omega) (e1 ▸ names_le hc hf) (by rw [e2]; omega)) fun d' ⟨s', f'', e'⟩ => (spec_ok _).mpr ⟨rfl, sd.trans s', f'', e'⟩

theorem answered_spec (W : Words64) (c : Coordinator) (answers : Messages) (hc : FitCoordinator c) (hr : Room (board c)) (ha : Armed c (board c)) :
    Coordinator.answered c answers ⦃ r c' => Turns c ((board c).answered c (strings answers.val)) r c' ⦄ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mu, current, _, _, _, _, _, _, _, _⟩ := c
  rcases mu with _ | mu
  · exact (spec_ok _).mpr ⟨rfl, same_refl _, hc.noCurrent, rfl⟩
  rcases current with _ | f
  · exact (spec_ok _).mpr ⟨rfl, same_refl _, hc, rfl⟩
  refine spec_mono (round_live W _ f mu answers hc.noCurrent ⟨hr.1, by simp [board], hr.2.2⟩ (hc.current f rfl) rfl rfl
    (fun h => by simpa [live] using ha _ rfl h) (hr.2.1 _ rfl)) fun x h => ?_
  rw [round_congr (c := _) (by exact same_refl _)] at h
  exact h

theorem goOn_closing (c : Coordinator) (b : Board) : (b.goOn c).2.closing = b.closing := by
  have sp (b : Board) (x g) : (b.spend x g).1.closing = b.closing := by
    unfold Board.spend
    rcases placeOf b.items x with _ | i
    · rfl
    · rw [Option.bind_some]; cases b.items[i]? <;> rfl
  have st (b : Board) (mu m) : (b.start c mu m).2.1.closing = b.closing := by unfold Board.start; split <;> rfl
  have lo (b : Board) (mu m) : (b.look c mu m).2.closing = b.closing := by
    unfold Board.look; split
    exacts [st .., rfl]
  have ad (b : Board) (mu f) : (b.advance c mu f).2.closing = b.closing := by
    unfold Board.advance; dsimp only; split
    exacts [(lo ..).trans (sp ..), rfl]
  unfold Board.goOn; split
  · rfl
  · exact ad ..
  · exact ad ..
  · unfold Board.opens; split
    · rfl
    · split
      exacts [rfl, st ..]

theorem answered_closing (c : Coordinator) (b : Board) (m) : (b.answered c m).2.closing.length ≤ b.closing.length + 2 := by
  have re (b : Board) (f e) : (b.refuse f e).2.closing.length ≤ b.closing.length + 2 := by
    unfold Board.refuse; dsimp only; split
    · unfold Board.closeIf; cases (b.giveUp f).ahead <;> simp [Board.unapprove, Board.giveUp, Board.close, Board.listUnknown]
    · simp [Board.unapprove, Board.giveUp, Board.close, Board.listUnknown]
  have ta (b : Board) (m i) : (b.takeAhead c m i).closing.length ≤ b.closing.length + 1 := by
    unfold Board.takeAhead; split
    · omega
    · split <;> simp [Board.close]
  unfold Board.answered; split
  swap
  · simp
  dsimp only
  generalize sentBytes _ _ + _ = n
  split
  · exact re ..
  split
  · split
    · simp
    · rw [goOn_closing]; simp
    · exact re ..
  · generalize Tally.blocks _ + _ = x
    generalize Tally.nonces _ + _ = y
    split
    · rw [goOn_closing]
      split
      · exact (ta ..).trans (Nat.le_succ _)
      · simp only [Board.close, List.length_append, List.length_singleton]; exact Nat.succ_le_succ (ta ..)
    · exact re ..

theorem round_spec (W : Words64) (c : Coordinator) (answers : Messages) (hc : FitCoordinator c) (hr : Room (board c)) (ha : Armed c (board c)) :
    Coordinator.round c answers ⦃ r c' => Turns c ((board c).round c (strings answers.val)) r c' ⦄ := by
  have big := usize_big
  unfold Coordinator.round Board.round
  step with most_closed as ⟨n, en⟩
  step as ⟨told, kept, e1, e2⟩
  rw [en] at e1 e2
  have eb : board { c with closing := kept } = { board c with closing := (board c).closing.take ((board c).closing.length - 252) } := by
    simp [board, e2, List.map_take]
  have room := hr.1
  refine spec_bind (answered_spec W { c with closing := kept } answers (hc.noClosing c.ahead_due kept) ⟨by rw [eb]; simp; omega, hr.2⟩ ha) ?_
  rintro ⟨r, d⟩ ⟨h1, sd, fd, ed⟩
  have le := answered_closing { c with closing := kept } (board { c with closing := kept }) (strings answers.val)
  rw [← ed] at le
  rw [round_congr (c := c) (c' := { c with closing := kept }) (same_refl c), eb] at h1 ed
  generalize Board.answered c _ _ = s at h1 ed ⊢
  obtain ⟨x, b⟩ := s
  rcases r with t | e <;> rcases x with y | y <;> try exact h1.elim
  · simp only [uncurry_apply_pair, core.result.Result.is_err, core.result.Result.is_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨h1, sd, fd, ed⟩
  · simp only [uncurry_apply_pair, core.result.Result.is_err, core.result.Result.is_ok, bind_tc_ok, if_true, Bool.not_false]
    cases h1
    simp only [board, List.length_map, e2, List.length_take] at le room
    step as ⟨new, low, e3, e4⟩
    have k : (alloc.vec.Vec.len kept).val = c.closing.val.length - 252 := by simp [e2]
    rw [k] at e3 e4
    step with pour_spec told low (by rw [e1, e4]; simp; omega) as ⟨_, l1, _, h2⟩
    step with pour_spec new l1 (by rw [h2, e1, e3, e4]; simp; omega) as ⟨_, l, _, hl⟩
    refine ⟨rfl, sd, fd.noClosing d.ahead_due l, ?_⟩
    dsimp only at ed
    rw [← ed]
    simp [board, hl, h2, e1, e3, e4, Except.isOk, Except.toBool, List.reverse_take, List.map_drop, List.map_take]

theorem coordinates_holds : Coordinates := fun W c hc hr =>
  ⟨fun ctx M => begin_spec W c ctx M hc hr, resume_spec W c hc ⟨by have := hr.1; omega, by have := hr.2.2; omega, by have := hr.2.2; omega⟩
    (fun f h => by have := hr.2.1 f h; omega) (by have := hr.1; simp only [board, List.length_map] at this; omega)
    (by have := hr.1; simp only [board, List.length_map] at this; omega), fun answers => ⟨approved_spec W c answers hc hr, round_spec W c answers hc hr⟩⟩

theorem goOn_unsigned (c : Coordinator) (b : Board) (sig : Bytes) : (b.goOn c).1 ≠ .ok (.signed sig) := by
  have adv : ∀ (b : Board) mu f, (b.advance c mu f).1 ≠ .signed sig := fun b mu f => by
    unfold Board.advance; dsimp only; split <;> simp
  have ope : ∀ (b : Board) mu, (b.opens c mu).1 ≠ .signed sig := fun b mu => by
    unfold Board.opens; split
    · simp
    · split <;> simp
  unfold Board.goOn
  split <;> simp [adv, ope]

theorem verified_holds : Verified := by
  intro c b answers sig h
  unfold Board.round at h
  dsimp only at h
  generalize b.closing.take _ = l at h
  unfold Board.answered at h
  split at h
  swap
  · cases h
  rename_i mu f hm _
  refine ⟨mu, hm, ?_⟩
  dsimp only at h
  generalize sentBytes _ _ + _ = n at h
  split at h
  · cases h
  split at h
  · split at h
    · rename_i s e
      cases h
      unfold Live.finish at e
      rcases e1 : releases c.group.profile answers with _ | sum <;> rw [e1] at e
      · cases e
      rcases e2 : response c.group.profile f.view (f.g.map (·.val)) sum with _ | z <;>
        simp only [orElse, Sums.ok_bind, e2, Sums.error_bind] at e
      · cases e
      simpa using (Option.mem_filter_iff.mp (Except.ok.inj e)).2
    · exact absurd h (goOn_unsigned _ _ _)
    · cases h
  · split at h
    · exact absurd h (goOn_unsigned _ _ _)
    · cases h

end Refine.NunatakCores.Proof.Coord
