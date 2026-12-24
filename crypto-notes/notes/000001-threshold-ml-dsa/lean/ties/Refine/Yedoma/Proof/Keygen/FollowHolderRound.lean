import Refine.Yedoma.Proof.Keygen.FollowHolderSteps
/-! # The work of each round follows its step -/
namespace Refine.Yedoma.Proof.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Keygen Deal
open _root_.seed_engine (Abort)
open Refine.SeedEngine (Matches Words64)
open Common (q Fq)
set_option linter.unusedSectionVars false
variable [X : Engine] (W : Words64) (B : BelowRun) {c : keygen.Keygen} {L : Layout} (hl : IsLayout c.layout L) {r r' : X.Run}
include W B hl

omit W B in
theorem slot_at {i : ℕ} (h : i < L.slots.length) : ∃ x, c.layout.slots.val[i]? = some x ∧ L.slots[i] = .of x := by
  have h' : i < c.layout.slots.val.length := by simpa [slots_eq hl] using h
  exact ⟨_, List.getElem?_eq_getElem h', by simp [slots_eq hl]⟩

theorem all_candidates {o} (run : L.slots.foldlM (init := Except.ok (holder c L).drawn) (fun (o : Except Abort _) x => match o with
      | .ok drawn => do need (drawn.length < lanes); (·.map fun all => drawn ++ [all]) <$> (holder c L).candidates x
      | .error e => pure (.error e) : _ → _ → Play.Plays _) r = some (o, r')) :
    keygen.Keygen.candidates c r ⦃ res c' r2 => r2 = r' ∧ ∃ v, c' = { c with drawn := v } ∧ Matches (fun _ d => secrets v.val = d) res o ⦄ := by
  unfold keygen.Keygen.candidates keygen.Keygen.candidates_loop
  refine list_follows _ _ L.slots (fun _ (x : keygen.Keygen × X.Run × core.result.Result Unit Abort) y t => x.2.1 = t ∧
    ∃ v, x.1 = { c with drawn := v } ∧ Matches (fun _ d => secrets v.val = d) x.2.2 y) _ _ _ _ (by simp [slots_eq hl]) run
    ⟨rfl, c.drawn, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨_, t, res⟩ y _ z u - hi e ⟨rfl, v, rfl, hm⟩ h run
    simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero] at h run
    obtain ⟨x, hx, ex⟩ := slot_at hl h
    rw [ex] at run
    simp only [keygen.Keygen.candidates_loop.body, e, bind_tc_ok]
    step as ⟨b, eb⟩
    cases res <;> cases y <;> simp only [Matches] at hm
    · subst hm
      simp only [run_bind, run_need, run_map] at run
      obtain ⟨_, _, ⟨hd, e1⟩, o, _, eo, e2⟩ := run
      cases e1; cases e2
      rw [if_neg (by simp [eb])]
      step with candidates_follows W B (c := { c with drawn := v }) hl (holder c L) rfl i hx (by simpa [secrets] using hd) eo
        as ⟨res, c', r2, e3, e4, e5⟩
      refine ⟨_, rfl, e3, ?_⟩
      cases res <;> cases o <;> simp only [Matches] at e5
      · obtain ⟨w, e6, e7⟩ := e5
        exact ⟨w, e6, e7⟩
      · exact ⟨v, e4 rfl, e5⟩
    · cases run
      rw [if_pos (by simp [eb])]
      exact spec_of_eq rfl ⟨_, rfl, rfl, v, rfl, hm⟩
  · rintro it it' ⟨_, t, res⟩ e h
    simp only [keygen.Keygen.candidates_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, h⟩

theorem all_picks {g h} (run : L.slots.zipIdx.foldlM (init := (true, holder c L))
      (fun (good, h) x => if good then h.pick x.1 x.2 else pure (false, h) : _ → _ → Play.Plays _) r = some ((g, h), r')) :
    keygen.Keygen.pick c r ⦃ res c' r2 => r2 = r' ∧ c'.layout = c.layout ∧
      res = (if g then core.result.Result.Ok () else .Err .Test) ∧ if g then holder c' L = { h with drawn := [] } else holder c' L = h ⦄ := by
  unfold keygen.Keygen.pick keygen.Keygen.pick_loop
  refine spec_bind (list_follows _ _ L.slots.zipIdx (fun _ (x : keygen.Keygen × X.Run × Bool) y t => x.2.1 = t ∧ x.1.layout = c.layout ∧
    (x.2.2, holder x.1 L) = y) (fun x => x.2.1 = r' ∧ x.1.layout = c.layout ∧ (x.2.2, holder x.1 L) = (g, h)) _ _ _
    (by simp [slots_eq hl]) run ⟨rfl, rfl, rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨d, t, b⟩ _ _ ⟨z, z'⟩ u - hi e ⟨rfl, ed, rfl⟩ h run
    simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, List.getElem_zipIdx, Nat.zero_add, List.length_zipIdx] at h run
    obtain ⟨x, hx, ex⟩ := slot_at hl h
    rw [ex] at run
    simp only [keygen.Keygen.pick_loop.body, e, bind_tc_ok]
    cases b
    · cases run
      exact spec_of_eq rfl ⟨_, rfl, rfl, ed, rfl⟩
    · simp only [if_true] at run ⊢
      step with pick_follows W B (c := d) (ed ▸ hl) i (ed ▸ hx) run as ⟨b, d', r2, e1, e2, e3, e4⟩
      exact ⟨_, rfl, e2, e3.trans ed, e1, e4⟩
  · rintro it it' ⟨d, t, b⟩ e h
    simp only [keygen.Keygen.pick_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, h⟩
  · rintro ⟨d, t, b⟩ ⟨e1, e2, e3⟩
    cases e3
    cases b
    · exact spec_of_eq rfl ⟨e1, e2, rfl, rfl⟩
    · simp only [uncurry_apply_pair, if_true, alloc.vec.Vec.clear, bind_tc_ok]
      exact spec_of_eq rfl ⟨e1, e2, rfl, rfl⟩

theorem all_points {h} (run : L.slots.zipIdx.foldlM (init := holder c L) (fun h x => h.points x.1 x.2) r = some (h, r')) :
    keygen.Keygen.residues c r ⦃ c' r2 => r2 = r' ∧ c'.layout = c.layout ∧ holder c' L = h ⦄ := by
  unfold keygen.Keygen.residues keygen.Keygen.residues_loop
  refine list_follows _ _ L.slots.zipIdx (fun _ (x : keygen.Keygen × X.Run) y t => x.2 = t ∧ x.1.layout = c.layout ∧ holder x.1 L = y)
    _ _ _ _ (by simp [slots_eq hl]) run ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨d, t⟩ _ _ z u - hi e ⟨rfl, ed, rfl⟩ h run
    simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, List.getElem_zipIdx, Nat.zero_add, List.length_zipIdx] at h run
    obtain ⟨x, hx, ex⟩ := slot_at hl h
    rw [ex] at run
    simp only [keygen.Keygen.residues_loop.body, e, bind_tc_ok]
    step with points_follows W B (c := d) (ed ▸ hl) i (ed ▸ hx) run as ⟨d', r2, e2, e3, e4⟩
    exact ⟨_, rfl, e2, e3.trans ed, e4⟩
  · rintro it it' ⟨d, t⟩ e h
    simp only [keygen.Keygen.residues_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, h⟩

theorem enter_follows (all : Slice Secrets) (h : all.val = []) (run : L.dealing.enter c.me.val false [] r = some ((), r')) :
    deal.Dealing.enter c.layout.dealing r c.me false all ⦃ r2 => r2 = r' ⦄ :=
  (B.plays W _ _ hl.2.2.1 r ⟨false, 0#usize, 0#usize, .new _, .new _⟩ c.me all).2.2.1 false r' (by rw [h]; exact run)

omit W B hl X in
theorem try_ok {α β : Type} (a : α) (f : _ → Result β) :
    (core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α Abort) >>= f) = f (.Continue a) := by
  simp [core.result.Result.Insts.CoreOpsTry.branch]
omit W B hl X in
theorem try_err {α β : Type} (e : Abort) (f : _ → Result β) :
    (core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α Abort) >>= f) = f (.Break (.Err e)) := by
  simp [core.result.Result.Insts.CoreOpsTry.branch]
omit W B hl X in
theorem residual {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- The states agree, or agree once stopped if the step refused. -/
def Ends {α : Type} (o : Except Abort α) (a b : Holder) : Prop := if o.toOption = none then a.stop = b.stop else a = b

theorem work_follows {o h} (run : (holder c L).work r = some ((o, h), r')) :
    keygen.Keygen.work c r ⦃ res c' r2 => r2 = r' ∧ c'.layout = c.layout ∧ Matches (fun _ _ => True) res o ∧ Ends o (holder c' L) h ⦄ := by
  simp only [Holder.work, run_bind] at run
  obtain ⟨k, r1, ek, run⟩ := run
  obtain ⟨d, fd, gd, e0⟩ := run_reads.1 ek
  have e0 : r1 = r := e0
  subst r1
  have dk : d.val = k := by unfold under at gd; split at gd <;> simp_all
  subst dk
  replace fd : yedoma.seed_engine.run.Run.impl.done r = ok d := fd
  have et : L.tops = c.layout.tops.val := by rw [hl.2.2.2.2.2]
  have ht := hl.2.2.2.2.1
  have := usize_big
  simp only [late] at ht
  change (if d.val = 0 then _ else if d.val = 2 then _ else if d.val = 3 then _ else if d.val = L.tops then _ else if d.val = L.tops + 1
    then _ else if d.val = L.tops + 2 then _ else _ : Play.Plays _) r = _ at run
  simp only [run_ite] at run
  unfold keygen.Keygen.work
  have eqv : ∀ n : Usize, (d = n) = (d.val = n.val) := fun n => propext (UScalar.eq_equiv d n)
  simp only [fd, bind_tc_ok, eqv, show (0#usize).val = 0 from rfl, show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl]
  split
  · rw [if_pos (by omega)] at run
    obtain ⟨_, r2, e1, e2⟩ := run_bind.1 run
    cases e2
    simp only [lift, bind_tc_ok]
    step with enter_follows W B hl (Std.Array.empty Secrets).to_slice rfl e1 as ⟨r3, e3⟩
    exact ⟨e3, trivial, rfl⟩
  rw [if_neg (by omega)] at run
  split
  · rw [if_pos (by omega)] at run
    obtain ⟨y, r2, e1, e2⟩ := run_bind.1 run
    cases e2
    step with all_candidates W B hl e1 as ⟨res, c', r3, e3, v, e4, e5⟩
    subst e4
    cases res <;> cases y <;> simp only [Matches] at e5
    · simp only [try_ok]
      exact spec_of_eq rfl ⟨e3, rfl, trivial, by simp [Ends, Except.map, Except.toOption, holder, e5]⟩
    · simp only [try_err, residual, bind_tc_ok]
      exact spec_of_eq rfl ⟨e3, rfl, e5, rfl⟩
  rw [if_neg (by omega)] at run
  split
  · rw [if_pos (by omega)] at run
    obtain ⟨_, r2, e1, e2⟩ := run_bind.1 run
    cases e2
    step with absorb_follows W B hl e1 as ⟨r3, e3⟩
    exact ⟨e3, trivial, rfl⟩
  rw [if_neg (by omega)] at run
  split
  · rw [if_pos (by omega)] at run
    obtain ⟨⟨g, y⟩, r2, e1, e2⟩ := run_bind.1 run
    cases e2
    step with all_picks W B hl e1 as ⟨res, c', r3, e3, e4, e5, e6⟩
    subst e5
    cases g
    · simp only [Bool.false_eq_true, if_false, try_err, residual, bind_tc_ok] at e6 ⊢
      exact spec_of_eq rfl ⟨e3, e4, rfl, by change (holder c' L).stop = _; rw [e6]; rfl⟩
    · simp only [if_true, try_ok] at e6 ⊢
      exact spec_of_eq rfl ⟨e3, e4, trivial, e6⟩
  rw [if_neg (by omega)] at run
  step as ⟨i1, e1⟩
  split
  · rw [if_pos (by omega)] at run
    obtain ⟨y, r2, e1, e2⟩ := run_map.1 run
    cases e2
    step with all_points W B hl e1 as ⟨c', r3, e3, e4, e5⟩
    exact ⟨e3, e4, trivial, e5⟩
  rw [if_neg (by omega)] at run
  step as ⟨i2, e2⟩
  split
  · rw [if_pos (by omega)] at run
    obtain ⟨y, r2, e1, e2⟩ := run_map.1 run
    cases e2
    step with side_follows W B hl e1 as ⟨res, r3, e3, e5⟩
    cases res <;> cases o <;> simp only [Matches] at e5
    · simp only [try_ok]
      exact spec_of_eq rfl ⟨e3, rfl, trivial, rfl⟩
    · simp only [try_err, residual, bind_tc_ok]
      exact spec_of_eq rfl ⟨e3, rfl, e5, rfl⟩
  rw [if_neg (by omega)] at run
  cases run
  exact spec_of_eq rfl ⟨rfl, rfl, trivial, rfl⟩

end Refine.Yedoma.Proof.Keygen
