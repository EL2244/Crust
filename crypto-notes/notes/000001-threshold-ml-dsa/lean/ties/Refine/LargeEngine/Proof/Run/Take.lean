import Refine.LargeEngine.Proof.Run.Take.States
/-! A party takes a reply. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof

namespace Reply
/-! ## The specification, test by test -/
section
variable {α β γ : Type}
theorem sure_ok (a : α) (f : α → Try β) : sure (.ok a) >>= f = f a := rfl
theorem sure_error (e : Abort) (f : α → Try β) : sure (.error e) >>= f = sure (.error e) := rfl
theorem need_eq (c : Prop) (e : Abort) : need c e = sure (if c then .ok () else .error e) := rfl
theorem sure_bind (x : Except Abort α) (g : α → Except Abort β) (f : β → Try γ) : sure (x >>= g) >>= f = sure x >>= fun a => sure (g a) >>= f := by
  cases x <;> rfl
theorem sure_if (c : Prop) [Decidable c] (x y : Except Abort α) (f : α → Try β) :
    sure (if c then x else y) >>= f = if c then sure x >>= f else sure y >>= f := by split <;> rfl
theorem drawn_run {x : Option α} {f : α → Try β} {y} (h : (drawn x >>= f).run = some y) : ∃ a, x = some a ∧ (f a).run = some y := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩
end
/-- What follows the sum of MACs. -/
def after (s : Party) (k : Keys) (σ : Stage) (b : Bytes) : Try Party := match σ with
  | .Deal | .Places => sure (slicesTest s b) >>= fun x => pure ({ s with points := x }.moved [])
  | .Notes => sure (notesTest s b) >>= fun _ => drawn (Proving.start s.plan s.points s.me (s.moved b).view) >>= fun c =>
      pure { s.moved b with prover := some c }
  | .Level l => sure (shownIn s.plan σ b) >>= fun sums =>
      drawn ((s.prover.getD []).takeLevel s.plan s.points s.me l.val (s.moved b).view sums) >>= fun y =>
        sure (if y.1 = true then .ok { s.moved b with prover := some y.2 } else .error .Test)
  | .Echo => pure (s.moved [])
  | .Form => sure (formTest s k b) >>= fun last =>
      pure { s.moved (b.take (listLen s.plan .Form - 32) ++ b.drop (listLen s.plan .Form)) with last }
  | .Blind => sure (shownIn s.plan σ b) >>= fun last => pure { s.moved b with last, note := s.view.take 32 }
  | .Last => sure (listTest s k .Last b) >>= fun slots => sure (if (s.prover.getD []).Passes (firstSlots s.plan slots) s.last then
      .ok { s with prover := none, drafts := [], points := s.points.map Vector.cut } else .error .Test)
  | .Over => throw .Order
theorem take_eq (s : Party) (k : Keys) (b : Bytes) :
    s.take k b = sure (sumTest s k (stage s.plan s.round) b) >>= fun _ => after s k (stage s.plan s.round) b := by
  unfold Party.take
  dsimp only
  generalize stage s.plan s.round = σ
  have key : ∀ f g : Unit → Try Party, f () = g () → (if s.round ≤ 2 ∨ σ = .Echo then
      need (32 ≤ b.length ∧ (2 < s.round → b.length = 32)) .Malformed >>= fun _ =>
        need (b.take 32 = macsFrom k (min (s.round - 1) 2) s.view) .Test >>= f else f ()) = sure (sumTest s k σ b) >>= g := fun f g e => by
    simp only [sumTest, need_eq, sure_if, sure_ok, sure_error, e]
    split_ifs <;> rfl
  refine key _ _ ?_
  cases σ <;> simp only [after, slicesTest, notesTest, formTest, listTest_last, need_eq, sure_bind, sure_if, sure_ok, sure_error]
  · split_ifs <;> rfl
  · congr 1; funext _; congr 1; funext _; split_ifs <;> rfl
  · simp only [listTest, listLen, sure_if, sure_error, reduceCtorEq, false_imp_iff, and_true]
    split_ifs <;> rfl
  · congr 1; funext _; unfold firstSlots; split_ifs <;> rfl

/-! ## The code, stage by stage -/
/-- What follows the sum of MACs before the last round. -/
def later (r : run.Run) (k : Keys) (σ : Stage) (b : Slice U8) : Result (core.result.Result Unit Abort × run.Run) := do
  let (o, r') ← run.Run.public r k σ b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch o
  match cf with
  | .Continue v =>
    let a ← macs.chain r.round r'.view (alloc.vec.Vec.deref v)
    run.Run.take_check { r' with view := a } σ r'.view b
  | .Break residual =>
    let o' ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
    ok (o', r')
variable [W : Fact Words64] {r : run.Run} {s : Party} (k : Keys) (b : Slice U8) (h : IsParty r s) (hs : s.Ready) (hb : b.val.length < 2 ^ 56)
  {y : Except Abort Party}
include h
theorem chain_spec (v : alloc.vec.Vec U8) :
    macs.chain r.round r.view (alloc.vec.Vec.deref v) ⦃ a => bytes a.val = (s.moved (bytes v.val)).view ⦄ :=
  spec_mono (Calls.macs.chain_spec _ _ _) fun a e => by rw [e, h.names.2.2.2.1, h.bytes.1, deref_val]; rfl
include hs
omit W in
theorem on_check (hr : s.plan.last.val < s.round) : Formed s.plan ∧ AreData (alloc.vec.Vec.deref r.points).val s.points ∧
    Stands s.plan s.points ∧ r.me.val < s.plan.terms.n.val := ⟨hs.plan.1, by simpa using h.points, hs.stands hr, h.names.2.1 ▸ hs.plan.2.1⟩
theorem later_notes (hr : s.round = s.plan.last.val + 1) (hy : (after s k .Notes (bytes b.val)).run = some y) :
    later r k .Notes b ⦃ o r' => Taken r s y o r' ⦄ := by
  have := rounds_eq s.plan
  simp only [later, run.Run.public, bind_assoc, bind_tc_ok, uncurry_apply_pair]
  step with take_notes_spec r s b h.names.1 h.names.2.1 hs.plan.1.terms hs.plan.2.1 h.bytes.2 as ⟨o, ho⟩
  obtain ⟨v, _, rfl, e, hv⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [after, e] at hy
  · obtain ⟨c, ec, hy⟩ := drawn_run hy
    obtain rfl : Except.ok _ = y := Option.some.inj hy
    simp only [branchOk, bind_tc_ok]
    step with chain_spec h v as ⟨a, ha⟩
    rw [hv] at ha
    obtain ⟨k1, k2, k3, k4⟩ := on_check h hs (by omega)
    simp only [run.Run.take_check, stageEq, decide_true, if_true, bind_tc_ok, h.names.1]
    step with (onCheck_holds W.out s.plan _ s.points r.me k1 k2 k3 k4).1 a r.without c (by rw [ha, h.names.2.1]; exact ec) as ⟨p, hp⟩
    rw [← h.names.1]
    exact after_check h hs (by omega) (by omega) ha h.bytes.2 (by rwa [show min _ _ = 0 by omega, ← h.names.2.1]) h.lists.2 (by omega) (by omega)
  · obtain rfl : Except.error x = y := Option.some.inj hy
    simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
theorem later_echo (hr : s.round + 3 = rounds s.plan) (hy : (after s k .Echo (bytes b.val)).run = some y) :
    later r k .Echo b ⦃ o r' => Taken r s y o r' ⦄ := by
  have := rounds_eq s.plan
  obtain ⟨x, c, e1, e2, hc⟩ := prover_some h hs (mt stage_over.1 (by omega)) (by omega)
  obtain rfl : Except.ok _ = y := Option.some.inj hy
  simp only [later, run.Run.public, bind_tc_ok, uncurry_apply_pair, branchOk]
  step with chain_spec h _ as ⟨a, ha⟩
  simp only [run.Run.take_check, stageEq, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, Party.moved, e1, e2]
  exact (spec_ok _).2 (after_check h hs (by omega) (by omega) ha h.bytes.2 (by convert unsent hc using 1; omega) h.lists.2 (by omega) (by omega))
include hb
theorem later_slices {σ : Stage} (hσ : σ = .Deal ∨ σ = .Places) (hr : s.round ≤ s.plan.last.val) (h32 : s.round ≤ 2 → 32 ≤ b.val.length)
    (hy : (after s k σ (bytes b.val)).run = some y) : later r k σ b ⦃ o r' => Taken r s y o r' ⦄ := by
  have := rounds_eq s.plan
  rcases hσ with rfl | rfl
  all_goals
    simp only [later, run.Run.public]
    step with take_slices_spec h hs (mt stage_over.1 (by omega)) b hb h32 as ⟨o, r', h1, ho⟩
    obtain ⟨v, x, rfl, e, hv, k1, k2, k3, k4⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [after, e] at hy
    · obtain rfl : Except.ok _ = y := Option.some.inj hy
      simp only [branchOk, bind_tc_ok]
      rw [show r'.view = r.view by rw [h1]]
      step with chain_spec h v as ⟨a, ha⟩
      rw [hv] at ha
      simp only [run.Run.take_check, stageEq, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
      exact (spec_ok _).2 (after_slices h hs hr h1 k1 k2 k3 k4 ha)
    · obtain rfl : Except.error x = y := Option.some.inj hy
      simp only [branchErr, fromErr, bind_tc_ok]
      exact (spec_ok _).2 ⟨by rw [h1], by rw [h1], rfl⟩
theorem later_level (l : Usize) (hl : l.val + s.plan.last.val + 2 = s.round) (hr : s.round + 3 < rounds s.plan)
    (hy : (after s k (.Level l) (bytes b.val)).run = some y) : later r k (.Level l) b ⦃ o r' => Taken r s y o r' ⦄ := by
  have := rounds_eq s.plan
  obtain ⟨x, c, e1, e2, hc⟩ := prover_some h hs (mt stage_over.1 (by omega)) (by omega)
  simp only [later, run.Run.public, to_vec_eq, bind_tc_ok, uncurry_apply_pair, branchOk]
  step with chain_spec h _ as ⟨a, ha⟩
  simp only [run.Run.take_check, stageEq, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
  step with shown_spec { r with view := a } (h.names.1 ▸ hs.plan.1) (.Level l) b hb as ⟨o, ho⟩
  rw [h.names.1] at ho
  obtain ⟨u, v, rfl, e, hu, hv⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [after, e] at hy
  · obtain ⟨z, ez, hy⟩ := drawn_run hy
    obtain rfl := Option.some.inj hy
    obtain ⟨k1, k2, k3, k4⟩ := on_check h hs (by omega)
    rw [show min _ _ = l.val by omega, ← h.names.2.1] at hc
    simp only [branchOk, bind_tc_ok, e1, h.names.1]
    step with ((onCheck_holds W.out s.plan _ s.points r.me k1 k2 k3 k4).2 x c l _ hc).2.1 hr (alloc.vec.Vec.deref u) v a z (by simpa using hu)
      (shown_level k1 hc.rings hv) (by rw [ha, h.names.2.1]; simpa only [e2, Option.getD_some, vec_mk_val] using ez) as ⟨o, p, ho, hp⟩
    rw [← h.names.1]
    by_cases g : z.1 = true <;> simp only [ho, g, if_true, if_false, Bool.false_eq_true, branchOk, branchErr, fromErr, bind_tc_ok]
    · exact (spec_ok _).2 (after_check h hs (by omega) (by omega) ha h.bytes.2 (by rwa [show min _ _ = l.val + 1 by omega, ← h.names.2.1])
        h.lists.2 (by omega) (by omega))
    · exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  · obtain rfl : Except.error x = y := Option.some.inj hy
    simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
theorem later_form (hk : Fit k) (hr : s.round + 2 = rounds s.plan) (hy : (after s k .Form (bytes b.val)).run = some y) :
    later r k .Form b ⦃ o r' => Taken r s y o r' ⦄ := by
  have := rounds_eq s.plan
  obtain ⟨x, c, e1, e2, hc⟩ := prover_some h hs (mt stage_over.1 (by omega)) (by omega)
  simp only [later, run.Run.public]
  step with take_form_spec r s k b h.names.1 hs.plan.1 h.bytes.1 hk h.lists.1 hs.listed hb as ⟨o, r', h1, ho⟩
  obtain ⟨u, v, rfl, e, k1, k2, k3⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [after, e] at hy <;> rw [h1]
  · obtain rfl : Except.ok _ = y := Option.some.inj hy
    simp only [branchOk, bind_tc_ok]
    step with chain_spec h u as ⟨a, ha⟩
    rw [k3] at ha
    simp only [run.Run.take_check, stageEq, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, Party.moved, e1, e2]
    exact (spec_ok _).2 (after_check h hs (by omega) (by omega) ha h.bytes.2 (by convert unsent hc using 1; omega) k1 (by omega)
      fun _ => shown_form k2)
  · obtain rfl : Except.error x = y := Option.some.inj hy
    simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
theorem later_blind (hr : s.round + 1 = rounds s.plan) (hy : (after s k .Blind (bytes b.val)).run = some y) :
    later r k .Blind b ⦃ o r' => Taken r s y o r' ⦄ := by
  have := rounds_eq s.plan
  obtain ⟨x, c, e1, e2, hc⟩ := prover_some h hs (mt stage_over.1 (by omega)) (by omega)
  simp only [later, run.Run.public, to_vec_eq, bind_tc_ok, uncurry_apply_pair, branchOk]
  step with chain_spec h _ as ⟨a, ha⟩
  simp only [run.Run.take_check, stageEq, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true, bind_tc_ok]
  step with shown_spec { r with view := a } (h.names.1 ▸ hs.plan.1) .Blind b hb as ⟨o, ho⟩
  rw [h.names.1] at ho
  obtain ⟨u, v, rfl, e, hu, hv⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [after, e] at hy
  · obtain rfl : Except.ok _ = y := Option.some.inj hy
    simp only [branchOk, bind_tc_ok, Party.moved, e1, e2]
    step as ⟨n, back, hn, hk⟩
    step as ⟨w, hw, lw⟩
    step as ⟨n', hn'⟩
    refine after_check h hs (by omega) (by omega) ha ?_ (by convert unsent hc using 1; omega) hu (fun _ => shown_blind hv) (by omega)
    rw [hk, Array.from_slice_val _ _ (by scalar_tac), hn', hw, ← h.bytes.1, ← bytes_take]
    simp [List.slice]
  · obtain rfl : Except.error x = y := Option.some.inj hy
    simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩

theorem taken (hp : ¬ s.Passed) (hk : Serve k s) (hy : (s.take k (bytes b.val)).run = some y) :
    run.Run.take r k b ⦃ o r' => Taken r s y o r' ⦄ := by
  have := round_small hs; have := hs.plan.1.last; have := hs.plan.2.2.1; have := h.names.2.2.2.1
  unfold run.Run.take
  step with ((ordered_holds W.out r.plan (h.names.1 ▸ hs.plan.1)).1 r.round).2.1 (by omega) as ⟨σ, hσ⟩
  rw [h.names.1, h.names.2.2.2.1] at hσ
  rw [take_eq, ← hσ] at hy
  step with take_sum_spec r s k σ b h.names.2.2.2.1 hs.plan.2.2.1 h.bytes.1 hk.1 as ⟨o, ho⟩
  obtain ⟨_, _, rfl, e, -⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [e] at hy
  swap
  · obtain rfl : Except.error x = y := Option.some.inj hy
    simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  have h32 : s.round ≤ 2 → 32 ≤ b.val.length := fun c => by
    by_contra d
    rw [sumTest, if_pos (.inl c), if_neg fun g => d (by simpa using g.1)] at e
    cases e
  rw [sure_ok] at hy
  simp only [branchOk, stageEq, bind_tc_ok, decide_eq_true_eq]
  split
  · subst ‹σ = .Last›
    step with take_list_spec r s k .Last b h.names.1 hs.plan.1 h.bytes.1 hk.1 h.lists.1 hs.listed as ⟨o, ho⟩
    obtain ⟨⟨u, len⟩, v, rfl, e, hu, -⟩ | ⟨x, rfl, e⟩ := matches_cases ho <;> rw [after, e] at hy
    · obtain rfl := Option.some.inj hy
      simp only [branchOk, bind_tc_ok, uncurry_apply_pair]
      rw [listTest_last] at e
      exact end_spec h hs (stage_last.1 hσ.symm) _ v (by simpa using hu) (hk.2.1 ▸ listTaken_shape e)
    · obtain rfl : Except.error x = y := Option.some.inj hy
      simp only [branchErr, fromErr, bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  show later r k σ b ⦃ _ ⦄
  obtain ⟨a, c⟩ | ⟨-, ⟨a, c⟩ | ⟨a, c⟩ | ⟨g, ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩⟩⟩ := stage_cases s.plan s.round <;>
    obtain rfl := hσ.trans c
  · exact later_slices k b h hs hb (.inl rfl) (by omega) h32 hy
  · exact later_slices k b h hs hb (.inr rfl) a h32 hy
  · exact later_notes k b h hs a hy
  · exact later_level k b h hs hb _ (by rw [Build.word_val (by omega)]; omega) a hy
  · exact later_echo k b h hs a hy
  · exact later_form k b h hs hb hk.1 a hy
  · exact later_blind k b h hs hb a hy
  · exact absurd rfl ‹_›
  · exact (hp c).elim
end Reply

theorem take_spec [Fact Words64] (r : run.Run) (s : Party) (k : Keys) (b : Slice U8) (h : IsParty r s) (hs : s.Ready) (hp : ¬ s.Passed)
    (hk : Serve k s) (hb : b.val.length < 2 ^ 56) (y : Except Abort Party) (hy : (s.take k (bytes b.val)).run = some y) :
    run.Run.take r k b ⦃ o r' => r'.plan = r.plan ∧ r'.round = r.round ∧ match y with
      | .ok x => o = .Ok () ∧ x.plan = s.plan ∧ x.me = s.me ∧ x.round = s.round ∧
          ∀ i : Usize, i.val = s.round + 1 → Primed { r' with round := i } { x with round := x.round + 1 }
      | .error e => o = .Err e ⦄ :=
  spec_mono (Reply.taken k b h hs hb hp hk hy) fun _ g => by cases y <;> exact g

end Refine.LargeEngine
