import Refine.Nunatak.Proof.Party.End
import Refine.Nunatak.Proof.Party.Drop
import Refine.Nunatak.Proof.Party.Forget
/-! # A party gives up its session and its batch -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

variable {O : Oracles} {K : Keys} {p : Party} {x : nunatak.party.Party} {N : Notes} {st : MState}
/-- The batch in work ends. -/
theorem end_batch_tracks (h : Tracks O K p x N st) : nunatak.party.Party.end_batch x ⦃ x' => Same x x' ∧
    x'.preparing = none ∧ x'.signing = x.signing ∧ Tracks O K p x' (N.upd p Note.endBatch) st ⦄ := by
  refine WP.spec_mono (end_batch_spec x) fun x' ⟨a, b, c⟩ => ?_
  have w := h.work none
  have d : drops x = (N.party p).working.bind (·.drops) := by rw [drops, h.1.marks.2.2]
  have rest : { x' with nonces := x.nonces } = { x with preparing := none } := by rw [← c, ← a]
  refine ⟨by rw [← c]; exact ⟨rfl, rfl, rfl, rfl⟩, a, by rw [← c], ?_⟩
  rcases e : drops x with _ | plan <;> rw [e] at b d
  · obtain rfl : x' = { x with preparing := none } := by rw [← rest, ← vec_ext (a := x'.nonces) (b := x.nonces) b]
    simp only [Notes.upd, Note.endBatch, ← d]; exact w
  · have := (w.dropPlan (x' := x') b rest).1
    rw [upd_upd] at this
    simp only [Notes.upd, Note.endBatch, ← d]; exact this
theorem abandon_tracks (h : Tracks O K p x N st) : nunatak.party.Party.abandon x ⦃ x' => Same x x' ∧ x'.preparing = none ∧
    Tracks O K p x' (N.upd p fun n => n.finish.endBatch.forget) (st.endSession p) ⦄ := by
  unfold nunatak.party.Party.abandon
  step with end_session_tracks h as ⟨x₁, l, _, t⟩
  step with end_batch_tracks t as ⟨x₂, s, e, _, t₂⟩
  refine WP.spec_mono (forget_tracks t₂) fun x' ⟨a, b, c⟩ => ⟨(l.same.1.trans s).trans a, b.trans e, ?_⟩
  rwa [upd_upd, upd_upd] at c
theorem calls_abandon (h : Tracks O K p x N st) : nunatak.party.Party.abandon x ⦃ x' => Same x x' ∧ x'.preparing = none ∧
    Follows O K p (abandon p) N st (fun _ _ => True) (.Ok ()) x' fun _ => True ⦄ :=
  WP.spec_mono (abandon_tracks h) fun _ ⟨a, b, c⟩ => ⟨a, b, .ok (), _, _,
    (yields_iff _ _ _ _ _ _ _).2 (sem_abandon _ _ _ _ (alone_abandon K p)), trivial, c, trivial⟩
theorem discard_loop_spec (v : alloc.vec.Vec nunatak.party.NonceMark) (roles : nunatak.Roles) :
    nunatak.party.Party.discard_loop ⟨0#usize, v.len⟩ v roles ⦃ w =>
      w.val = v.val.map fun m => if m.roles = roles then { m with spent := true } else m ⦄ := by
  unfold nunatak.party.Party.discard_loop
  refine index_loop (fun y : Span × alloc.vec.Vec nunatak.party.NonceMark => nunatak.party.Party.discard_loop.body roles y.1 y.2)
    (fun i w => w.val = (v.val.take i).map (fun m => if m.roles = roles then { m with spent := true } else m) ++ v.val.drop i)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w hi en hw
    have hi : i.val < v.val.length := by simpa using hi
    have lw : w.val.length = v.val.length := by simp [hw]; omega
    have ey : w.val[i.val] = v.val[i.val] := by simp only [hw]; rw [List.getElem_append_right (by simp)]; simp [hi.le]
    simp only [nunatak.party.Party.discard_loop.body, en, bind_tc_ok, roles_eq, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index]
    step as ⟨m, hm⟩
    rw [ey] at hm
    subst hm
    step with vec_change w i (by omega) as ⟨m₂, back, _, e1⟩
    have e1 := e1 fun m => { m with spent := m.spent || decide (v.val[i.val].roles = roles) }
    refine ⟨_, rfl, ?_⟩
    rw [e1, ← set_eq_modify _ _ (by omega), ey, hw, List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hi,
      List.set_append_right _ _ (by simp), List.length_map, List.length_take, min_eq_left hi.le, Nat.sub_self,
      List.set_cons_zero, List.map_append, List.append_assoc]
    by_cases c : v.val[i.val].roles = roles
    · simp [c]
    · simp only [c, decide_false, Bool.or_false, List.map_singleton, if_false, List.singleton_append]
  · intro it it' w en hw
    simp only [nunatak.party.Party.discard_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hw⟩
theorem session_under_eq (h : Tracks O K p x N st) (roles : nunatak.Roles) :
    nunatak.party.Party.session_under x roles = ok (decide (∃ s ∈ (N.party p).session, s.roles = roles)) := by
  have s := h.1.session
  unfold nunatak.party.Party.session_under
  split at s
  · rename_i y z hy hz
    simp [hy, hz, roles_eq, s.notes.2.2.1]
  · rename_i hy hz; simp [hy, hz]
  · exact s.elim
theorem batch_under_eq (roles : nunatak.Roles) :
    nunatak.party.Party.batch_under x roles = ok (decide (∃ w ∈ working x, w.roles = roles)) := by
  unfold nunatak.party.Party.batch_under working
  cases x.preparing with
  | none => simp
  | some y => cases y <;> simp [plan_of_eq, planOf, roles_eq, workOf]
/-- The session ends if it runs under these roles. -/
theorem session_part (h : Tracks O K p x N st) (roles : nunatak.Roles) {α : Type} (k : Run α) :
    ∃ x₁ N₁ s₁, (if decide (∃ s ∈ (N.party p).session, s.roles = roles) = true then nunatak.party.Party.end_session x
      else ok x) = ok x₁ ∧ Same x x₁ ∧ x₁.preparing = x.preparing ∧ Tracks O K p x₁ N₁ s₁ ∧
      sem (alone K) (if ∃ s ∈ (N.party p).session, s.roles = roles then endSession p >>= fun _ => k else k) N st =
        sem (alone K) k N₁ s₁ := by
  by_cases c : ∃ s ∈ (N.party p).session, s.roles = roles
  · obtain ⟨x₁, e, l, -, t⟩ := WP.spec_imp_exists (end_session_tracks h)
    exact ⟨x₁, _, _, by rw [if_pos (decide_eq_true c), e], l.same.1, l.same.2, t,
      by rw [if_pos c, sem_bind_ok _ _ _ (sem_endSession _ _ _ _ (alone_abandon K p))]⟩
  · exact ⟨x, N, st, by rw [if_neg (by simpa using c)], ⟨rfl, rfl, rfl, rfl⟩, rfl, h, by rw [if_neg c]⟩
/-- The batch in work ends if it runs under these roles. -/
theorem batch_part (h : Tracks O K p x N st) (roles : nunatak.Roles) :
    ∃ x₁, (if decide (∃ w ∈ working x, w.roles = roles) = true then nunatak.party.Party.end_batch x else ok x) = ok x₁ ∧
      Same x x₁ ∧ x₁.preparing = (if ∃ w ∈ working x, w.roles = roles then none else x.preparing) ∧
      Tracks O K p x₁ (N.upd p fun n => if ∃ w ∈ n.working, w.roles = roles then
        { (n.working.bind (·.drops)).elim id dropPlan n with working := none } else n) st := by
  have hw := h.1.marks.2.2
  by_cases c : ∃ w ∈ working x, w.roles = roles
  · obtain ⟨x₁, e, s, a, -, t⟩ := WP.spec_imp_exists (end_batch_tracks h)
    refine ⟨x₁, by rw [if_pos (decide_eq_true c), e], s, by rw [if_pos c, a], ?_⟩
    rw [hw] at c
    simp only [Notes.upd, if_pos c]; exact t
  · refine ⟨x, by rw [if_neg (by simpa using c)], ⟨rfl, rfl, rfl, rfl⟩, by rw [if_neg c], ?_⟩
    rw [hw] at c
    simp only [Notes.upd, if_neg c, update_eq_self]; exact h
theorem calls_discard (h : Tracks O K p x N st) (roles : nunatak.Roles) : nunatak.party.Party.discard x roles ⦃ x' =>
    Same x x' ∧ x'.preparing = (if ∃ w ∈ working x, w.roles = roles then none else x.preparing) ∧
      Follows O K p (discard p roles) N st (fun _ _ => True) (.Ok ()) x' fun _ => True ⦄ := by
  obtain ⟨x₁, N₁, s₁, e₁, a₁, b₁, t₁, y₁⟩ := session_part h roles (do
    change p fun n => if ∃ w ∈ n.working, w.roles = roles then
      { (n.working.bind (·.drops)).elim id dropPlan n with working := none } else n
    change p fun n => Note.forget { n with
      nonces := n.nonces.map fun m => if m.roles = roles then { m with spent := true } else m })
  obtain ⟨x₂, e₂, a₂, b₂, t₂⟩ := batch_part t₁ roles
  have w : working x₁ = working x := by rw [working, working, b₁]
  unfold nunatak.party.Party.discard
  rw [session_under_eq h, bind_tc_ok, e₁, bind_tc_ok, batch_under_eq, bind_tc_ok, e₂, bind_tc_ok]
  step with discard_loop_spec x₂.nonces roles as ⟨v, hv⟩
  obtain ⟨t₃, a₃⟩ := t₂.spendRoles (x' := { x₂ with nonces := v }) hv rfl
  refine WP.spec_mono (forget_tracks t₃) fun x' ⟨a, b, c⟩ => ⟨((a₁.trans a₂).trans a₃).trans a,
    by rw [b, ← w, ← b₁]; exact b₂, .ok (), _, _, (yields_iff _ _ _ _ _ _ _).2
      (((sem_bind_ok _ _ _ (sem_me ..)).trans y₁).trans ((sem_bind_ok _ _ _ (sem_change' ..)).trans (sem_change' ..))),
    trivial, ?_, trivial⟩
  rwa [upd_upd] at c

end Refine.Nunatak
