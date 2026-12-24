import Refine.LargeEngine.Proof.Run.Take.Classes
/-! All slices of a reply, and the vectors that are derived from them. -/
noncomputable section
namespace Refine.LargeEngine.Reply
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

/-- The vectors that stand after the slices of round r. -/
def Due (P : Plan) (r i : ℕ) : Prop := (nodeAt P i).ready.val ≤ r ∧ ¬ Derived (nodeAt P i).op
theorem made_in {P : Plan} (hP : Formed P) {i a : ℕ} (ha : a < P.steps.val.length)
    (h : (stepAt P a).out.val = i ∨ iotaOf (stepAt P a) = some i) :
    2 ≤ (nodeAt P i).ready.val ∧ ∃ x ∈ (classes P (nodeAt P i).ready.val).zipIdx, i ∈ newNodes P x.1 := by
  obtain ⟨h2, -, -, h0, k⟩ := hP.steps a ha
  have e : (nodeAt P i).ready = (stepAt P a).round := by
    unfold iotaOf at h
    cases e : (stepAt P a).kind <;> simp only [e, reduceCtorEq, or_false, Option.some.injEq] at h k
    · exact h ▸ k.2.2.2.1.2
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, k1, -, k2⟩ := k
      exact h.elim (· ▸ k1.2) (· ▸ k2.2)
    · exact h ▸ k.2.2.1.2
  obtain ⟨c, hc, hi⟩ := class_of ha h0
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
  rw [e]
  refine ⟨h2, (_, n), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hn), ?_⟩
  simp only [newNodes, List.mem_append, List.mem_map, List.mem_filterMap, exists_exists_and_eq_and]
  exact h.imp (⟨a, hi, ·⟩) (⟨a, hi, ·⟩)
theorem due_cases {P : Plan} (hP : Formed P) {i : ℕ} (hi : i < P.nodes.val.length) (h : ¬ Derived (nodeAt P i).op) :
    ((nodeAt P i).ready.val = 0 ∧ (nodeAt P i).op = .Given) ∨
    ((nodeAt P i).ready.val = 1 ∧ ((∃ k < P.pools.val.length, i ∈ drawnOf P k) ∨ i ∈ chosenAt P)) ∨
    2 ≤ (nodeAt P i).ready.val ∧ ∃ x ∈ (classes P (nodeAt P i).ready.val).zipIdx, i ∈ newNodes P x.1 := by
  obtain ⟨-, -, -, k⟩ := hP.nodes i hi
  cases e : (nodeAt P i).op <;> rw [e] at h k <;> first | exact (h trivial).elim | skip
  · exact .inr (.inl ⟨k.1, .inl ⟨_, k.2.2.elim (·.1) (·.2.1), by simp [drawnOf, hi, e]⟩⟩)
  · exact .inl ⟨k.1, rfl⟩
  · exact .inr (.inl ⟨k.1, .inr (by simp [chosenAt, hi, e])⟩)
  · exact .inr (.inr (made_in hP k.1 (.inl k.2.1)))
  · exact .inr (.inr (made_in hP k.1 (.inl k.2.1)))
  · obtain ⟨a, _, _, _, _, _, _, b, rfl⟩ := k
    exact .inr (.inr (made_in hP a (.inr (by simp [iotaOf, b]))))

variable [W : Fact Words64] {r : run.Run} {s : Party} {t : Text} {z : Taking} {calls round : ℕ} {p : ℕ → Prop}
theorem round_small (h : s.Ready) : s.round < 2 ^ 36 := by
  have := h.plan.2.2.2; have := levels_ok h.plan.1; have := Build.last_le s.plan; have := h.plan.1.mass
  unfold rounds at *; omega
theorem take_any_spec (hO : On r s) (hA : At s r t z calls p) (c : places.Class) (h : ClassOk s.plan round (classOf c)) (shift : Usize) (k : ℕ)
    (hk : shift.val = s.round + k) (hs : shift.val < 2 ^ 62) (hc : calls < 2 ^ 50) : run.Run.take_any r c shift t ⦃ o r' t' =>
      Done r s (s.takeClass z (classOf c, k)) (calls + 1) (fun j => p j ∨ j ∈ newNodes s.plan (classOf c)) () o r' t' ⦄ := by
  have hP := hO.ready.plan.1
  have e0 : c.steps.val[(0#usize : Usize).val]? = some (word ((classOf c).steps.headD 0)) := by
    have := h.some
    cases e : c.steps.val <;> simp_all [classOf, nats]
  have lt := (h.steps _ h.head).1
  have := Build.steps_le s.plan; have := hP.mass
  have ev : (word ((classOf c).steps.headD 0)).val = (classOf c).steps.headD 0 := Build.word_val (by omega)
  have k0 := (out_ok hP lt).lt
  unfold run.Run.take_any
  rw [Build.idx' e0, bind_tc_ok, hO.plan, Build.idx _ _ (ev.symm ▸ lt), bind_tc_ok, ← Build.stepAt_lt (ev.symm ▸ lt), ev]
  dsimp only
  rw [Build.idx _ _ k0, bind_tc_ok, ← Build.nodeAt_lt k0, Build.ringEq, bind_tc_ok]
  generalize e : (nodeAt s.plan _).ring = ρ
  cases ρ <;> simp only [reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true] <;>
    exact take_class_spec _ hO hA c h shift k hk hs hc e
theorem take_places_spec (hO : On r s) (hA : At s r t z calls p) (hc : calls < 2 ^ 49) : run.Run.take_places r t ⦃ o r' t' =>
    Done r s ((classes s.plan s.round).zipIdx.foldlM s.takeClass z) (calls + (classes s.plan s.round).length)
      (fun j => p j ∨ ∃ x ∈ (classes s.plan s.round).zipIdx, j ∈ newNodes s.plan x.1) () o r' t' ⦄ := by
  have := Build.steps_le s.plan; have := hO.ready.plan.1.mass; have := classes_length s.plan s.round; have := round_small hO.ready
  have := List.countP_le_length (p := fun x : Step => x.round.val = s.round) (l := s.plan.steps.val)
  have := Build.umax
  unfold run.Run.take_places
  step with ((ordered_holds W.out r.plan (hO.plan ▸ hO.ready.plan.1)).1 r.round).1 as ⟨v, hv⟩
  rw [hO.plan, hO.round] at hv
  have len : (classes s.plan s.round).length = v.val.length := by simp [← hv]
  unfold run.Run.take_places_loop
  refine exit_loop _ (fun i (y : run.Run × Text) => ∃ z', Sofar r s s.takeClass (classes s.plan s.round).zipIdx (fun x => newNodes s.plan x.1)
    z calls p i y.1 y.2 z') _ _ _ ⟨z, .zero hA⟩ ?_ ?_
  · rintro i it it' ⟨r', t'⟩ hi e ⟨z', h⟩
    have hi : i.val < v.val.length := by simpa using hi
    have hO' := hO.same h.1
    have := hO'.round
    dsimp only at this
    simp only [run.Run.take_places_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [Build.idx _ _ hi, bind_tc_ok]
    step as ⟨j, hj⟩
    step with take_any_spec hO' h.2.2 v.val[i.val] (class_ok (hv ▸ List.mem_map_of_mem (List.getElem_mem hi))) j i.val (by omega) (by omega)
      (by omega) as ⟨o, r'', t'', hd⟩
    obtain ⟨rfl, k⟩ | ⟨x, rfl, k⟩ := h.next (by simpa [len] using hi)
      (by simpa only [List.getElem_zipIdx, ← hv, List.getElem_map, Nat.zero_add] using hd)
    · simp only [branchOk, bind_tc_ok]
      exact (spec_ok _).2 (.inl ⟨_, rfl, k⟩)
    · simp only [branchErr, fromErr, bind_tc_ok]
      exact (spec_ok _).2 (.inr ⟨_, rfl, k _ _⟩)
  · rintro it it' ⟨r', t'⟩ e ⟨z', h⟩
    simp only [run.Run.take_places_loop.body, e, bind_tc_ok]
    rw [show (alloc.vec.Vec.len v).val = (classes s.plan s.round).zipIdx.length by simp [len]] at h
    exact (spec_ok _).2 ⟨_, rfl, h.done.mono (by simp) fun _ _ c => c⟩
theorem take_points_spec (hO : On r s) {l : Bits} (hA : At s r t (s.points, l) (callsBefore s.plan s.round) fun i =>
    (nodeAt s.plan i).ready.val < s.round ∧ (s.round = 1 → (nodeAt s.plan i).op = .Given)) : run.Run.take_points r t ⦃ o r' t' =>
      Done r s (s.takePoints l) (callsBefore s.plan (s.round + 1)) (Due s.plan s.round) () o r' t' ⦄ := by
  have hP := hO.ready.plan.1
  have := callsBefore_le s.plan s.round; have := hP.mass; have := hO.round; have := Build.pools_le s.plan
  unfold run.Run.take_points Party.takePoints
  split
  · have e : s.round = 1 := by scalar_tac
    rw [if_pos e]
    step with take_pools_spec hO hA (by omega) as ⟨o, r', t', h0⟩
    obtain ⟨h1, h2⟩ := h0
    obtain ⟨_, y, rfl, ey, -, h3⟩ | ⟨y, rfl, ey⟩ := matches_cases h2 <;> rw [ey]
    · simp only [branchOk, bind_tc_ok, ok_bind]
      refine spec_mono (take_chosen_spec (hO.same h1) h3 (by omega)) ?_
      rintro ⟨o, r'', t''⟩ h
      have h := Done.mono h (calls' := callsBefore s.plan (s.round + 1)) (q := Due s.plan s.round) (by simp [e, callsBefore]) fun i hi c => by
        have := c.1
        rcases due_cases hP hi c.2 with d | ⟨-, d | d⟩ | ⟨d, -⟩
        exacts [.inl (.inl ⟨by omega, fun _ => d.2⟩), .inl (.inr d), .inr d, by omega]
      exact ⟨h1.trans h.1, h.2⟩
    · simp only [branchErr, fromErr, bind_tc_ok]
      exact (spec_ok _).2 ⟨h1, rfl⟩
  · have e : s.round ≠ 1 := by scalar_tac
    have := hO.ready.plan.2.2.1
    rw [if_neg e]
    refine spec_mono (take_places_spec hO hA (by omega)) ?_
    rintro ⟨o, r', t'⟩ h
    refine Done.mono h (by rw [callsBefore_succ _ (by omega)]; exact Nat.add_le_add_left (classes_length ..) _) fun i hi c => ?_
    rcases c.1.lt_or_eq with d | d
    · exact .inl ⟨d, fun x => (e x).elim⟩
    · rcases due_cases hP hi c.2 with ⟨k, -⟩ | ⟨k, -⟩ | k
      exacts [by omega, by omega, .inr (d ▸ k.2)]
/-- The points after a round with slices. -/
def slicesTest (s : Party) (b : Bytes) : Except Abort (List Vector) :=
  s.takePoints (textOf (b.drop (if s.round ≤ 2 then 32 else 0))) >>= fun z =>
    if Spent z.2 then .ok (derive s.plan z.1 s.round) else .error .Malformed
theorem take_slices_spec (h : IsParty r s) (hs : s.Ready) (hp : ¬ s.Passed) (b : Slice U8) (hb : b.val.length < 2 ^ 56)
    (h32 : s.round ≤ 2 → 32 ≤ b.val.length) : run.Run.take_slices r b ⦃ o r' => Same r r' ∧ Matches (fun v x => v.val = [] ∧
      AreData r'.points.val x ∧ Filled s.plan x (fun i => (nodeAt s.plan i).ready.val ≤ s.round) ∧ TurnsOk s.plan.terms r'.turns ∧
        r'.turns.val.length ≤ 16 * callsBefore s.plan (s.round + 1)) o (slicesTest s (bytes b.val)) ⦄ := by
  have hO : On r s := ⟨h.names.1, h.names.2.1, h.names.2.2.2.1, h.drafts, hs, hp⟩
  have := hO.round
  unfold run.Run.take_slices slicesTest
  step as ⟨i, hi⟩
  have ei : i.val = if s.round ≤ 2 then 1 else 0 := by rw [hi]; by_cases c : s.round ≤ 2 <;> simp [c] <;> scalar_tac
  step as ⟨j, hj⟩
  have ej : j.val = if s.round ≤ 2 then 32 else 0 := by split at ei <;> simp [*]
  step as ⟨x, hx, lx⟩
  step with Calls.Text.of_spec x (by scalar_tac) as ⟨t, ht⟩
  rw [hx, bytes_drop, ej] at ht
  generalize textOf _ = l at ht ⊢
  step with take_points_spec hO (l := l) ⟨h.points, ht, h.turns, hs.points⟩ as ⟨o, r', t', h0⟩
  obtain ⟨h1, h2⟩ := h0
  obtain ⟨_, y, rfl, ey, -, h3⟩ | ⟨y, rfl, ey⟩ := matches_cases h2 <;> rw [ey]
  swap
  · simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨h1, rfl⟩
  simp only [branchOk, bind_tc_ok, ok_bind]
  step with Calls.Text.done_spec t' _ h3.text as ⟨o, ho⟩
  by_cases c : Spent y.2 <;> simp only [ho, c, if_true, if_false, branchOk, branchErr, fromErr, bind_tc_ok]
  swap
  · exact (spec_ok _).2 ⟨h1, rfl⟩
  have hO' := hO.same h1
  obtain ⟨u, back, eu, hu, hb⟩ : ∃ u back, lift (alloc.vec.Vec.deref_mut r'.points) = ok (u, back) ∧ u.val = r'.points.val ∧
    ∀ y : Slice base.Data, (back y).val = y.val := ⟨_, _, rfl, rfl, fun _ => rfl⟩
  simp only [eu, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (computed_holds.2 W.out r'.plan u y.1 r'.round (hO'.plan ▸ hs.plan.1) (hu ▸ h3.points)
    (by rw [hO'.plan, hO'.round]; exact h3.filled)) fun d ⟨k1, k2⟩ => (spec_ok _).2 ⟨h1.trans rfl, rfl, ?_⟩
  rw [hO'.plan, hO'.round] at k1 k2
  exact ⟨(hb d).symm ▸ k1, k2, h3.turns⟩

end Refine.LargeEngine.Reply
