import Refine.AllLive.Proof.Padded
import Refine.AllLive.Proof.Party.Reveal
/-! # coordinator.rs: the checks that all steps share, Reveal and the seeds -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)

/-- The number of the first place below n at which p holds, from 1, or 0. -/
def firstAt (p : ℕ → Bool) (n : ℕ) : ℕ := ((List.range n).find? p).elim 0 (· + 1)
theorem firstAt_succ (p : ℕ → Bool) (n : ℕ) :
    firstAt p (n + 1) = if firstAt p n = 0 then (if p n then n + 1 else 0) else firstAt p n := by
  unfold firstAt
  rw [List.range_succ, List.find?_append]
  cases (List.range n).find? p <;> cases h : p n <;> simp [h]
theorem firstAt_le (p : ℕ → Bool) : ∀ n, firstAt p n ≤ n
  | 0 => le_rfl
  | n + 1 => by have := firstAt_le p n; rw [firstAt_succ]; split_ifs <;> omega
theorem owned_at (vs : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < vs.length) : (owned vs).getD j [] = bytes vs[j].val := by
  simp [owned, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
theorem owned_length (vs : List (alloc.vec.Vec U8)) : (owned vs).length = vs.length := by simp [owned]
/-- The step that notes place j as the first, if none was noted before. -/
theorem note_spec {β : Type} (first : U16) (j : Usize) (hj : j.val < 25) (k : U16 → β) {P : β → Prop}
    (h : ∀ y : U16, y.val = (if first.val = 0 then j.val + 1 else first.val) → P (k y)) :
    (if first = 0#u16 then do
      let f ← UScalar.cast .U16 j + 1#u16
      ok (k f) else ok (k first)) ⦃ P ⦄ := by
  split <;> rename_i c
  · have : (UScalar.cast .U16 j).val = j.val := by scalar_tac
    step as ⟨f, hf⟩
    exact h f (by rw [if_pos (by scalar_tac)]; omega)
  · exact (spec_ok _).2 (h _ (by rw [if_neg (by scalar_tac)]))
variable [X : all_live.Ext] {φ : Fns} {O : Oracles}

theorem misfit_spec (vs : Slice (alloc.vec.Vec U8)) (len : Usize) (h : vs.val.length ≤ 25) :
    coordinator.misfit vs len ⦃ j => j.val = (firstOff (owned vs.val) len.val).elim 0 (· + 1) ⦄ := by
  unfold coordinator.misfit coordinator.misfit_loop firstOff
  rw [owned_length]
  refine index_loop _ (fun n (f : U16) => f.val = firstAt (fun j => ((owned vs.val).getD j []).length ≠ len.val) n) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro j it it' f hj e hf
    have hj : j.val < vs.val.length := by simpa using hj
    unfold coordinator.misfit_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift]
    rw [firstAt_succ, ← hf, owned_at _ hj, bytes_length]
    split <;> rename_i c
    · step as ⟨v, hv⟩
      rw [← hv]
      split <;> rename_i d
      · have : (UScalar.cast .U16 j).val = j.val := by scalar_tac
        step as ⟨f', hf'⟩
        exact ⟨_, rfl, by rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]; omega⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (by scalar_tac), if_neg (by scalar_tac)]; scalar_tac⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac)]⟩
  · intro it it' f e hf
    unfold coordinator.misfit_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [firstAt] using hf⟩
theorem require_zero {j : U16} (h : j.val = 0) : coordinator.require j = ok (.Ok ()) := by
  unfold coordinator.require; rw [if_pos (by scalar_tac)]
theorem require_some {j : U16} {n : ℕ} (h : j.val = n + 1) : coordinator.require j = ok (.Err (.Party j)) := by
  unfold coordinator.require; rw [if_neg (by scalar_tac)]
omit X in
theorem blames {α : Type} {j : U16} {n : ℕ} (h : j.val = n + 1) : Refuses (.Err (.Party j) : Res α) (.party (n + 1)) :=
  ⟨_, rfl, congrArg Why.party h⟩
omit X in
theorem fits_of_none {vs : List Bytes} {len : ℕ} (h : firstOff vs len = none) {j : ℕ} (hj : j < vs.length) :
    (vs.getD j []).length = len := by
  simpa using List.find?_eq_none.1 h j (List.mem_range.2 hj)

theorem ready_spec (s : coordinator.Session) (g : group.Group) (stage : U8) (n : Usize) : coordinator.Session.ready s g stage n ⦃ res =>
    res = if s.stage.val = stage.val ∧ dig s.gid = dig g.gid ∧ n.val = g.row.n.val then .Ok () else .Err .Refused ⦄ := by
  have e : s.gid.val = g.gid.val ↔ dig s.gid = dig g.gid := (Rust.fixed_inj (by simp) (by simp)).symm
  unfold coordinator.Session.ready
  simp only [array_full, bind_tc_ok, slice_eq, to_slice_val, decide_eq_true_eq, e]
  split <;> rename_i c1
  · split <;> rename_i c2
    · step as ⟨m, hm⟩
      split <;> rename_i c3 <;> rw [spec_ok]
      · rw [if_pos ⟨by rw [c1], c2, by rw [c3, hm]⟩]
      · rw [if_neg fun h => c3 (UScalar.eq_of_val_eq (by rw [h.2.2, hm]))]
    · rw [spec_ok, if_neg fun h => c2 h.2.1]
  · rw [spec_ok, if_neg fun h => c1 (UScalar.eq_of_val_eq h.1)]
/-- Under the session's own group, the check is on the stage and the count alone. -/
theorem ready_own {r : Row} {s rec d g} (hs : IsDesk φ O r s rec d) (hg : IsGroup φ O g rec) (stage : U8) (n : Usize) :
    coordinator.Session.ready s g stage n ⦃ res =>
      res = if d.stage ≠ stage.val ∨ n.val ≠ r.N then .Err .Refused else .Ok () ⦄ := by
  refine spec_mono (ready_spec s g stage n) fun res h => ?_
  rw [h, hs.stage, hs.gid.1, hs.gid.2, hg.gid, hg.row.n]
  by_cases a : d.stage = stage.val <;> by_cases b : n.val = r.N <;> simp [a, b]

theorem desk_passed_claim : ∀ r ∈ rows, ∀ s rec d, IsDesk φ O r s rec d →
    coordinator.Session.impl.passed s ⦃ n => n.val = d.passed ⦄ := fun _ _ _ _ _ h => (spec_ok _).2 h.passed
theorem desk_foreign_claim : ∀ r ∈ rows, ∀ s rec d, IsDesk φ O r s rec d → ∀ r' ∈ rows, ∀ g rec',
    (links φ O r').group g rec' → gidOf φ O rec' ≠ d.gid → ∀ (ctx msg : Slice U8) (vs : Slice (alloc.vec.Vec U8)),
    coordinator.Session.reveal s g ctx msg ⦃ y => Refuses y.1 .refused ∧ IsDesk φ O r y.2 rec d ⦄ ∧
    coordinator.Session.revealed s g vs ⦃ y => Refuses y.1 .refused ∧ IsDesk φ O r y.2 rec d ⦄ ∧
    coordinator.Session.flagged s g vs ⦃ y => Refuses y.1 .refused ∧ IsDesk φ O r y.2 rec d ⦄ ∧
    coordinator.Session.responded s g vs ⦃ y => Refuses y.1 .refused ∧ IsDesk φ O r y.2 rec d ⦄ := by
  intro r _ s rec d hs r' _ g rec' hg ne ctx msg vs
  have hg : IsGroup φ O g rec' := hg
  have no (stage : U8) (n : Usize) : coordinator.Session.ready s g stage n ⦃ res => res = .Err .Refused ⦄ :=
    spec_mono (ready_spec s g stage n) fun res h => by rw [h, if_neg fun k => ne (by rw [← hg.gid, ← k.2.1, hs.gid.1])]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold coordinator.Session.reveal
    step as ⟨n, _⟩
    refine spec_bind (no _ _) fun y hy => ?_
    simp only [hy, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, hs⟩
  · unfold coordinator.Session.revealed
    refine spec_bind (no _ _) fun y hy => ?_
    simp only [hy, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, hs⟩
  · unfold coordinator.Session.flagged
    refine spec_bind (no _ _) fun y hy => ?_
    simp only [hy, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, hs⟩
  · unfold coordinator.Session.responded
    refine spec_bind (no _ _) fun y hy => ?_
    simp only [hy, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, hs⟩

variable (hX : Computes φ O)
include hX
theorem desk_reveal_claim : ∀ r ∈ rows, ∀ s rec d g, IsDesk φ O r s rec d → (links φ O r).group g rec → ∀ ctx msg : Slice U8,
    coordinator.Session.reveal s g ctx msg ⦃ y =>
    if d.stage ≠ 1 ∨ 256 ≤ ctx.length then Refuses y.1 .refused ∧ IsDesk φ O r y.2 rec d else
    Gives y.1 (fun out => bytes out.val = revealBytes d.cms d.sum) ∧
      IsDesk φ O r y.2 rec { d with stage := 2, mu := muOf φ O rec (bytes ctx.val) (bytes msg.val) } ⦄ := by
  intro r hr s rec d g hs hg ctx msg
  have hg : IsGroup φ O g rec := hg
  have ⟨_, _, n25⟩ := (tame hr).sizes
  have ⟨_, b11⟩ := (tame hr).bits
  have ⟨_, k805⟩ := (tame hr).K
  have big := usize_big
  have wr : 192 * r.bits * r.K ≤ 192 * 11 * 805 := Nat.mul_le_mul (by omega) k805
  unfold coordinator.Session.reveal
  refine spec_bind (parties_row hg.row) fun n hn => spec_bind (ready_own hs hg _ _) fun y hy => ?_
  by_cases c : d.stage ≠ 1
  · rw [if_pos (.inl c)] at hy
    simp only [if_pos (Or.inl c), hy, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, hs⟩
  rw [if_neg (fun h => h.elim c (· hn))] at hy
  simp only [hy, try_ok, bind_tc_ok]
  refine spec_bind (mu_spec hX hg ctx msg) fun y4 t4 => ?_
  split_ifs at t4 with c5
  · simp only [if_pos (Or.inr c5), t4, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, hs⟩
  obtain ⟨mu, rfl, hmu⟩ := t4
  have l1 : s.digests.val.length = 64 * r.N := by rw [← bytes_length, hs.digests, each_length]
  have l2 : s.sum.val.length = 192 * r.bits * r.K := by rw [← bytes_length, hs.sum, wrapsBytes_length]
  simp only [if_neg (not_or.2 ⟨c, c5⟩), try_ok, bind_tc_ok, vec_clone]
  refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun out ho => (spec_ok _).2 ⟨⟨_, rfl, ?_⟩, ?_⟩
  · show bytes out.val = _
    rw [ho, bytes_append, deref_val, hs.digests, hs.sum]; rfl
  · obtain ⟨e1, e2⟩ := hs.early (by omega)
    refine ⟨hs.gid, rfl, hs.digests, hs.sum, hmu, fun h => absurd h (by show ¬ 3 ≤ 2; omega), ?_, fun _ => ⟨e1, e2⟩, hs.few, hs.passed⟩
    have := hs.picks
    rw [e1] at this
    show List.Forall₂ _ s.picks.val d.asked
    rw [e1, List.forall₂_nil_right_iff.1 this]; exact .nil
theorem desk_revealed_claim : ∀ r ∈ rows, ∀ s rec d g, IsDesk φ O r s rec d → (links φ O r).group g rec →
    ∀ vs : Slice (alloc.vec.Vec U8), coordinator.Session.revealed s g vs ⦃ y =>
    if d.stage ≠ 2 ∨ vs.length ≠ r.N then Refuses y.1 .refused ∧ IsDesk φ O r y.2 rec d else
    match firstOff (owned vs.val) 48 with
    | some j => Refuses y.1 (.party (j + 1)) ∧ IsDesk φ O r y.2 rec d
    | none =>
      let sds : r.Party → Seed := fun j => part ((owned vs.val).getD j.val []) 0 48
      match firstFalseSeed φ O d.gid sds d.cms with
      | some j => Refuses y.1 (.party (j.val + 1)) ∧ IsDesk φ O r y.2 rec d
      | none => Gives y.1 (fun out => bytes out.val = seedsBytes sds) ∧ IsDesk φ O r y.2 rec { d with stage := 3, sds := sds } ⦄ := by
  intro r hr s rec d g hs hg vs
  have hg : IsGroup φ O g rec := hg
  have ⟨_, _, n25⟩ := (tame hr).sizes
  have big := usize_big
  unfold coordinator.Session.revealed coordinator.Session.revealed_loop
  refine spec_bind (ready_own hs hg _ _) fun y hy => ?_
  by_cases c : d.stage ≠ 2 ∨ vs.length ≠ r.N
  · rw [if_pos (by simpa using c)] at hy
    simp only [if_pos c, hy, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, hs⟩
  rw [if_neg (by simpa using c)] at hy
  have lv : vs.val.length = r.N := not_not.1 (not_or.1 c).2
  simp only [if_neg c, hy, try_ok, bind_tc_ok]
  refine spec_bind (misfit_spec vs _ (by omega)) fun j hj => ?_
  rw [show (48#usize : Usize).val = 48 from rfl] at hj
  cases off : firstOff (owned vs.val) 48 with
  | some n =>
    rw [off] at hj
    simp only [require_some hj, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨blames hj, hs⟩
  | none =>
  rw [off] at hj
  simp only [require_zero hj, try_ok, bind_tc_ok]
  refine spec_bind (index_loop _ (fun n (v : alloc.vec.Vec U8) => v.val.length = 48 * n ∧
    bytes v.val = (List.range n).flatMap fun j => (owned vs.val).getD j []) (fun v : alloc.vec.Vec U8 =>
      bytes v.val = (List.range r.N).flatMap fun j => (owned vs.val).getD j []) _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_) fun seeds hseeds => ?_
  · rintro i it it' v hi e ⟨l, b⟩
    have hi : i.val < vs.val.length := by simpa using hi
    have li := fits_of_none off (owned_length _ ▸ hi)
    rw [owned_at _ hi, bytes_length] at li
    unfold coordinator.Session.revealed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    refine spec_bind (extend_spec _ _ (by rw [deref_val, hu]; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hw, List.length_append, deref_val, hu]; omega
    · rw [hw, bytes_append, b, List.range_succ, List.flatMap_append, deref_val, hu]; simp [owned_at _ hi, -List.getD_eq_getElem?_getD]
  · rintro it it' v e ⟨_, b⟩
    unfold coordinator.Session.revealed_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [lv] using b⟩
  have es : bytes seeds.val = seedsBytes (r := r) fun j => part ((owned vs.val).getD j.val []) 0 48 := by
    rw [hseeds, seedsBytes, each, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun j _ => ?_
    have := fits_of_none off (j := j.val) (by rw [owned_length, lv]; exact j.isLt)
    rw [bs_part _ _ _ (by omega), List.drop_zero, List.take_of_length_le this.le]
  generalize (fun j : r.Party => part ((owned vs.val).getD j.val []) 0 48) = sds at es ⊢
  refine spec_bind (unopened_spec hX hr hg _ _ (by rw [deref_val]; exact hs.digests) (by rw [deref_val]; exact es)) fun k hk => ?_
  rw [hg.gid, ← hs.gid.2] at hk
  cases bad : firstFalseSeed φ O d.gid sds d.cms with
  | some n =>
    rw [bad] at hk
    simp only [require_some hk, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨blames hk, hs⟩
  | none =>
  rw [bad] at hk
  simp only [require_zero hk, try_ok, bind_tc_ok, vec_clone, spec_ok]
  obtain ⟨e1, e2⟩ := hs.early (by have := not_not.1 (not_or.1 c).1; omega)
  refine ⟨⟨_, rfl, es⟩, hs.gid, rfl, hs.digests, hs.sum, hs.mu, fun _ => es, ?_, fun _ => ⟨e1, e2⟩, hs.few, hs.passed⟩
  have := hs.picks
  rw [e1] at this
  show List.Forall₂ _ s.picks.val d.asked
  rw [e1, List.forall₂_nil_right_iff.1 this]; exact .nil
end AllLive.Tie
