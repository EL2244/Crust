import Coordinator.DFaceB1
/-! Calls that end no process. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open Hon
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {b : Bat} {i : Place}

/-- Only the list of phases changes, and shapes stay. -/
def FbMild (Q R : SP) : Prop := ∃ ph, R = { Q with phases := ph } ∧ ((∀ φ ∈ Q.phases, Shape φ.I) → ∀ φ ∈ ph, Shape φ.I)
theorem FbMild.refl (Q : SP) : FbMild Q Q := ⟨_, rfl, id⟩
theorem FbMild.set {Q : SP} {φ ψ : RPhase} (t : Nat) (m : φ ∈ Q.phases) (e : ψ.I = φ.I) : FbMild Q { Q with phases := Q.phases.set t ψ } :=
  ⟨_, rfl, fun h x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) fun c => by rw [c, e]; exact h φ m⟩
theorem fb_at {Q : SP} {p : Nat} {x : RPhase × Nat} (h : phaseAt Q p = some x) : x.1 ∈ Q.phases :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h))
theorem fb_online {Q : SP} {cs k t φ x sum lk} (m : φ ∈ Q.phases) : FbMild Q (Spec.online o U Q cs k t φ x sum lk).2.1 := by
  unfold Spec.online
  dsimp only
  split
  · split
    · exact .refl _
    · split
      · exact .refl _
      · exact .set t m rfl
  · split
    · split
      · exact .refl _
      · exact .set t m rfl
    · exact .refl _
theorem fb_phase (Q : SP) (inp msg : Bytes) : FbMild Q (call o U Q .phase inp msg).2.1 := by
  unfold call
  dsimp only
  split
  · exact .refl _
  split
  case h_2 => exact .refl _
  next x _ _ _ e =>
  unfold steps
  dsimp only
  split
  · split
    · unfold opening; dsimp only; split <;> exact .refl _
    · exact .refl _
  split
  · split
    · unfold Spec.check; split <;> exact .refl _
    · exact .refl _
  split
  · exact .refl _
  split
  · exact fb_online (fb_at e)
  · exact .refl _
theorem fb_drop (Q : SP) (sh : ∀ φ ∈ Q.phases, Shape φ.I) (p : Nat) (r msg : Bytes) : FbMild Q (call o U Q .free (p :: 6 :: r) msg).2.1 := by
  unfold call
  dsimp only
  split
  · exact .refl _
  split
  case h_2 => exact .refl _
  next y _ e _ =>
  split
  case isFalse => exact .refl _
  have n : (nonces y.1.I).length ≤ 3 := by have := (sh _ (fb_at e)).2.2.1; simp [nonces]; omega
  unfold free
  dsimp only
  rw [if_pos (show 2 * (nonces y.1.I).length ≤ (p :: 6 :: r).getD 1 0 from show _ ≤ 6 by omega)]
  exact .set _ (fb_at e) rfl
theorem fb_begin (Q : SP) (c : Prop) [Decidable c] (inp msg : Bytes) : let R := (call o U Q (if c then .begin else .assist) inp msg).2.1
    R = Q ∨ ∃ φ sk, Shape φ.I ∧ R = { Q with unused := Q.unused.filter (· ∉ codesOf (inp.drop 32)), psk := sk, phases := Q.phases ++ [φ] } := by
  have k : ∀ cs k own ms I M, let R := (begin o U Q cs k own ms I M).2.1
      R = Q ∨ ∃ φ sk, Shape φ.I ∧ R = { Q with unused := Q.unused.filter (· ∉ I), psk := sk, phases := Q.phases ++ [φ] } := by
    intro cs k own ms I M
    unfold begin
    split
    · exact .inl rfl
    · next z => exact .inr ⟨_, _, (Classical.not_not.1 z).2.2.2.2.1, rfl⟩
  split <;> unfold call <;> dsimp only <;> split
  all_goals first | exact .inl rfl | skip
  all_goals split
  all_goals first | exact .inl rfl | skip
  all_goals split
  all_goals first | exact .inl rfl | exact k ..
theorem fb_codes {I : List Nat} (sh : Shape I) : ∀ c ∈ I, c < 2 ^ 16 := fun c hc => by
  have ne : I ≠ [] := List.ne_nil_of_mem hc
  have a := sh.2.2.2.2.1
  rw [← List.dropLast_concat_getLast ne, List.mem_append, List.mem_singleton] at hc
  rcases hc with m | m
  · have := sh.2.2.2.2.2.1 c m; omega
  · unfold phNo at a
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne, ← m] at a
    simp only [Option.getD_some] at a; omega
theorem fb_soft (B : Base o U s hon P b) {Q : SP} {x : Option SP} {c : Bytes} (h : Alive U s Q x)
    (e : c.head? = some 8 ∨ c = reqB s ∨ c = 11 :: phNo s.I :: 6 :: 0 :: zeros 45) : Alive U s Q (serveS o U s x i c).2 := by
  obtain ⟨R, rfl, up, sh, un⟩ := h
  have mild : ∀ R', FbMild R R' → Alive U s Q (some R') := fun R' ⟨_, a, c⟩ => ⟨_, rfl, by rw [a]; exact up, by rw [a]; exact c sh, by rw [a]; exact un⟩
  rcases e with e | rfl | rfl
  · refine mild _ ?_
    show FbMild R (call o U R (entryOf i c) _ _).2.1
    rw [entryOf, if_pos e]; exact fb_phase ..
  · obtain ⟨_, _, _, _, -, -, rd⟩ := B.sheet
    have k := fb_begin (o := o) (U := U) R (i.val ∈ asked (s.ms ++ s.I.flatMap (le 2))) (s.ms ++ s.I.flatMap (le 2)) s.M
    rw [List.drop_left' rd.req.1, (codesOf_enc (fb_codes rd.req.2.2.1)).1] at k
    show Alive U s Q (some (call o U R (if i.val ∈ asked (s.ms ++ s.I.flatMap (le 2)) then .begin else .assist) (s.ms ++ s.I.flatMap (le 2)) s.M).2.1)
    rcases k with k | ⟨φ, sk, k1, k⟩
    · rw [k]; exact mild _ (.refl _)
    · rw [k]
      exact ⟨_, rfl, up, fun ψ m => (List.mem_append.1 m).elim (sh ψ) fun z => List.mem_singleton.1 z ▸ k1,
        fun u a c => List.mem_filter.2 ⟨un u a c, decide_eq_true c⟩⟩
  · exact mild _ (fb_drop R sh ..)
end Threshold.Moulin.Out
