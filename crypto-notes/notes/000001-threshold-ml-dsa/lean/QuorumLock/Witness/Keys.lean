import QuorumLock.Proof.Opening.Keys
/-! # An instance of the opening

Four parties over the field of five elements, with `Φ(a, b) = 1 + b`. The corrupt party 3 sends the wrong row `2 + b`, and
every voter rejects it. -/
open Polynomial
namespace QuorumLock.Opening
instance fact5' : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def xi (i : Fin 4) : ZMod 5 := (i.val : ZMod 5) + 1
theorem xi_inj : Function.Injective xi := by decide
noncomputable def cI : Fin 3 → (ZMod 5)[X] := fun m => if m.val = 0 then C 1 + X else 0
noncomputable def rowsI (j : Fin 4) : (ZMod 5)[X] := if j = 3 then C 2 + X else C 1 + X
def rejI (_ j : Fin 4) : Prop := j = 3
instance : DecidableRel rejI := by unfold rejI; infer_instance
noncomputable instance decPassI : DecidableRel (fun (i : Fin 4) (v : ZMod 5) => v = (C 1 + X : (ZMod 5)[X]).eval (xi i)) :=
  fun _ _ => Classical.dec _

theorem row_cI (x : ZMod 5) : row cI x = C 1 + X := by
  simp [row, cI]
theorem wrongI (j : Fin 4) : rowsI j ≠ row cI (xi j) ↔ j = 3 := by
  rw [row_cI]; unfold rowsI
  split_ifs with h
  · simp only [h, iff_true]; intro e
    have := congrArg (Polynomial.eval 0) e; simp at this; exact absurd this (by decide)
  · simp [h]

theorem premises_met : Premises rejI 3 1 Finset.univ {3} (fun j => rowsI j ≠ row cI (xi j)) 1 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro j hj; rw [wrongI]; simpa using hj
  · intro i j _ hj; rw [wrongI] at hj; exact hj
  · intro j _ hj; rw [wrongI] at hj; subst hj; decide

def LI : List (Finset (Fin 4)) := [{0, 1, 3}, {0, 1, 2}]
theorem runI : Run rejI 3 1 Finset.univ LI := by
  refine .mk {0, 1, 3} {0, 1, 2} [{0, 1, 2}] (by decide) (by decide) ⟨.single ⟨by decide, 3, by decide, .inl rfl, by decide⟩,
    .inr (by decide)⟩ (.stop _ _ (by decide) (.test _ (by decide) (by decide) (by decide)))

/-- All premises of `FindsKeys` at this instance, in the order of the claim, for the checks `pass`. -/
def Met (pass : Fin 4 → ZMod 5 → Prop) : Prop :=
  Function.Injective xi ∧ (cI 0).natDegree ≤ 1 ∧ (∀ j, (rowsI j).natDegree ≤ 1) ∧
    Premises rejI 3 1 Finset.univ {3} (fun j => rowsI j ≠ row cI (xi j)) 1 ∧ 1 < 2 * 1 ∧ 1 ≤ 1 + 1 ∧ 2 * 1 < 3 ∧
    (∀ J ∈ LI, ∀ i ∈ (Finset.univ : Finset (Fin 4)), i ∉ ({3} : Finset (Fin 4)) → pass i ((interp J xi rowsI).eval (xi i)) →
      (interp J xi rowsI).eval (xi i) = (cI 0).eval (xi i)) ∧
    (∀ i ∈ (Finset.univ : Finset (Fin 4)), i ∉ ({3} : Finset (Fin 4)) → pass i ((cI 0).eval (xi i))) ∧
    Run rejI 3 1 Finset.univ LI

theorem met_of {pass : Fin 4 → ZMod 5 → Prop}
    (only : ∀ J ∈ LI, ∀ i, pass i ((interp J xi rowsI).eval (xi i)) → (interp J xi rowsI).eval (xi i) = (cI 0).eval (xi i))
    (own : ∀ i, pass i ((cI 0).eval (xi i))) : Met pass :=
  ⟨xi_inj, (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le),
    fun j => by unfold rowsI; split_ifs <;> exact (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le),
    premises_met, by decide, by decide, by decide, fun J hJ i _ _ => only J hJ i, fun i _ _ => own i, runI⟩

/-- `Met` leaves out no premise: the claim applies to it with no further input. -/
theorem found_of (claim : FindsKeys) {pass : Fin 4 → ZMod 5 → Prop} [∀ i v, Decidable (pass i v)] (h : Met pass) :
    LI.length + 1 ≤ 1 + 3 ∧ ∃ J ∈ LI, Kept 3 xi pass Finset.univ (interp J xi rowsI) ∧ interp J xi rowsI = C 1 + X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have h := claim (ZMod 5) (Fin 4) 3 1 1 (by decide) rejI Finset.univ {3} xi cI rowsI pass LI h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h.1, by simpa [cI] using h.2.1⟩

/-- **All premises of `FindsKeys` hold together** beside a wrong row, a run among them, and a test of the run keeps the
polynomial of the keys. -/
theorem keys_found : Met (fun i v => v = (C 1 + X : (ZMod 5)[X]).eval (xi i)) ∧ rowsI 3 ≠ row cI (xi 3) ∧
    LI.length + 1 ≤ 1 + 3 ∧
    (∃ J ∈ LI, Kept 3 xi (fun i v => v = (C 1 + X : (ZMod 5)[X]).eval (xi i)) Finset.univ (interp J xi rowsI) ∧
      interp J xi rowsI = C 1 + X) :=
  have h : Met (fun i v => v = (C 1 + X : (ZMod 5)[X]).eval (xi i)) :=
    met_of (fun _ _ _ hv => by simpa [cI] using hv) (fun _ => by simp [cI])
  ⟨h, (wrongI 3).2 rfl, found_of finds_keys_local h⟩

/-- Checks that also pass under a second key, the true key plus 1. -/
def loose (i : Fin 4) (v : ZMod 5) : Prop := v = 1 + xi i ∨ v = 2 + xi i
instance : DecidableRel loose := by unfold loose; infer_instance

theorem first_test (y : ZMod 5) : (interp {0, 1, 3} xi rowsI).eval y = 3 + y := by
  have h := fun m hm => sum_weight_pow {0, 1, 3} xi xi_inj.injOn m hm
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  simp only [interp, eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h0 h1 h2 ⊢
  simp only [rowsI, Fin.reduceEq, if_false, if_true, eval_add, eval_C, eval_X]
  generalize weight {0, 1, 3} xi 0 = a, weight {0, 1, 3} xi 1 = b, weight {0, 1, 3} xi 3 = c at h0 h1 h2 ⊢
  revert a b c y
  decide

/-- **The premises also hold for checks with a second key**, which no test of the run tries. -/
theorem keys_found_loose : Met loose ∧ (∀ i, loose i ((cI 0).eval (xi i) + 1)) ∧
    ∃ J ∈ LI, Kept 3 xi loose Finset.univ (interp J xi rowsI) ∧ interp J xi rowsI = C 1 + X := by
  have two : interp {0, 1, 2} xi rowsI = C 1 + X := by
    obtain ⟨J, hJ, -, e⟩ := keys_found.2.2.2
    simp only [LI, List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl
    · have := first_test 0
      rw [e] at this
      simp at this
      exact absurd this (by decide)
    · exact e
  have h : Met loose := met_of (fun J hJ i hp => by
    simp only [LI, List.mem_cons, List.not_mem_nil, or_false] at hJ
    rcases hJ with rfl | rfl
    · rw [first_test] at hp
      exact absurd hp (by revert i; decide)
    · rw [two]; simp [cI]) (fun i => .inl (by simp [cI]))
  exact ⟨h, fun i => .inr (by simp [cI]; ring), (found_of finds_keys_local h).2⟩

end QuorumLock.Opening
