import Graupel.Keygen.Joins.Statement.Stores
import Graupel.Witness.RunBase
/-! # After the ideal key generation all stores come from one change -/
noncomputable section
namespace Graupel.Keygen.Joins.Stores
open Classical Finset Function Common Whole
open Graupel.Control (sure_bind sure_skip chance_zero)
variable {T N : ℕ} {C : Finset Party} {D : Type}

/-- All stores come from the one change. -/
def Single (K : Party × Party → Key) : Ideal.Stage D × List (Stored D) → Prop
  | (.storing κ d _, l) => ∀ y ∈ l, ∃ i ∈ honest N C, y = d.stored T N C κ K i
  | (_, l) => l = []
theorem single_serve {β : Type} {g K test} (p : Prog _ (Ideal.Call.Ans (ledger (D := D) test)) β) (u) (h : Single (T := T) (N := N) (C := C) K u) :
    Graupel.Control.Sure g (p.serve (Ideal.answer T N C _ call K) u) fun r => Single (T := T) (N := N) (C := C) K r.2 := by
  induction p generalizing u with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b u h
  | ask x k ih =>
    obtain ⟨s, l⟩ := u
    refine sure_bind.2 (Graupel.Control.Sure.mono (P := fun r => Single (T := T) (N := N) (C := C) K r.2) ?_ fun r => ih r.1 r.2)
    rcases x with x | z | c | d | i
    · exact x.elim
    · cases s <;> exact h
    · cases s
      exacts [fun _ _ => h, h, h]
    · cases s
      exacts [h, fun y m => absurd m ((show l = [] from h) ▸ List.not_mem_nil), h]
    · rcases s with _ | _ | ⟨κ, d, S⟩
      iterate 2 exact h
      by_cases c : i ∈ honest N C ∧ i ∉ S
      exacts [(congrArg (Single K) (if_pos c)).mpr (List.forall_mem_cons.2 ⟨⟨i, c.1, rfl⟩, h⟩), (congrArg (Single K) (if_neg c)).mpr h]
theorem ideal_zero (B) : Ideal.chance T N C (ledger (D := D) Differ) B = 0 := by
  refine chance_zero _ fun g => sure_bind.2 (sure_skip fun κ => sure_skip fun K => (single_serve _ (.choosing κ, []) rfl).mono ?_)
  rintro ⟨_, s, l⟩ h ⟨a, y, m, z, m', e⟩
  rcases s with _ | _ | ⟨κ, d, S⟩
  iterate 2 exact a
  obtain ⟨i, hi, rfl⟩ := h y m
  obtain ⟨j, hj, rfl⟩ := h z m'
  simp only [honest, mem_filter, mem_univ, true_and] at hi hj
  simp [Naming.stored, inside, hi, hj, min_comm, max_comm] at e
theorem apart_zero (B) : Ideal.chance T N C (ledger (D := D) (Apart T)) B = 0 := by
  refine chance_zero _ fun g => sure_bind.2 (sure_skip fun κ => sure_skip fun K => (single_serve _ (.choosing κ, []) rfl).mono ?_)
  rintro ⟨_, s, l⟩ h ⟨a, x, U, V, u, v, held, e⟩
  rcases s with _ | _ | ⟨κ, d, S⟩
  iterate 2 exact a
  have named (j) (m : j ∈ U ∪ V) : j ∈ honest N C ∧ x j = d.share C κ j := by
    obtain ⟨y, n, rfl, s⟩ := held j m
    obtain ⟨i, hi, rfl⟩ := h y n
    exact ⟨hi, s.symm⟩
  have key {W : Finset Party} (sub : W ⊆ U ∪ V) (w : #W = T) : ∑ j ∈ W, lagrange W j • x j = ringElement κ.ok :=
    (sum_congr rfl fun j m => by rw [(named j (sub m)).2]).trans (a.2.2 W (fun j m => (named j (sub m)).1) w)
  exact e ((key subset_union_left u).trans (key subset_union_right v).symm)
theorem agree_of (h : Links.Joins.Own.Carries) : Agree := fun T N C R J loads => h T N C R J loads _ _ _ fun B _ _ _ => (ideal_zero B).le
theorem fit_of (h : Links.Joins.Own.Carries) : Fit := fun T N C R J loads => h T N C R J loads _ _ _ fun B _ _ _ => (apart_zero B).le
end Graupel.Keygen.Joins.Stores
