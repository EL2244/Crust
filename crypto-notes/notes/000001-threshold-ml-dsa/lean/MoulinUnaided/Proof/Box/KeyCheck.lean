import MoulinUnaided.Proof.Box.KeyFact
import MoulinUnaided.Proof.Box.Stored
open Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {l : Log} {D : Duo G} {j : Party G} {key : StoredShare}

theorem Duo.plus_shares {u : Run G} (e : D.1.s.runs[key.run]? = some u) (k : u.Keying) (n : Noises G) : ∃ tk ψ ψq, ∀ j,
    (D.plus O n).sh key j = (D.1.s.held key.run j).1 + key.d + curve Moulin.Fp u.home (whole u.row (D.holder u.of).s tk) ψ j ∧
    (D.plus O n).sq key j = (D.1.s.held key.run j).2.1 + modq key.dq + curve Fq u.home (modq (D.holder u.of).s.1) ψq j := by
  refine ⟨(nth n u.of).tk, (nth n key.run).ψ, (nth n key.run).ψq, fun j => ?_⟩
  rw [State.sh, State.sq, Duo.plus_held O n e]
  cases u with
  | batch => exact k.elim
  | _ => exact ⟨add_right_comm _ _ _, add_right_comm _ _ _⟩
variable (ok : G.Ok) (F : D.Facts O) (M : D.book.Mine O l)
include ok F M
omit ok F M

def State.Unfit (O : Table) (s : State G) : Prop := ∃ of,
  (∃ x ∈ s.stored, ∃ y ∈ s.stored, x.2.of = of ∧ y.2.of = of ∧ (x.2.rho, x.2.T) ≠ (y.2.rho, y.2.T)) ∨
    ¬ ∃ k, ∀ x ∈ s.stored, x.2.of = of → x.2.run ∈ s.fair → s.Fit (O (.a x.2.rho)) x.2 k
theorem fixed_matrices (L : List (Party G × StoredShare)) :
    fixed O (L.mapM fun x : Party G × StoredShare => (x.2, ·) <$> (call (Moulin.Proof.Box.Ora.a x.2.rho) : Moulin.Proof.Box.X _)) =
      PMF.pure (L.map fun x => (x.2, O (.a x.2.rho))) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.mapM_cons, fixed_bind, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, ih, fixed_pure, List.map_cons]
theorem fixed_unfit (s : State G) : fixed O (unfit () s) true = if s.Unfit O then 1 else 0 := by
  simp only [unfit, fixed_bind, fixed_matrices, PMF.pure_bind, fixed_pure, PMF.pure_apply, eq_comm (a := true),
    decide_eq_true_eq, List.mem_map, exists_exists_and_eq_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    State.Unfit]
  congr
end MoulinUnaided.Box
