import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Up.Ground
open Classical Finset Function
open Graupel.Proof.Sign (Engine Caps)
variable {j : Party}

theorem sort_split {P : Finset Party} (m : j ∈ P) : P.sort = P.sort.filter (· < j) ++ j :: P.sort.filter (j < ·) := by
  have s := P.sortedLT_sort.pairwise
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a b.asymm) s ?_ ?_
  · simp only [List.pairwise_append, List.pairwise_cons, List.mem_filter, List.mem_cons, decide_eq_true_eq]
    exact ⟨s.filter _, ⟨fun _ u => u.2, s.filter _⟩, fun a u b v => v.elim (· ▸ u.2) fun v => u.2.trans v.2⟩
  · refine (List.perm_ext_iff_of_nodup (P.sort_nodup _) ?_).2 fun a => ?_
    · simp only [List.nodup_append, List.nodup_cons, List.mem_filter, List.mem_cons, decide_eq_true_eq]
      exact ⟨(P.sort_nodup _).filter _, ⟨fun u => lt_irrefl _ u.2, (P.sort_nodup _).filter _⟩,
        fun a u b v => v.elim (fun v => v ▸ u.2.ne) fun v => (u.2.trans v.2).ne⟩
    · simp only [List.mem_append, List.mem_filter, List.mem_cons, mem_sort, decide_eq_true_eq]
      rcases lt_trichotomy a j with u | rfl | u
      exacts [by simp [u, u.asymm, u.ne], by simp [m], by simp [u, u.asymm, u.ne']]
end Graupel.Proof.Up.Ground
