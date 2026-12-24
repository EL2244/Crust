import Graupel.LockHides.Proof.Box
/-! # The real and the ideal game are the first and the last hybrid -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {σ σ' : Type} {S : Setting} (G : Table S)
theorem has_real (T : Tables) (law) (B : Caller (Call.Reply S)) : Has ((real S law).chance B)
    fun G => worth (law.map fun s => (.start, s)) (bare G (outcome S 0)).serve B :=
  has_boxed T law (fun G k a q D => by
    simp only [told_bind, told_each, told_call, told_sample, each_pmf_pure, PMF.pure_bind, outcome]
    exact (if_neg (by simp)).symm) B
theorem has_ideal (T : Tables) (B : Caller (Call.Reply S)) : Has ((ideal S).chance B)
    fun G => worth (secrets.map fun s => (.start, s)) (bare G (outcome S 5)).serve B := by
  refine (has_boxed T (pure ()) (ans := fun a _ q _ => if a.delta q.v' = 0 ∧ a.rejected q.v' = 0 then masked S q 0 else unif _)
    (fun G k a q s => told_sample ..) B).congr fun G => ?_
  rw [worth, worth, avg_map, avg_map, pmf_pure, avg_pure]
  refine (avg_const secrets _).symm.trans (congrArg _ (funext fun D => ?_))
  exact val_proj (fin := fun b _ => indB b) (fun s : Attempts S Unit × (Fin 5 → LockSecret) => (s.1, ())) (fun _ _ => rfl)
    (bare_proj G (ans := fun a _ q _ => if a.delta q.v' = 0 ∧ a.rejected q.v' = 0 then masked S q 0 else unif _)
      (ans' := outcome S 5) (fun _ => ()) fun a F q D => outcome_five a F q D) (B ()) (.start, D)
end Graupel.Lock
