import Graupel.KeyChain.Statement
import Common.Tools.Law
import Common.Tools.Mean
/-! # A table that a distinguisher tells apart -/
noncomputable section
namespace Graupel.KeyChain
open Classical Common

/-- A key that is always zero, with no errors. -/
def weak : Plan (fun _ => ZMod 2) (fun _ => Unit) Unit := ⟨fun _ => pure (), fun _ _ => 0, fun _ => pure 0, fun _ _ => 0, fun _ _ => 0⟩

theorem law_ret (p : Prop) : Env.closed.law (pure p : Prog Empty (fun _ => Unit) Prop) = PMF.pure p := by
  simp [Env.law, Env.closed, Env.fixed, lawWith, pure, PMF.pure_map]

/-- The game can be won: the stored half of the weak table is zero. -/
theorem weak_is_told : tableAdv weak Env.closed 1 (fun l => pure (∀ r ∈ l, r.2.2 () = 0)) = 1 / 2 := by
  have pb {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
  have pp {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
  simp only [tableAdv, Env.Pr, Env.law_sample_seq, law_ret]
  simp only [run, stage, blank, weak, pb, pp, PMF.bind_bind, PMF.pure_bind, unif_prod, PMF.bind_map]
  simp [unif, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single (0 : Unit → ZMod 2) (fun b _ hb => if_neg fun h => hb (funext fun _ => h)) (by simp)]
  norm_num
end Graupel.KeyChain
