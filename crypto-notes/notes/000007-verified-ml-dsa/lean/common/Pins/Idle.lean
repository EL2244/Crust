import Signer.RedDef
import Orc.GenBaseA
/-! The reductions solve nothing by themselves: without a signature from the adversary all advantages are 0. -/
namespace MlDsa.Pins
open Skel Skel.Dist Signer Cover

theorem never {Q A α σ : Type} {T : Prog Q A α} (h : Rets (fun _ => False) T) (st : Step σ Q A) (s) (g) : (T.run st s).E g = 0 := by
  induction T generalizing s with
  | ret => exact h.elim
  | ask q k ih => rw [Prog.run, E_bind]; exact (E_congr _ fun r => ih _ (h _) _).trans (E_zero _)
  | coin d k ih => rw [Prog.run, E_bind]; exact (E_congr_supp fun b hb => ih b (h b hb) s).trans (E_zero _)
theorem never_out {Q A α : Type} {T : Prog Q A α} (h : Rets (fun _ => False) T) (S : Sys Q A) (p) : (T.out S).Pr p = 0 := by
  rw [Dist.Pr, Prog.out, E_map, E_bind]; exact (E_congr _ fun s => never h ..).trans (E_zero _)
theorem keeps {Q A Q' A' α τ : Type} {p : α → Prop} {T : Prog Q A α} (h : Rets p T) (f : τ → Q → Prog Q' A' (A × τ)) (t : τ) :
    Rets (fun r => p r.1) (T.via f t) := (Rets.via (I := fun _ => True) (fun _ _ _ => rets_true _) h trivial).mono fun _ a => a.1
theorem simulate_never {A : Adv} (h : Rets (·.2.2 = []) A) (x t) : Rets (fun _ => False) (simulate A x t) :=
  keeps (p := fun _ => False) ((keeps h _ _).bind fun r e => by
    have : Problems.sigW1 x.1 ⟨x.2.2, t⟩ r.1.2.2.nat = none := by rw [e]; exact if_neg fun n => absurd n.1 (by decide)
    unfold claim; rw [this]; split
    · next n => cases n
    · exact rets_fail _) _ _
theorem idle {ι : Type} (code tr) (A : Prog (Cmd × ι × Processor.Shell Entry) Ans Forgery) (h : Rets (·.2.2 = []) A) (g strong) :
    (reduceM code tr A g).adv strong = 0 := by
  have k := fun x t => simulate_never (A := one (fun e => Processor.opened (code e)) (Processor.through (toMachine tr) () A) g)
    ((keeps (p := fun o : Forgery => o.2.2 = []) ((keeps (p := fun o : Forgery => o.2.2 = []) ((keeps h _ _).map fun _ a => a) _ _).map
      fun _ a => a) _ _).map fun _ a => a) x t
  unfold reduceM
  generalize one _ _ g = B at k
  have a : Problems.advMLWE (hard B).dist = 0 := by
    have z : ∀ M t, ((hard B).dist M t).Pr id = 0 := fun M t => by
      refine never_out ?_ _ _
      exact fun x _ => (k x t).bind fun _ n => n.elim
    simp only [Problems.advMLWE, z, E_zero, Rat.sub_self]
  have b : Problems.succSTM (hard B).solve = 0 := by
    unfold Problems.succSTM
    refine (E_congr _ fun sb => (E_congr _ fun M => (E_congr _ fun t => never_out ?_ _ _).trans (E_zero _)).trans (E_zero _)).trans (E_zero _)
    refine Rets.bind (p := fun _ => False) ((keeps (p := fun _ => False) ?_ _ _).map fun _ n => n) fun _ n => n.elim
    exact fun x _ => (k x t).map fun _ n => n
  have c : succMSIS (hard B).short = 0 := by
    refine (E_congr _ fun M => never_out ?_ _ _).trans (E_zero _)
    exact fun s _ x _ => (k x _).map fun _ n => n
  rw [Red.adv, a, b, c]; simp
end MlDsa.Pins
