import Graupel.Proof.SignTableAsked
import Graupel.Proof.TwoSignTableRun
open Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caller Caps Holder Plant Public Rowed Top Tries asked hosting planted signing)
export Graupel (GeneratorSeed)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Table
export Graupel.Proof.Sign.Table (after asked_aside avg_le_of_sets avg_prod avg_then beside lazy_sample planted_eq route run_via tell via_call via_code via_forges via_sample via_self via_via won)
end Graupel.Proof.Two.Sign.Table
noncomputable section
namespace Graupel.Proof.Two.Sign
namespace Table
open Classical Function Graupel.Proof.Games Common
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {Q Z S α β : Type} {R : Q → Type} (C : Caps) (E : Engine) (B : Caller E)

theorem asked_tabled (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) (rows : Holder → Prog Q R (Rowed E))
    (law : S → Holder → PMF (Rowed E)) (h : ∀ s k (f : Rowed E → Prog Top (Sign.Top.Ans E) Bool),
      lazy (Top.dist E) (((rows k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Top.dist E) (f r) (fun _ => none) true) :
    (asked secret answer).chance (fun _ => (Reductions.tabled C E rows).run B ()) =
      (table C E B fun k => secret.bind (law · k)).toReal := by
  rw [table_bind]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  have run (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) :
      ((B i).serve (hosting C (planted C E (R := R)) (·.2.1.pk)) ((P, k), Sign.Tries.start, ()) >>= fun y =>
        (planted C E y.2.1).forges y.2.1.2.1.pk y.1 y.2.2).via (tell (answer s)) = (after C E B k i).via (route P) := by
    refine (congrArg _ (run_via (fun z => (route P z).via fun z => call (R := Two R (Sign.Top.Ans E)) (Sum.inr z))
      (h := hosting C (signing C E) (·.1.pk)) (l := fun o s => (signing C E s.1).forges s.1.1.pk o s.2)
      (h' := hosting C (planted C E) (·.2.1.pk)) (l' := fun o s => (planted C E s.1).forges s.1.2.1.pk o s.2)
      (fun s : (Holder × GeneratorSeed) × Tries E.Block × Unit => ((P, s.1), s.2))
      (fun x s => by simp only [hosting, Hop.via_map, via_code, planted_eq, Functor.map_map])
      (fun a s => by simp only [via_forges, planted_eq]) (B i) (k, Sign.Tries.start, ()))).trans ?_
    simp only [via_via, via_call, tell, via_self]
    rfl
  show lazy (Top.dist E) (Prog.via (R := Two R (Sign.Top.Ans E)) (tell (answer s)) ((sample (unif (Key × Key × Mat)) >>= fun t =>
    sample (holder E t.1 t.2.2) >>= fun k => (rows k).via (fun x => call (Sum.inl x)) >>= fun r =>
      pure ((⟨t.1, k.T, t.2.1, r.2.1.2, r.2.2.2⟩ : Public E), ((⟨t.1, t.2.1, t.2.2, r.2.1.1, r.2.2.1⟩ : Plant E), k, r.1),
        (Sign.Tries.start : Tries E.Block), ())) >>= fun y => (B y.1).serve (hosting C (planted C E) (·.2.1.pk)) y.2 >>= fun y =>
          (planted C E y.2.1).forges y.2.1.2.1.pk y.1 y.2.2)) (fun _ => none) true = _
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Hop.via_bind, via_sample, via_via, via_call, lazy_sample,
    table, avg_prod, tell, h]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A => congrArg _
    (funext fun k => congrArg _ (funext fun r => ?_)))))
  rw [won, ← run, Hop.via_bind]

theorem key_le {e : ℝ≥0∞} (h : ∀ X, chance (E.main.secret.map E.key) X ≤ chance (unif GeneratorSeed) X + e) :
    table C E B (rowed E false false) ≤ table C E B (fun _ => (unif GeneratorSeed).bind (beside E)) + e := by
  have := avg_le_of_sets h fun K => table_le_one C E B fun _ => beside E K
  rw [← table_bind, ← table_bind] at this
  refine le_trans (le_of_eq (congrArg _ (funext fun k => ?_))) this
  simp only [rowed, Rows.drawn, Bool.false_eq_true, if_false, PMF.bind_const, PMF.bind_map, comp_def, beside]
end Table
end Graupel.Proof.Two.Sign
