import Graupel.Proof.SignTableAll
import Graupel.Proof.TwoSignTableAsked
open Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caller Caps Holder Plant Public coring gap hosting signing)
export Graupel (SlotField GeneratorSeed)
export Graupel.Reductions (toCore)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.Table
export Graupel.Proof.Sign.Table (State avg_comm avg_prod avg_then below beside core_step coring_eq lazy_sample lazy_swapped route run_via second_eq swapped via_forges via_via won)
end Graupel.Proof.Two.Sign.Table
noncomputable section
namespace Graupel.Proof.Two.Sign
namespace Table
open Classical Function Graupel.Proof.Games Common
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable (C : Caps) (E : Engine) (B : Caller E)

theorem avg_holder (rho : Key) (A : Mat) (F : Key → Mat → Holder → ℝ≥0∞) :
    avg (holder E rho A) (fun k => F k.pk.rho k.pk.A k) = avg (holder E rho A) (F rho A) := by
  simp only [holder, avg_then, avg_map, comp_def]
theorem core_eq : (core C E).chance ((toCore E).run B) = (table C E B fun _ => (unif GeneratorSeed).bind (beside E)).toReal := by
  have run (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) := congrArg (lazy (laws (Fixed.dist E) Mid.dist) · (fun _ => none))
    (run_via (fun z => (route P z).via (swapped E)) (h := hosting C (signing C E) (·.1.pk))
      (l := fun o s => (signing C E s.1).forges s.1.1.pk o s.2) (h' := Law.nest (toCore E).host (below C E))
      (l' := fun a s => second ((coring C E s.2.1).forges s.2.1.1.pk a s.2.2)) (fun s : State E => (P, s)) (core_step C E P)
      (fun a s => by rw [second, via_forges, via_forges, coring_eq, second_eq]; rfl) (B i) (k, Sign.Tries.start, ()))
  simp only [← via_via, lazy_swapped] at run
  rw [core, comp_on, chance_on]
  show (lazy (laws (Fixed.dist E) Mid.dist) (sample (holders E) >>= fun k => sample (unif GeneratorSeed) >>= fun K =>
    sample (unif (Key × (E.main.R × E.main.R) × E.sub.R × E.sub.R)) >>= fun x =>
      (B ⟨k.pk.rho, k.T, x.1, x.2.1.2, x.2.2.2⟩).serve (Law.nest (toCore E).host (below C E))
        (⟨k.pk.rho, x.1, k.pk.A, x.2.1.1, x.2.2.1⟩, (k, K), Sign.Tries.start, ()) >>= fun y =>
          second ((coring C E y.2.2.1).forges y.2.2.1.1.pk y.1 y.2.2.2)) (fun _ => none) true).toReal = _
  simp only [lazy_sample, run, holders, avg_then, avg_prod (α := Key), avg_prod (α := E.main.R × E.main.R), table, beside,
    avg_map, comp_def]
  refine congrArg _ (congrArg _ (funext fun rho => ?_))
  rw [avg_comm (unif Key)]
  refine congrArg _ (funext fun A => ?_)
  rw [avg_comm (unif Key)]
  refine Eq.trans ?_ (avg_holder E rho A fun rho A k => avg (unif Key) fun seed => avg (unif GeneratorSeed) fun K =>
    avg (unif _) fun r => avg (unif _) fun r' => won C E B rho seed A k (K, r, r'))
  exact congrArg _ (funext fun k => avg_comm ..)
end Table
end Graupel.Proof.Two.Sign
