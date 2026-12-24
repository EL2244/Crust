import Graupel.Proof.LastMessage.SignFirst
import Graupel.Proof.LastMessage.SignPlan
import Graupel.Proof.TwoSignTableAll
open Common.Hop Graupel.Proof.Sign
/-! # Graupel: the table becomes uniform, for a last step that reads no list -/
noncomputable section
namespace Graupel.Proof.Two.Sign.Blind.Table
export Graupel.Proof.Sign.Blind.Table (won)
end Graupel.Proof.Two.Sign.Blind.Table
namespace Graupel.Proof.Two.Sign.Blind.Table
export Graupel.Proof.Sign.Table (avg_comm avg_then lazy_call lazy_cells lazy_sample put_ne)
end Graupel.Proof.Two.Sign.Blind.Table
namespace Graupel.Proof.Two.Sign.Blind.Table
export Graupel.Proof.Two.Sign.Table (rowed drawn_fed)
end Graupel.Proof.Two.Sign.Blind.Table
namespace Graupel.Proof.Two.Sign.Blind.Table
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {Q Z S α β : Type} (C : Caps) (E : Engine) (B : Caller E)
/-- The chance of a win when K and the rows have the law rows. -/
def table (rows : Holder → PMF (Rowed E)) : ℝ≥0∞ := avg (unif Key) fun rho => avg (unif Key) fun seed => avg (unif Mat) fun A =>
  avg (holder E rho A) fun k => avg (rows k) (won C E B rho seed A k)
theorem table_bind (p : PMF S) (rows : S → Holder → PMF (Rowed E)) :
    table C E B (fun k => p.bind (rows · k)) = avg p fun s => table C E B (rows s) := by
  simp only [table, avg_then, avg_comm p]
theorem table_le_one (rows : Holder → PMF (Rowed E)) : table C E B rows ≤ 1 := by
  have one {γ : Type} (p : PMF γ) {F : γ → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
    (avg_le_avg fun a _ => h a).trans (avg_const p 1).le
  exact one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => PMF.coe_le_one _ _
theorem sign_eq : (sign C E).chance B = (table C E B (rowed E true true)).toReal := by
  rw [sign, chance_on, play, bind_map_left, start]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, lazy_sample, table]
  refine congrArg _ (congrArg _ (funext fun rho => congrArg _ (funext fun seed => ?_)))
  rw [lazy_call _ _ _ rfl]
  refine congrArg _ (funext fun A => ?_)
  rw [lazy_call _ _ _ (by simp [put_ne])]
  refine Eq.trans (b := avg (unif E.main.R) fun a => avg (unif E.sub.R) fun a' => avg (holder E rho A) fun k =>
    avg E.main.secret fun x => avg E.sub.secret fun x' => avg (E.main.body a x (E.pay x k.s k.γ)) fun b =>
      avg (E.sub.body a' x' (E.fed x k x')) fun b' => won C E B rho seed A k (E.key x, (a, b), a', b'))
    (congrArg _ (funext fun a => ?_)) ?_
  · rw [lazy_call _ _ _ (by simp [put_ne])]
    refine congrArg _ (funext fun a' => ?_)
    simp only [lazy_sample, won, ← lazy_cells]
    rfl
  · simp only [rowed, Rows.drawn, if_true, avg_then, avg_map, comp_def]
    simp only [avg_comm (unif E.sub.R), avg_comm (unif E.main.R) (holder E rho A),
      avg_comm (unif E.main.R) E.main.secret, avg_comm (unif E.main.R) E.sub.secret, avg_comm E.main.secret E.sub.secret]
end Graupel.Proof.Two.Sign.Blind.Table
namespace Graupel.Proof.Two.Sign.Blind.Table
export Graupel.Proof.Sign.Blind.Table (after won)
end Graupel.Proof.Two.Sign.Blind.Table
namespace Graupel.Proof.Two.Sign.Blind.Table
export Graupel.Proof.Sign.Table (asked_aside avg_le_of_sets avg_prod avg_then beside lazy_sample planted_eq route run_via tell via_call via_code via_forges via_sample via_self via_via)
end Graupel.Proof.Two.Sign.Blind.Table
namespace Graupel.Proof.Two.Sign.Blind
namespace Table
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {Q Z S α β : Type} {R : Q → Type} (C : Caps) (E : Engine) (B : Caller E)
theorem asked_tabled (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) (rows : Holder → Prog Q R (Rowed E))
    (law : S → Holder → PMF (Rowed E)) (h : ∀ s k (f : Rowed E → Prog Top (Sign.Top.Ans E) Bool),
      lazy (Top.dist E) (((rows k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Top.dist E) (f r) (fun _ => none) true) :
    (asked secret answer).chance (fun _ => (tabled C E rows).run B ()) =
      (table C E B fun k => secret.bind (law · k)).toReal := by
  rw [table_bind]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  have run (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) :
      ((B i).serve (hosting C (planted C E (R := R)) (·.2.1.pk)) ((P, k), Sign.Tries.start, ()) >>= fun y =>
        (planted C E y.2.1).forges y.2.1.2.1.pk y.1 (blank y.2.2)).via (tell (answer s)) = (after C E B k i).via (route P) := by
    refine (congrArg _ (run_via (fun z => (route P z).via fun z => call (R := Two R (Sign.Top.Ans E)) (Sum.inr z))
      (h := hosting C (signing C E) (·.1.pk)) (l := fun o s => (signing C E s.1).forges s.1.1.pk o (blank s.2))
      (h' := hosting C (planted C E) (·.2.1.pk)) (l' := fun o s => (planted C E s.1).forges s.1.2.1.pk o (blank s.2))
      (fun s : (Holder × GeneratorSeed) × Tries E.Block × Unit => ((P, s.1), s.2))
      (fun x s => by simp only [hosting, Hop.via_map, via_code, planted_eq, Functor.map_map])
      (fun a s => by simp only [via_forges, planted_eq]) (B i) (k, Sign.Tries.start, ()))).trans ?_
    simp only [via_via, via_call, tell, via_self]
    rfl
  show lazy (Top.dist E) (Prog.via (R := Two R (Sign.Top.Ans E)) (tell (answer s)) ((sample (unif (Key × Key × Mat)) >>= fun t =>
    sample (holder E t.1 t.2.2) >>= fun k => (rows k).via (fun x => call (Sum.inl x)) >>= fun r =>
      pure ((⟨t.1, k.T, t.2.1, r.2.1.2, r.2.2.2⟩ : Public E), ((⟨t.1, t.2.1, t.2.2, r.2.1.1, r.2.2.1⟩ : Plant E), k, r.1),
        (Sign.Tries.start : Tries E.Block), ())) >>= fun y => (B y.1).serve (hosting C (planted C E) (·.2.1.pk)) y.2 >>= fun y =>
          (planted C E y.2.1).forges y.2.1.2.1.pk y.1 (blank y.2.2))) (fun _ => none) true = _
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
end Graupel.Proof.Two.Sign.Blind
namespace Graupel.Proof.Two.Sign.Blind.Table
export Graupel.Proof.Sign.Blind.Table (won)
end Graupel.Proof.Two.Sign.Blind.Table
namespace Graupel.Proof.Two.Sign.Blind.Table
export Graupel.Proof.Sign.Table (State avg_comm avg_prod avg_then below beside core_step coring_eq lazy_sample lazy_swapped route run_via second_eq swapped via_forges via_via)
end Graupel.Proof.Two.Sign.Blind.Table
namespace Graupel.Proof.Two.Sign.Blind.Table
export Graupel.Proof.Two.Sign.Table (avg_holder)
end Graupel.Proof.Two.Sign.Blind.Table
namespace Graupel.Proof.Two.Sign.Blind
namespace Table
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Graupel (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable (C : Caps) (E : Engine) (B : Caller E)
theorem core_eq : (core C E).chance ((toCore E).run B) = (table C E B fun _ => (unif GeneratorSeed).bind (beside E)).toReal := by
  have run (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) := congrArg (lazy (laws (Fixed.dist E) Mid.dist) · (fun _ => none))
    (run_via (fun z => (route P z).via (swapped E)) (h := hosting C (signing C E) (·.1.pk))
      (l := fun o s => (signing C E s.1).forges s.1.1.pk o (blank s.2)) (h' := Law.nest (toCore E).host (below C E))
      (l' := fun a s => second ((coring C E s.2.1).forges s.2.1.1.pk a (blank s.2.2))) (fun s : State E => (P, s)) (core_step C E P)
      (fun a s => by rw [second, via_forges, via_forges, coring_eq, second_eq]; rfl) (B i) (k, Sign.Tries.start, ()))
  simp only [← via_via, lazy_swapped] at run
  rw [core, comp_on, chance_on]
  show (lazy (laws (Fixed.dist E) Mid.dist) (sample (holders E) >>= fun k => sample (unif GeneratorSeed) >>= fun K =>
    sample (unif (Key × (E.main.R × E.main.R) × E.sub.R × E.sub.R)) >>= fun x =>
      (B ⟨k.pk.rho, k.T, x.1, x.2.1.2, x.2.2.2⟩).serve (Law.nest (toCore E).host (below C E))
        (⟨k.pk.rho, x.1, k.pk.A, x.2.1.1, x.2.2.1⟩, (k, K), Sign.Tries.start, ()) >>= fun y =>
          second ((coring C E y.2.2.1).forges y.2.2.1.1.pk y.1 (blank y.2.2.2))) (fun _ => none) true).toReal = _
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
end Graupel.Proof.Two.Sign.Blind
