import Graupel.Keygen.Joins.Proof.Engine.Plan
import Graupel.Keygen.Whole.Proof.IdealStart
/-! # Key generation before any later game: the choice of the reduction in the ideal game -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Begin
open Classical Finset Function Common _root_.Graupel.Keygen.Whole.Start
open _root_.Graupel.Keygen.Joins (After)
open IdealKeygen (Choice)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep Tamper.Short phi standIn prepare

variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {D α : Type} (F : After D α) (K : Party × Party → Key)
abbrev Now := Keygen.Joins.Ideal.Stage D × F.S
/-- The verdict of the ideal game. -/
def verdict (r : α × Now F) : Prog Oracle Oracle.Ans Prop := (r.2.1.Passes T N C ∧ ·) <$> F.last r.1 r.2.2
/-- The chance of a win if the ideal game answers p from the state u and the table t. -/
def chance (p : Below F α) (u : Now F) (t : Answers) : ℝ≥0∞ :=
  mean (lawWith (ro dist) (p.serve (below T N C F K) u >>= fun r => onOracle (verdict T N C F r)) t) fun r => ind r.1
theorem chance_sample {β : Type} (l : PMF β) (k : β → Below F α) (u t) :
    chance T N C F K (sample l >>= k) u t = mean l fun b => chance T N C F K (k b) u t := mean_bind ..
theorem chance_choice (c : Choice) (k : Option Halves → Below F α) (κ g t) :
    chance T N C F K (tell F (.choose c) >>= k) (.choosing κ, g) t = mean (c.draw κ) fun κ =>
      chance T N C F K (k (some (κ.table.bodiesSk, κ.table.bodiesOk))) (.naming κ, g) t := mean_bind ..

variable (A : Adversary T N C loads F)
/-- The run of the adversary after the first part of the reduction. -/
def running (y : Unit × Kit × Bool × Run) : Below F α := (A y.1).serve (toIdeal T N C loads F).host y.2 >>= fun r => pure r.1
theorem afterChoice_eq (P κ I R) : afterChoice T N C loads F A P κ I R K =
    chance T N C F K (running T N C loads F A ((), chosenKit P κ I R, false, (chosenKit P κ I R).lead.start N C R))
      (.naming (chosenKeys P κ I), F.init) P.opened := by
  refine congrArg (fun p => mean (lawWith (ro dist) p P.opened) fun r => ind r.1) (Eq.symm ?_)
  refine (congrArg (· >>= _) (serve_seq ..)).trans ((LawfulMonad.bind_assoc ..).trans (congrArg _ (funext fun r => ?_)))
  exact via_map ..
/-- What the reduction does with the reply to its choice. -/
def received (P : Public) (x : Prepared) (t : Vec 6 Fq) (b : Option Halves) : Below F (Unit × Kit × Bool × Run) :=
  let b : Halves := b.getD 0
  let L := standIn P x.toSeen (b + x.rests.rows + phi 0 P.table x.move 0) t
  sample Others.law >>= fun R => pure ((), ⟨P, x, b, R, L⟩, false, L.start N C R)
/-- The reduction from its public values on. -/
def chosen (P : Public) (t : Vec 6 Fq) : Below F α := sample (prepare P) >>= fun x =>
  (if h : (∀ k, |x.centre k| ≤ 1) ∧ x.seeds.map (fun v => seedOf (0, v)) = unif GeneratorSeed then
    tell F (.choose ⟨⟨x.centre, h.1⟩, x.seeds, h.2⟩) >>= received N C F P x t
  else pure none >>= received N C F P x t) >>= running T N C loads F A
theorem chance_chosen (valid : Valid) (P κ Γ w b) :
    chance T N C F K (chosen T N C loads F A P (image P.A κ.s)) (.choosing (dealt P κ Γ w b), F.init) P.opened =
    mean (ideal P κ.value) fun I => mean Others.law fun R => afterChoice T N C loads F A P κ I R K := by
  rw [chosen, chance_sample, ideal, mean_bind']
  refine mean_congr _ fun p hp => ?_
  obtain ⟨near, uniform⟩ := valid P p hp
  rw [dif_pos ⟨fun k => (near k).trans (by norm_num), uniform⟩, LawfulMonad.bind_assoc, chance_choice, mean_draw P κ p]
  simp only [mean_bind', mean_pure', afterChoice_eq]
  refine congrArg₂ mean rfl (funext fun Γ => congrArg₂ mean rfl (funext fun w => congrArg _ (funext fun e => ?_)))
  exact chance_sample ..
end Graupel.Keygen.Whole.Joins.Begin
