import Graupel.Keygen.Quantum.Proof.Early.Caller
import Graupel.Keygen.Quantum.Proof.Early.Written
/-! # Both ends at fixed private functions -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Early
open Classical Function Common Common.Channels MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open _root_.Quantum (fixSide)
open Moulin.Engine (Setup Face After Rules Crs)
open Program.Fixed (prims desk pr_eq)
open scoped ENNReal
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (g : Cells Γ) (ρ : Rules G) (L : Limits) (K : After F α)
  (C : F.I × Crs G → MoulinUnaided.EngineWire.Code F Γ α)

instance : Countable Moulin.Engine.O :=
  (AdjoinRoot.powerBasis' (Moulin.Engine.cyc_monic (n := 16384) (by omega))).basis.equivFun.injective.countable
instance : (c : Lifted.Cell Γ.plan) → Countable c.Ans | .print .. | .pad .. | .toss .. | .crs _ => inferInstance

/-! ## The middle game -/
theorem mid_prims : (Env.random K.ν).Pr (midGameAt g ρ K C) = (win (gadgetsAt g) (prims ρ K C) (.init Γ)).toReal := by
  rw [pr_eq, midGameAt, mean_lawWith_seq, lawWith_constants, mean_map, prims, win_draw]
  refine congrArg _ (mean_congr _ fun s _ => ?_)
  rw [mean_lawWith_seq, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (ops ρ K s) (MoulinUnaided.EngineWire.verdict K) (gadgetsAt g) (under (ro K.ν) (midAt g ρ K s)) (fun a b => ((a.1, b), a.2)) (fun x a b => ?_)
    (fun x a b => ?_) _ (fun x a b => ?_) _ ((⟨[], [], 0⟩, y.1.2), y.2) (.init Γ)
  · simp only [under, midAt, mid, ops, lawWith_map, PMF.map_comp]; rfl
  · simp only [under, midAt, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [MoulinUnaided.EngineWire.verdict, mean_map]
theorem fixed_serve {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (f : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R β) (s : σ) : fixed f (p.serve h s) = lawWith (fun x s => fixed f (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind' f _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_caller : mean (fixed g (Prod.fst <$> (caller ρ K C).serve Lifted.ideal (.init _))) ind =
    win (gadgetsAt g) (prims ρ K C) (.init Γ) := by
  rw [show fixed g (Prod.fst <$> _) = (fixed g _).map Prod.fst from fixed_bind' g _ _, mean_map, fixed_serve]
  refine .symm (win_through (gadgetsAt g) (fun x z => fixed g (Lifted.ideal x z)) toTosses (fun z T => { z with toss := T })
    (fun x z T => ?_) _ (.init Γ) (.init _))
  cases x <;> simp only [gadgetsAt, forms, toTosses, gadgets, lawWith_sample, PMF.map_comp, PMF.pure_map] <;> (try split_ifs) <;>
    first | rfl | simp only [lawWith, PMF.pure_map, PMF.map_comp, PMF.map_bind, Tags.host] <;> first | rfl | simp_all [PMF.pure_map]

/-! ## The compiler -/
section
variable {Q Q' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (f : (z : Z) → V z)
def fixing : (x : Q ⊕ Z) → Prog Q R (Two R V x) | .inl x => call x | .inr z => pure (f z)
theorem fix_via (p : Prog (Q ⊕ Z) (Two R V) β) : fixSide f p = p.via (fixing f) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => rcases x with x | z; exacts [congrArg (Prog.ask x) (funext ih), ih _]
end
/-- The run of the compiler before its private functions are drawn. -/
def opened (B : Asker F Γ α) (x : F.I × Crs (naming L G).N) : Below F Γ α := let M := wide α F Γ L
  M.first x >>= fun y => (B y.1).serve M.host y.2 >>= fun r => M.last r.1 r.2
theorem run_eq (B : Asker F Γ α) : (compiler α F Γ L).run B = fun x => aside Raw.law (written (opened L B x)) := funext fun x => by
  refine congrArg (aside Raw.law) ?_
  rw [opened, written]
  erw [pure_bind, pure_bind, via_bind, via_serve]
  rfl
instance : (c : Lifted.Cell Γ.plan) → Countable (Raw c) | .print .. | .pad .. | .toss .. | .crs _ => inferInstance
theorem fixed_raw (f : (z : Lifted.Cell Γ.plan) → Raw z) (p : Prog (Lifted.Cell Γ.plan) Lifted.Cell.Ans β) :
    fixed f (p.via fun z => Raw.value z <$> call z) = fixed (fun z => Raw.value z (f z)) p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
theorem pr_raw (p : Prog (Lifted.Cell Γ.plan) Lifted.Cell.Ans Prop) :
    (Env.random Lifted.Cell.law).Pr p = (Env.random Raw.law).Pr (p.via fun z => Raw.value z <$> call z) := by
  rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random]
  exact congrArg (fun q : PMF Prop => (q True).toReal) (Hop.tables.1 _ _ _ _ _ _ Raw.law id Raw.value p injective_id raw_law).symm
theorem fix_move (S : Crs (naming L G).N) (W) (x : Move F Γ ⊕ Small Γ) (w z) :
    ((wiring L W x w).serve (compiling L S) z).via (fixing g) =
      ((asWhole x).serve (wire L W) w).serve (fun y z => fixSide g (compiling L S (.inl y) z)) z := by
  rcases x with m | ⟨p | m, i⟩
  · simp only [wiring, asWhole, serve_call, serve_via, via_serve, fix_via]
    exact congrArg (Prog.serve · _ z) (funext₂ fun y z => serve_call _ (Sum.inl y) z)
  all_goals
    simp only [asWhole, serve_map, serve_call, wire, fix_via]
    erw [serve_call]
    refine (congrArg _ (bind_pure_comp (fun r => ((r.1, w), r.2)) (compiling L S (.inr _) z))).trans ?_
    simp only [compiling, tossing, Lifted.ideal, part, inCells, via_map, Functor.map_map]
theorem fix_opened (B : Asker F Γ α) (x) : fixSide g (opened L B x) = compileAt g L (Program.Fixed.wired L (unparted B)) x := by
  have e := _root_.Quantum.Lifting.carried (G := Moulin.Engine.Move F ⊕ Lifted.Cell Γ.plan) (RG := Two Moulin.Engine.Move.Reply Lifted.Cell.Ans)
    (fun S (y : Move F Γ ⊕ Small Γ) (u : Desk G × (ℕ → Option ℕ) × Tables Γ) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (wiring L (base₀ S).W y u.1).serve (compiling L S) u.2) x.2 (B (x.1, base₀ x.2)) (desk L (base₀ x.2).W, fun _ => none, fresh Γ)
    fun a _ => pure a
  simp only [Functor.map_map] at e
  rw [fix_via, opened]
  erw [pure_bind, ← e]
  rw [compileAt, Program.Fixed.wired, serve_map, Functor.map_map, show unparted B (x.1, base₀ x.2) = (B (x.1, base₀ x.2)).via asWhole from rfl, serve_via,
    serve_serve_pair, Functor.map_map, via_bind, via_serve]
  simp only [via_map, fix_move]
  rfl
end Graupel.Keygen.Quantum.Early
