import Ogive.Proof.Core.Base
import AllLive.Proof.Box.Whole
import Common.Tools.Prog
import Common.Tools.Law
/-! # The simulator on the true image is the distinguisher on a real sample -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open scoped ENNReal
variable {ρ : Row} {M : Model ρ}

section
variable (h : Bytes → P Out) (A : Mat) (r : M.Rest) (star : Vec 6 Fq) (k : M.Kind) (x : M.Known) (off : ρ.Wrap)
theorem via_elim {α β : Type} (o : Option α) (p : P β) (f : α → P β) : (o.elim p f).via h = o.elim (p.via h) fun a => (f a).via h := by
  cases o <;> rfl
theorem via_read (σ : Sim.State M) (y : Bytes) : (Sim.read call σ y).via h = Sim.read h σ y := by
  unfold Sim.read; cases σ.written y <;> simp only [Option.elim, Common.via_call, Common.via_pure]
theorem via_again (u : Vec 5 ℤ) (n : ℕ) : (Sim.again A call r star k x off u n).via h = Sim.again A h r star k x off u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Sim.again, Common.via_bind, Common.via_sample, Common.via_call, Common.via_ite, Common.via_pure, via_elim,
      Common.via_each, Common.via_map, ih]
theorem via_plan : (Sim.plan A call r star k x off).via h = Sim.plan A h r star k x off := by
  simp only [Sim.plan, Row.pickOn, Common.via_bind, Common.via_sample, Common.via_call, Common.via_ite, Common.via_pure, via_elim,
    Common.via_each, Common.via_map, via_again]
theorem via_answer (img : M.Rest → Vec 6 Fq) (c : Call M) (σ : Sim.State M) :
    (Sim.answer A call img c σ).via h = Sim.answer A h img c σ := by
  cases c with
  | hash y => simp only [Sim.answer, Common.via_map, via_read]
  | deal r => rfl
  | toss k => simp only [Sim.answer]; split_ifs <;> simp only [Common.via_map, Common.via_sample, Common.via_pure]
  | complete j off =>
    simp only [Sim.answer]
    split
    · simp only [Common.via_map, via_plan]
    · rfl
  | place j mu => rfl
  | release j => rfl
theorem via_last (a : Rho × Mat) (o : Bytes × Sig) (σ : Sim.State M) : (Sim.last call a o σ).via h = Sim.last h a o σ := by
  simp only [Sim.last, forged, via_elim, Common.via_bind, Common.via_pure, Common.via_map, via_accepts', via_digest', via_read]
/-- The run of a caller against the simulator with the image b. -/
def simRun (h : Bytes → P Out) (a : Rho × Mat) (b : Vec 6 Fq) (p : Prog (Call M) Call.Reply (Bytes × Sig)) (σ : Sim.State M) : P Bool :=
  p.serve (Sim.answer a.2 h fun _ => b) σ >>= fun y => Sim.last h a y.1 y.2
theorem via_simRun (a : Rho × Mat) (b : Vec 6 Fq) (p : Prog (Call M) Call.Reply (Bytes × Sig)) (σ : Sim.State M) :
    (simRun call a b p σ).via h = simRun h a b p σ := by
  simp only [simRun, Common.via_bind, Common.via_serve, via_answer, via_last]
end
theorem run_looped (w : Start) (p : Prog (Call M) Call.Reply (Bytes × Sig)) (σ : Sim.State M) :
    run (fun _ => True) false (·.key.isSome) (fun w => Sim.answer w.a.2 (base w.g) fun _ => image w.a.2 w.s)
      (fun w => Sim.last (base w.g) w.a) w p σ = simRun (base w.g) w.a (image w.a.2 w.s) p σ := by
  induction p generalizing σ with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b σ)
  | ask c k ih =>
    rw [run, if_pos (by simp)]
    refine Eq.trans ?_ (Law.bind_assoc (Sim.answer w.a.2 (base w.g) (fun _ => image w.a.2 w.s) c σ) _ _).symm
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem toKey_eq (B : Caller M) (a : Rho × Mat) (b : Vec 6 Fq) : toKey B a b = (· = true) <$> simRun call a b (B a) Sim.start := by
  unfold simRun
  rw [_root_.map_bind]
  refine congrArg (Prog.bind ((B a).serve (Sim.answer a.2 call fun _ => b) Sim.start)) (funext fun ⟨o, σ⟩ => ?_)
  simp only [Sim.last]
  cases σ.key with
  | none => simp only [Option.elim, map_pure, Bool.false_eq_true]; rfl
  | some k =>
    simp only [Option.elim, Functor.map_map]
    refine congrArg (· <$> _) (funext fun b => ?_)
    simp [and_comm]
theorem map_eq_true (p : PMF Bool) : (p.map (· = true)) True = p true := by
  rw [← mean_ind_true, mean_map, mean_ind_eq]
theorem keys : Keys := by
  intro ρ M χ B
  have e : (looped χ M).chance B =
      World.rom.env.Pr (do let a ← World.rom.matrix; toKey B a (image a.2 (← sample χ))) := by
    rw [looped, onTable_whole, Env.Pr]
    refine congrArg ENNReal.toReal ?_
    refine Eq.trans ?_ (congrArg (fun p : PMF Prop => p True) (Env.law_random ro _).symm)
    have l : lazy ro (do let a ← World.rom.matrix; toKey B a (image a.2 (← sample χ))) (fun _ => none) =
        ((unif (Rho × Mat)).bind fun a => χ.bind fun s => lazy ro (simRun call a (image a.2 s) (B a) Sim.start) fun _ => none).map (· = true) := by
      simp only [PMF.map_bind, ← lazy_map, ← toKey_eq]; rfl
    refine Eq.trans ?_ ((congrArg (fun p : PMF Prop => p True) l).trans (map_eq_true _)).symm
    refine congrArg (fun p : PMF Bool => p true) ?_
    change (start χ).bind _ = _
    simp only [run_looped]
    have s : start χ = (unif (Rho × Mat)).bind fun a => (unif Table).bind fun g => χ.bind fun s => PMF.pure ⟨a, g, s⟩ := rfl
    simp only [s, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun a => (PMF.bind_comm ..).trans (congrArg _ (funext fun s => ?_)))
    rw [AllLive.Proof.Steps.whole]
    exact congrArg _ (funext fun g => congrArg (lazy ro · _) (via_simRun (base g) ..).symm)
  rw [e, World.mlwe, lwe]
  exact (add_sub_cancel _ _).symm
end Ogive.Core
