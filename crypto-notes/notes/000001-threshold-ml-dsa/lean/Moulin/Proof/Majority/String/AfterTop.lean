import Moulin.Proof.Majority.String.AfterHops
import Moulin.Proof.Majority.String.AfterText
import MoulinUnaided.Proof.Box.Gadget
import MoulinUnaided.Proof.Join.Boxed
open Common.Hop Shared.Gauss Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws M)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.CheckLayer (padded simulated start side serve_aside serve_both serve_via val_draws real_le ofReal_on fits_padded fits_simulated aside_below below_bind below_draws run_below)
open Common.Hop (val)
open Common (Layer Nothing)
open Shared.Gauss.Tool.Hyb (tab val_pure val_bind val_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α ι Y : Type} {ring : Y → ι → ComKeys (eng G) × Trap (eng G)} {k : M Y} {ε : ℝ}

theorem hides_nonneg (hg : Good ring k ε) : 0 ≤ hides G ε := mul_nonneg (by positivity) hg.1
theorem hidden : Hidden := fun G α ι Y ring k ε last B hg hl => by
  refine real_le ENNReal.toReal_nonneg (hides_nonneg hg) ?_
  let fin (a : α) (z : PadLayer.State G) := Hop.val (tab Moulin.Proof.Box.Ora.law) (fun b _ => indB b) (last a z.w.1)
  let z₀ : PadLayer.State G := ⟨(.init, []), fun _ => none, 0⟩
  have e : ENNReal.ofReal ((PadLayer.padded false last).ideal.chance ((late ring k).run B)) =
      avg (Moulin.Engine.distM 0 k) (delayed (tab Moulin.Proof.Box.Ora.law) CheckLayer.padded fin ring B z₀ fun _ => none) :=
    (ofReal_on ..).trans ((val_bind _ _ (((late ring k).run B ()).serve PadLayer.answer z₀) _ _).trans
      (late_eq (tab Moulin.Proof.Box.Ora.law) CheckLayer.padded fin ring k B z₀ _))
  rw [e, chance_owned ring k last B hg.2.1 hl]
  exact (means_near (g := tab Moulin.Proof.Box.Ora.law) (fin := fin) (w := z₀) ring k B _ fits_padded moves_padded
    (fun _ _ _ => Tool.Hyb.val_le_one _ _ (fun b _ => Tool.Hyb.ind_le b) _ _) rfl hg).1
theorem back (out : α → Sim G → Box.Boxed Output) (B : Caller G ι Y α) (hg : Good ring k ε) : (Moulin.Proof.Box.signs G.caps).chance
      (fun _ => ((PadLayer.plain.run ((late ring k).run B) ()).via Join.translate).serve Sim.answer .init >>= fun r => out r.1 r.2) ≤
    (Moulin.Proof.Box.signs G.caps).chance ((own ring k out).run B) + hides G ε := by
  refine real_le ENNReal.toReal_nonneg (hides_nonneg hg) ?_
  let g (x : Moulin.Proof.Box.Call) (z : _ × Tab Moulin.Proof.Box.Ora.Ans) :=
    (lazyT Moulin.Proof.Box.Ora.law (Moulin.Proof.Box.answer G.caps (step G.caps) x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
  let φ (o : Output) (z : _ × Tab Moulin.Proof.Box.Ora.Ans) := lazy Moulin.Proof.Box.Ora.law (Moulin.Proof.Box.verdict o z.1) z.2 true
  have e (C : Moulin.Proof.Box.Caller) : ENNReal.ofReal ((Moulin.Proof.Box.signs G.caps).chance C) = Hop.val g φ (C ()) ([], fun _ => none) := by
    rw [Moulin.Proof.Box.signs, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    exact lazy_run ..
  let fin (a : α) (z : PadLayer.Kept G × Sim G) := Hop.val g φ (out a z.2)
  let w : PadLayer.Kept G × Sim G := (([], fun _ => (∅, 0)), .init)
  rw [e, e]
  refine le_of_eq_of_le ?_ ((means_near (g := g) (fin := fin) (w := w) ring k B ([], fun _ => none) fits_simulated moves_simulated
    (fun _ _ _ => Tool.Hyb.val_le_one _ _ (fun _ _ => PMF.coe_le_one _ _) _ _) rfl hg).2.trans_eq (congrArg (· + _) ?_))
  · rw [← late_eq, CheckLayer.serve_via, val_bind]
    change Hop.val g _ ((PadLayer.plain.run (fun _ => (late ring k).run B ()) ()).serve _ _) _ = _
    generalize (late ring k).run B () = C
    have e : (PadLayer.plain.run (fun _ => C) ()).serve (fun x s => (Join.translate x).serve Sim.answer s) Sim.init =
        (fun r => (r.1.1, r.2)) <$> (C.serve PadLayer.host w.1).serve (side fun x s => (Join.translate x).serve Sim.answer s) w.2 :=
      (serve_aside _ _ _ _ _).trans (Law.serve_bind (C.serve PadLayer.host w.1) _ _)
    rw [e, ← serve_both (a := PadLayer.host) (b := side fun x s => (Join.translate x).serve Sim.answer s) (c := simulated.answer) Prod.mk
      (fun x k m => congrArg (fun h => _ <$> (PadLayer.host x k).serve h m) (funext₂ fun | .inl _, _ => rfl | .inr e, _ => e.elim)) C,
      val_map, val_map]
  · have a : (own ring k out).run B () = draws k >>= fun y => (B (y, ())).serve
        (served (commits · false simulated) (·.values ring y) (ring y · |>.1)) ([], start w) >>= fun r => out r.1 r.2.2.2.2.2 := by
      refine Eq.trans (congrArg (aside (own ring k out).ν) ?_) (aside_below (own ring k out).ν _ fun _ => none)
      rw [below_bind, below_draws]
      refine (bind_map_left ..).trans (bind_congr fun y => ?_)
      generalize (([] : Rings G ι), start w) = z
      generalize B (y, ()) = p
      induction p generalizing z with
      | ret a => rfl
      | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b z)
      | ask x f ih =>
        refine (LawfulMonad.bind_assoc ((own ring k out).host x (y, z)) _ _).trans (Eq.trans ?_ (congrArg Box.below (LawfulMonad.bind_assoc (served _ _ _ x z) _ _)).symm)
        rw [below_bind]
        exact (congrArg (· >>= _) (Hop.via_map ..)).trans ((bind_map_left ..).trans (bind_congr fun r => ih r.1 r.2))
    rw [a, val_bind, val_draws]
    exact congrArg _ (funext fun y => by rw [val_bind]; rfl)
theorem simulated_of (P : Padded) (U : PadLayer.Passing) (S : Box.Simulated) (S' : Simulated') :
    Simulated := fun G ι Y ring k ε hG hg => by
  refine ⟨fun B => ?_, fun B => ?_⟩
  · rw [P G _ _ _ (U G Unit).2.2.2.1, Join.boxed G _ _ _ (serves G).1]
    have := back (fun o m => pure (Sim.last o m)) B hg
    refine (S G _ hG).trans ?_
    rw [show (sim G).run _ = _ from funext fun _ => run_below (fun o m => pure (Sim.last o m)) _ _]
    linarith
  · rw [P G _ _ _ (fun b s => by cases b <;> rfl), Join.boxed G _ _ _ fun b s c => by cases b <;> rfl]
    have := back Sim.leak B hg
    refine (S' G _ hG).trans ?_
    rw [show (simLeak G).run _ = _ from funext fun _ => run_below Sim.leak _ _]
    linarith
end MoulinUnaided.Whole.CheckKeys
