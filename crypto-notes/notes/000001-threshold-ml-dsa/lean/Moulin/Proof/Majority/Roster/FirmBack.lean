import Moulin.Proof.Engine.WholeJoin
import Moulin.Proof.Majority.Roster.FirmPlan
import Moulin.Proof.Majority.Roster.HalfTop
import Moulin.Proof.Majority.String.AfterCount
open Common.Hop Moulin.Proof.Box MoulinUnaided MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Taken.Firm.Backing
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws M)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.CheckLayer (padded simulated start serve_aside serve_both serve_via val_draws real_le fits_simulated aside_below below_bind below_draws below_serve)
open MoulinUnaided.Whole.CheckKeys (Rings Caller commits hides moves_simulated)
open Moulin.Proof.Half (late Good Covered Answers lazy_add late_eq means_near tracks_simulated)
open Moulin.Proof.FirmUp (Plea lastU)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab val_bind val_map val_ret val_draw val_ask val_le_one)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {ι Y : Type} {ring : Y → ι → ComKeys (eng G) × Trap (eng G)} {k : M Y} {ε : ℝ} {Hides : ι → Party G → Prop}

theorem back (B : Whole.CheckKeys.Caller G ι Y Plea) (hg : Half.Good ring k Hides ε) (hB : Half.Covered Hides B) :
    (Firm.firm G.caps).chance
      (fun _ => ((Whole.PadLayer.plain.run ((Half.late ring k).run B) ()).via Join.translate).serve Sim.answer .init >>= fun r => pure (lastU r.1 r.2)) ≤
    (Firm.firm G.caps).chance ((own ring k).run B) + hides G ε := by
  refine real_le ENNReal.toReal_nonneg (mul_nonneg (by positivity) hg.1) ?_
  let h := Firm.listing (Box.answer G.caps (step G.caps)) fun x v _ => Firm.logged x v
  have e (C : Firm.Caller) : ENNReal.ofReal ((Firm.firm G.caps).chance C) = lazy Ora.law
      ((C ()).serve h ([], fun _ => []) >>= fun r => Firm.verdict r.1 r.2.1 r.2.2) (fun _ => none) true := by
    rw [Firm.firm, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]; rfl
  rw [e, e]
  refine lazy_add fun O => ?_
  rw [fixed_run O h fun o s => Firm.verdict o s.1 s.2, fixed_run O h fun o s => Firm.verdict o s.1 s.2]
  let out (a : Plea) (m : Sim G) : Box.Boxed Firm.Plea := pure (lastU a m)
  let g (x : Box.Call) (l) := fixed O (h x l)
  let φ (o : Firm.Plea) (l : _ × _) := fixed O (Firm.verdict o l.1 l.2) true
  let fin (a : Plea) (z : Whole.PadLayer.Kept G × Sim G) := Hop.val g φ (out a z.2)
  let w : Whole.PadLayer.Kept G × Sim G := (([], fun _ => (∅, 0)), .init)
  have ho : Answers g (simulated (G := G)) O := fun z w t F => (Shared.Gauss.Tool.Hyb.val_ask ..).trans ((avg_pure ..).trans (Shared.Gauss.Tool.Hyb.val_ret ..))
  refine le_of_eq_of_le ?_ ((Half.means_near (g := g) (fin := fin) (w := w) ring k B ([], fun _ => []) fits_simulated moves_simulated
    (tracks_simulated (O := O)) (fun x l r m => ?_) (fun _ _ _ => val_le_one _ _ (fun _ _ => PMF.coe_le_one _ _) _ _) rfl hB hg).2.trans_eq (congrArg (· + _) ?_))
  · rw [← Half.late_eq fin ring k B w ([], fun _ => []) ho, Whole.CheckLayer.serve_via, val_bind]
    change Hop.val g _ ((Whole.PadLayer.plain.run (fun _ => (Half.late ring k).run B ()) ()).serve _ _) _ = _
    generalize (Half.late ring k).run B () = C
    have e : (Whole.PadLayer.plain.run (fun _ => C) ()).serve (fun x s => (Join.translate x).serve Sim.answer s) Sim.init =
        (fun r => (r.1.1, r.2)) <$> (C.serve Whole.PadLayer.host w.1).serve (Whole.CheckLayer.side fun x s => (Join.translate x).serve Sim.answer s) w.2 :=
      (serve_aside _ _ _ _ _).trans (Law.serve_bind (C.serve Whole.PadLayer.host w.1) _ _)
    rw [e, ← serve_both (a := Whole.PadLayer.host) (b := Whole.CheckLayer.side fun x s => (Join.translate x).serve Sim.answer s) (c := simulated.answer) Prod.mk
      (fun x k m => congrArg (fun h => _ <$> (Whole.PadLayer.host x k).serve h m) (funext₂ fun | .inl _, _ => rfl | .inr e, _ => e.elim)) C,
      val_map, val_map]
  · cases x with
    | ora z => rw [(PMF.mem_support_pure_iff ..).1 m]; rfl
    | _ => trivial
  · have a : (own ring k).run B () = draws k >>= fun y => (B (y, ())).serve
        (Whole.CheckKeys.served (Whole.CheckKeys.commits · false simulated) (·.values ring y) (ring y · |>.1)) ([], start w) >>= fun r => out r.1 r.2.2.2.2.2 := by
      refine Eq.trans (congrArg (aside (own ring k).ν) ?_) (aside_below (own ring k).ν _ fun _ => none)
      rw [below_bind, below_draws]
      refine (bind_map_left ..).trans (bind_congr fun y => ?_)
      generalize (([] : Rings G ι), start w) = z
      generalize B (y, ()) = p
      induction p generalizing z with
      | ret a => rfl
      | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b z)
      | ask x f ih =>
        refine (LawfulMonad.bind_assoc ((own ring k).host x (y, z)) _ _).trans
          (Eq.trans ?_ (congrArg below (LawfulMonad.bind_assoc (Whole.CheckKeys.served _ _ _ x z) _ _)).symm)
        rw [below_bind]
        exact (congrArg (· >>= _) (Hop.via_map ..)).trans ((bind_map_left ..).trans (bind_congr fun r => ih r.1 r.2))
    rw [a, val_bind, val_draws]
    exact congrArg _ (funext fun y => by rw [val_bind]; rfl)
theorem _root_.Moulin.Proof.Taken.Firm.backed : Backed := fun G ι Y ring k => by
  obtain ⟨⟨ans, r⟩, a, b⟩ := (Whole.CheckKeys.passing G Plea ι Y ring k).2.1 (fun _ _ => pure ⟨none, []⟩) fun _ _ _ => trivial
  refine ⟨fun Hides ε B hg hB => le_of_eq_of_le (congrArg _ (funext fun _ => ?_)) (back B hg hB), ⟨ans, r.host, r.weigh⟩,
    ⟨a.first, a.host, fun _ _ _ => trivial⟩, ⟨b.first, b.host, fun _ _ _ => trivial⟩⟩
  rw [ideal, Whole.Parts.Layouts.relay_run, ← aside_below (FirmUp.sim G).ν (_ >>= _) fun _ => none, below_bind, below_serve]
  rfl
end Moulin.Proof.Taken.Firm.Backing
