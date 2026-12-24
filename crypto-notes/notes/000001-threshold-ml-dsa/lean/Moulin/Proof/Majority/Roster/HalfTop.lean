import Moulin.Proof.Majority.Roster.HalfHops
import Moulin.Proof.Majority.Roster.HalfHosts
import Moulin.Proof.Majority.String.AfterText
import MoulinUnaided.Proof.Box.Gadget
import MoulinUnaided.Proof.Join.Boxed
open Common.Hop Shared.Gauss Moulin.Engine Moulin.Proof.Box MoulinUnaided MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws M)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.CheckLayer (padded simulated start side serve_aside serve_both serve_via val_draws real_le ofReal_on fits_padded fits_simulated aside_below below_bind below_draws run_below)
open MoulinUnaided.Whole.CheckKeys (Rings Caller commits own owned hides chance chance_owned moves_padded moves_simulated)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab val_bind val_map val_ret val_draw val_ask val_le_one)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Box.Setup} {α γ ι Y : Type} {ring : Y → ι → ComKeys (eng G) × Trap (eng G)} {k : M Y} {ε : ℝ} {Hides : ι → Box.Party G → Prop}

theorem lazy_add {p p' : Box.X Bool} {d : ℝ≥0∞} (h : ∀ O, fixed O p true ≤ fixed O p' true + d) :
    lazy Box.Ora.law p (fun _ => none) true ≤ lazy Box.Ora.law p' (fun _ => none) true + d := by
  have (z : Box.Ora) : Countable z.Ans := by cases z <;> infer_instance
  simpa using lazy_le Box.Ora.law p p p' 0 d fun O => by simpa using h O
def read (O : Table) (z : Box.Ora) (u : Unit) : PMF (z.Ans × Unit) := .pure (O z, u)
theorem fixed_read (O : Table) (p : Box.X Bool) : fixed O p true = Hop.val (read O) (fun b _ => indB b) p () := by
  rw [← avg_true]
  induction p with
  | ret a => rw [Tool.Hyb.val_ret]; exact avg_pure ..
  | draw q f ih => rw [Tool.Hyb.val_draw, ← funext ih]; exact avg_bind ..
  | ask z f ih => rw [Tool.Hyb.val_ask, read, avg_pure]; exact ih _
theorem hidden : Hidden := fun G α ι Y ring k Hides ε last B hg hB hl => by
  refine real_le ENNReal.toReal_nonneg (mul_nonneg (by positivity) hg.1) ?_
  let z₀ : Whole.PadLayer.State G := ⟨(.init, []), fun _ => none, 0⟩
  let p : Box.X Bool := draws k >>= fun y => (B (y, ())).serve (Whole.CheckKeys.served (commits · false Whole.CheckLayer.padded) (·.values ring y) (ring y · |>.1))
    ([], start z₀) >>= fun r => last r.1 r.2.2.2.2.w.1
  let p' : Box.X Bool := ((late ring k).run B ()).serve Whole.PadLayer.answer z₀ >>= fun r => last r.1 r.2.w.1
  have e (q : Box.X Bool) : lazy Box.Ora.law q (fun _ => none) true = Hop.val (tab Box.Ora.law) (fun b _ => indB b) q fun _ => none := by
    rw [← avg_true, Tool.Hyb.lazy_val]
  have a : ENNReal.ofReal (Whole.CheckKeys.chance ring k last B) = lazy Box.Ora.law p (fun _ => none) true := by
    rw [chance_owned ring k last B hg.2.1 hl, e, val_bind, val_draws]
    exact congrArg _ (funext fun y => (val_bind ..).symm)
  have b : ENNReal.ofReal ((Whole.PadLayer.padded false last).ideal.chance ((late ring k).run B)) = lazy Box.Ora.law p' (fun _ => none) true :=
    (ofReal_on ..).trans (e p').symm
  rw [a, b]
  refine lazy_add fun O => ?_
  let fin (a : α) (z : Whole.PadLayer.State G) := Hop.val (read O) (fun b _ => indB b) (last a z.w.1)
  have ho : Answers (read O) (Whole.CheckLayer.padded (G := G)) O := fun z w t F => (Tool.Hyb.val_ask ..).trans ((avg_pure ..).trans (Tool.Hyb.val_ret ..))
  have c : fixed O p true = avg (distM 0 k) (owned (read O) Whole.CheckLayer.padded fin ring B z₀ ()) := by
    rw [fixed_read, val_bind, val_draws]
    exact congrArg _ (funext fun y => val_bind ..)
  have d : fixed O p' true = avg (distM 0 k) (delayed (read O) Whole.CheckLayer.padded O fin ring B z₀ ()) :=
    (fixed_read O p').trans ((val_bind _ _ (((late ring k).run B ()).serve Whole.PadLayer.answer z₀) _ _).trans (late_eq fin ring k B z₀ () ho))
  rw [c, d]
  exact (means_near ring k B () fits_padded moves_padded (tracks_padded (O := O))
    (fun z _ r m => by rw [(PMF.mem_support_pure_iff ..).1 m]; rfl)
    (fun _ _ _ => val_le_one _ _ (fun b _ => Tool.Hyb.ind_le b) _ _) rfl hB hg).1
theorem back (out : α → Sim G → Box.Boxed Output) (B : Whole.CheckKeys.Caller G ι Y α) (hg : Good ring k Hides ε) (hB : Covered Hides B) :
    (Box.signs G.caps).chance
      (fun _ => ((Whole.PadLayer.plain.run ((late ring k).run B) ()).via Join.translate).serve Sim.answer .init >>= fun r => out r.1 r.2) ≤
    (Box.signs G.caps).chance ((own ring k out).run B) + hides G ε := by
  refine real_le ENNReal.toReal_nonneg (mul_nonneg (by positivity) hg.1) ?_
  have e (C : Box.Caller) : ENNReal.ofReal ((Box.signs G.caps).chance C) = lazy Box.Ora.law
      ((C ()).serve (Box.answer G.caps (step G.caps)) [] >>= fun r => Box.verdict r.1 r.2) (fun _ => none) true := by
    rw [Box.signs, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]; rfl
  rw [e, e]
  refine lazy_add fun O => ?_
  rw [fixed_run, fixed_run]
  let g (x : Box.Call) (l) := fixed O (Box.answer G.caps (step G.caps) x l)
  let φ (o : Output) (l) := fixed O (Box.verdict o l) true
  let fin (a : α) (z : Whole.PadLayer.Kept G × Sim G) := Hop.val g φ (out a z.2)
  let w : Whole.PadLayer.Kept G × Sim G := (([], fun _ => (∅, 0)), .init)
  have ho : Answers g (simulated (G := G)) O := fun z w t F => (Tool.Hyb.val_ask ..).trans ((avg_pure ..).trans (Tool.Hyb.val_ret ..))
  refine le_of_eq_of_le ?_ ((means_near (g := g) (fin := fin) (w := w) ring k B [] fits_simulated moves_simulated
    (tracks_simulated (O := O)) (fun x l r m => ?_) (fun _ _ _ => val_le_one _ _ (fun _ _ => PMF.coe_le_one _ _) _ _) rfl hB hg).2.trans_eq (congrArg (· + _) ?_))
  · rw [← late_eq fin ring k B w [] ho, Whole.CheckLayer.serve_via, val_bind]
    change Hop.val g _ ((Whole.PadLayer.plain.run (fun _ => (late ring k).run B ()) ()).serve _ _) _ = _
    generalize (late ring k).run B () = C
    have e : (Whole.PadLayer.plain.run (fun _ => C) ()).serve (fun x s => (Join.translate x).serve Sim.answer s) Sim.init =
        (fun r => (r.1.1, r.2)) <$> (C.serve Whole.PadLayer.host w.1).serve (side fun x s => (Join.translate x).serve Sim.answer s) w.2 :=
      (serve_aside _ _ _ _ _).trans (Law.serve_bind (C.serve Whole.PadLayer.host w.1) _ _)
    rw [e, ← serve_both (a := Whole.PadLayer.host) (b := side fun x s => (Join.translate x).serve Sim.answer s) (c := simulated.answer) Prod.mk
      (fun x k m => congrArg (fun h => _ <$> (Whole.PadLayer.host x k).serve h m) (funext₂ fun | .inl _, _ => rfl | .inr e, _ => e.elim)) C,
      val_map, val_map]
  · cases x with
    | ora z => rw [(PMF.mem_support_pure_iff ..).1 m]; rfl
    | _ => trivial
  · have a : (own ring k out).run B () = draws k >>= fun y => (B (y, ())).serve
        (Whole.CheckKeys.served (commits · false simulated) (·.values ring y) (ring y · |>.1)) ([], start w) >>= fun r => out r.1 r.2.2.2.2.2 := by
      refine Eq.trans (congrArg (aside (own ring k out).ν) ?_) (aside_below (own ring k out).ν _ fun _ => none)
      rw [below_bind, below_draws]
      refine (bind_map_left ..).trans (bind_congr fun y => ?_)
      generalize (([] : Rings G ι), start w) = z
      generalize B (y, ()) = p
      induction p generalizing z with
      | ret a => rfl
      | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b z)
      | ask x f ih =>
        refine (LawfulMonad.bind_assoc ((own ring k out).host x (y, z)) _ _).trans
          (Eq.trans ?_ (congrArg Box.below (LawfulMonad.bind_assoc (Whole.CheckKeys.served _ _ _ x z) _ _)).symm)
        rw [below_bind]
        exact (congrArg (· >>= _) (Hop.via_map ..)).trans ((bind_map_left ..).trans (bind_congr fun r => ih r.1 r.2))
    rw [a, val_bind, val_draws]
    exact congrArg _ (funext fun y => by rw [val_bind]; rfl)
theorem simulated_of (P : Padded) (U : Whole.PadLayer.Passing) (S : Box.Simulated) (S' : Simulated') :
    Simulated := fun G ι Y ring k Hides ε hG hg => by
  refine ⟨fun B hB => ?_, fun B hB => ?_⟩
  · rw [P G _ _ _ (U G Unit).2.2.2.1, Join.boxed G _ _ _ (serves G).1]
    have := back (fun o m => pure (Sim.last o m)) B hg hB
    refine (S G _ hG).trans ?_
    rw [show (Box.sim G).run _ = _ from funext fun _ => run_below (fun o m => pure (Sim.last o m)) _ _]
    linarith
  · rw [P G _ _ _ (fun b s => by cases b <;> rfl), Join.boxed G _ _ _ fun b s c => by cases b <;> rfl]
    have := back Sim.leak B hg hB
    refine (S' G _ hG).trans ?_
    rw [show (simLeak G).run _ = _ from funext fun _ => run_below Sim.leak _ _]
    generalize (1 : ℝ) / Common.q ^ 1280 = c
    linarith
end Moulin.Proof.Half
