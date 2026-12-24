import MoulinHelped.LateNames.Proof.SimLink
import MoulinHelped.LateNames.Proof.SimSteps
import MoulinHelped.LateNames.Proof.SimTags
import MoulinHelped.LateNames.Proof.SimGap
import MoulinHelped.LateNames.Proof.Engine
/-! # The simulation over the ideal signer, with tests and late names -/
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner MoulinHelped.Sim MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.LateNames
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

theorem sim_runLate (A : Adversary G Win) :
    (simulatorLate G).run A () = (A ()).serve (hostLate (modeProbed Sim.hooks firstCommit)) .init >>= fun r => Sim.last r.1 r.2.2 := by
  have : (simulatorLate G).run A () = aside (simulator G).ν
      (lowered ((A ()).serve (hostLate (modeProbed Sim.hooks firstCommit)) .init >>= fun r => Sim.last r.1 r.2.2)) := by
    rw [lowered, Hop.via_bind, Hop.via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_lowered _ _ _)).trans ?_
  rw [Functor.map_map]
  exact LawfulFunctor.id_map _
theorem unrollsLate (g : Oracles) (A : Adversary G Win) : fixed g ((idealGame G.caps).play ((simulatorLate G).run A)) true =
    worthL (simMode g) (tests g) (simPay g) (A ()) (GameState.init.2, []) := by
  let H := hostLate (modeProbed (Sim.hooks (G := G)) firstCommit)
  let B := MoulinMajority.IdealSigner.answer G.caps (MoulinMajority.IdealSigner.step G.caps)
  have e : (idealGame G.caps).play ((simulatorLate G).run A) = (A ()).serve (Law.nest H B) (GameState.init, []) >>= fun r =>
      (Sim.last r.1 r.2.1.2).serve B r.2.2 >>= fun y => verdict y.1 y.2 := by
    rw [show (idealGame G.caps).play ((simulatorLate G).run A) = _ from play_on Box.Ora.law _ _ _ _]
    simp only [play, pure_bind, sim_runLate, Law.serve_serve, map_eq_pure_bind, Up.serve_bind, LawfulMonad.bind_assoc, H, B]
    rfl
  rw [e]
  refine (fixed_run g _ (fun o (z : GameState G × List KeyState) =>
    (Sim.last o z.1.2).serve B z.2 >>= fun y => verdict y.1 y.2) (A ()) (GameState.init, [])).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1.1, z.1.2, z.2)) (fun x z => ?_) (fun o z => ?_) (A ()) (GameState.init, [])).symm
  · have on (p : OverIdeal (x.Reply × GameState G)) :
        fixed g (p.serve (MoulinMajority.IdealSigner.answer G.caps (MoulinMajority.IdealSigner.step G.caps)) z.2) = onBox G g p z.2 := rfl
    obtain ⟨c, r, rfl⟩ | h := peek_or x
    · refine (stepP_peek (U := onSign G g) ..).trans ?_
      simp only [Law.nest, H, B, hostLate, Up.fixed_map]
      rw [on, hostProbed_peek, onBox_map, onBox_probe, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
    refine (stepP_other (U := onSign G g) _ _ h _).trans ?_
    simp only [step, StateT.run]
    rw [(boxHom_carries g).answer Task.plan x (z.1.1.late Task.plan x)]
    simp only [boxHom, Law.nest, H, B, hostLate, hostProbed_other _ _ h]
    simp only [host, Up.fixed_map, PMF.map_comp]
    rw [on, onBox_map, PMF.map_comp]
    rfl
  · rw [Up.fixed_bind]
    exact (bind_true _ _).symm
theorem cutsLate (g) (A : Adversary G Win) : upperL g (adversaryWins true) A ≤
    afterL g (fun u => (fun _ => ()) <$> A u) State.Split + playL g leftHooks World.ideal (lined g) (A ()) := by
  refine val_split (stepL (leftMode g) (tests g)) (fun a z => paid g (adversaryWins true) a z.2) (fun a z => lined g a z.2)
    (fun a z => payOn g State.Split a z.2) (fun o z => ?_) (A ()) _
  simp only [paid, payOn, lined]
  by_cases h : z.2.2 = true
  · simp [h]
  · by_cases h' : z.2.1.Split
    · simp only [h, h', if_true, if_false, Bool.false_eq_true]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp [h, h', show ¬ z.2.1.Torn from fun c => h' (Key.split_of_shares c)]
theorem upperL_le (g) (A : Adversary G Win) {M : ℕ} (ok : G.Ok) (hM : ∀ i, Law.Calls Move.isPeek (A i) M) : upperL g (adversaryWins true) A ≤
    (G.maxRuns / 2 ^ 335 + G.maxRuns / 2 ^ 169) + M / 2 ^ 183 +
      .ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulatorLate G).run A)) true := by
  have mid : playL g (idealHooks fun _ => drawWideMask) (Aim.bare World.ideal) (lined g) (A ()) ≤
      .ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulatorLate G).run A)) true := (widesL G Win g _ _ _ ok).trans
    ((mul_le_mul_right ((sumsL G Win g _ _ _ ok).trans (mul_le_mul_right ((linksL G g _ ok).trans_eq (unrollsLate g A).symm) _)) _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl))
  have fair := (cuts G g).1
  refine (cutsLate g A).trans ((add_le_add (handsSplitL G g _ ok) ((Gap.briefsL G Win g _ (A ()) M ok fair (hM ())).trans
    (add_le_add ((tagsL G Win g _ _ ok fair).trans (add_le_add mid le_rfl)) le_rfl))).trans ?_)
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (parts_le G.maxRuns) le_rfl) le_rfl)
  ring
theorem simulatedLate (stops : CheckSoundLate) (redraws : RedrawsLate) : SimulatedLate := by
  intro G A M ok hM
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d₀ : ℝ≥0∞ := ((G.maxRuns : ℝ≥0∞) / 2 ^ 335 + G.maxRuns / 2 ^ 169) + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((gameLate (adversaryWins true)).play A) true ≤
      ENNReal.ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulatorLate G).run A)) true +
        fixed g (pure false : X Bool) true + (d₀ + M / 2 ^ 183) := by
    have hU := (endsP G Win g (adversaryWins true) A ok (outer_verdict true)).1
    have en := engineLate stops redraws ((later G g).probe (tests g)) (paid g (adversaryWins true)) (A ()) (GameState.init.2, false) ok hU
    refine (endsLate g _ A).trans_le (((worthLate_probe (U := later G g) ..).symm.trans_le en).trans
      ((add_le_add (((worthLate_probe (U := later G g) ..).trans_le (upperL_le g A ok hM))) le_rfl).trans (le_of_eq ?_)))
    rw [fixed_pure, PMF.pure_apply, if_neg (by decide), hd]
    ring
  have l := lazy_le Ora.law _ _ _ _ _ fix
  rw [chance_eq, chance_eq]
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have lf : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, add_zero] at l
  have dt : d₀ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity),
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)⟩,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  have mt : (M : ℝ≥0∞) / 2 ^ 183 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  have m := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := samplerFactor G)) (PMF.apply_ne_top (lazy Ora.law
    ((idealGame G.caps).play ((simulatorLate G).run A)) fun _ => none) true)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m, ENNReal.add_ne_top.2 ⟨dt, mt⟩⟩) l
  rw [ENNReal.toReal_add m (ENNReal.add_ne_top.2 ⟨dt, mt⟩), ENNReal.toReal_add dt mt, ENNReal.toReal_mul, ENNReal.toReal_ofReal r0,
    ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at this
  have t : d₀.toReal ≤ checkError G := terms_le G.maxRuns
  refine this.trans ?_
  show _ ≤ _ + (_ + samplerFactor G * (lazy Ora.law ((idealGame G.caps).play ((simulatorLate G).run A)) (fun _ => none) true).toReal)
  linarith
end MoulinHelped.LateNames
