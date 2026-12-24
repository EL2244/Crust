import Quantum.Proof.HideRulesMean
import Quantum.Proof.HideRulesOn
import Common.Oracle
import Common.Prog
/-! # HideBy: one-way to hiding for the players that relays make of an adversary

Bridge gives trees on the game's calls whose mean under every host is the player's. Each tree plays Hide within the
counts that GameHide takes, and the linear form of its bound passes to the integral over the trees. -/
noncomputable section
namespace Quantum.Hiding
open Classical Common MeasureTheory
open scoped ENNReal

theorem hideBy_of (br : Bridge) (bc : BridgeCounts) (g : GameHide) (ln : LinearNear) : HideBy := by
  intro α Q R A o j q d h hA k n μ Q' X R' Y W fit Z V C out ok hid
  have hμ := hidden_nonneg hid
  have : Nonempty α := by
    obtain ⟨s, _⟩ := (lazy C.ν C.start fun _ => none).support_nonempty
    obtain ⟨r, _⟩ := (lazy C.ν ((W.run (A.shadow ())).serve (C.answer true) s) fun _ => none).support_nonempty
    exact ⟨r.1⟩
  obtain ⟨Ω, mΩ, μΩ, hP, T, hT, hM⟩ := br Q (Hide.Call Q' X) α R (Hide.Call.Reply R' Y) A W o _
    (Law.Plain o · j) k q d h fit.1 hA (fun f hf => ⟨j, hf⟩)
  have caps (g' : Ω) : (T g').Caps (fun _ => false) (Few id · [] (j * k)) q d 0 := by
    refine ((hT g').1).mono (fun f' hf' => ?_) le_rfl le_rfl le_rfl
    obtain ⟨f, s, v, hf, rfl⟩ := hf'
    exact plain_few (fun c hc => by cases c <;> simp_all) (bc.1 _ _ _ _ _ W o _ j k f s v fit.1 hf)
  have hD : MeanEq μΩ (W.run (A.shadow ())) fun g' => (T g').shadow A.start := fun σ host s φ => hM σ host s φ
  have ch (b : Bool) (D : Hide.Player R' Y α) : Hide.chance C b D out =
      (lazy C.ν (C.start >>= fun u => D.serve (C.answer b) (id u) >>= fun r => out r.1 r.2) (fun _ => none) true).toReal := rfl
  have lin : Linear (Hide.chance C true (W.run (A.shadow ())) out) (Hide.chance C false (W.run (A.shadow ())) out)
      (4 * (↑(j * k) * d * q * μ)) (↑(n + k * h) * μ) := by
    rw [ch, ch, lazy_family hD, lazy_family hD]
    refine linear_integral _ _ (fun _ => PMF.coe_le_one _ _) (fun _ => PMF.coe_le_one _ _) (by positivity) (by positivity)
      fun g' => ?_
    have := g Q' X α R' Y A.S (T g') A.start id (j * k) q d (n + k * h) μ hA.1
      ((caps_of_skel (caps g') ((hT g').2.2 _ n fit)).congr_mark fun c => by cases c <;> rfl) Z V C out ok (fun _ _ => rfl) hid true
    rwa [ch, ch] at this
  have := ln _ _ _ _ (add_nonneg ENNReal.toReal_nonneg (by positivity)) (by positivity) lin
  rw [sqrt_four_mul] at this
  push_cast at this
  exact this
end Quantum.Hiding
