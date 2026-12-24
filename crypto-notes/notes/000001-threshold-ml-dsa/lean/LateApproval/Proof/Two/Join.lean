import LateApproval.Proof.Two.Plan
import LateApproval.Proof.Signer
import LateApproval.Proof.Opens
import MoulinTables.Proof.Two.Steps
import MoulinTables.Proof.Two.Detach

/-! # The steps joined, in two rounds -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Counts GoodKey GoodBall)
open MoulinTables.Two
open MoulinCores (bits smoothFactor costs_iff)
open MoulinCores.Join
open MoulinTables.Join (odds_nonneg)

theorem forger_ruled {p : Profile} (C C' : Finset p.Party) (Q m : ℕ) (N : Counts) (A : Adversary p (Bytes × Sig)) :
    toNmaStrict (caps m) (ruledSim p N) (Prod.fst <$> around C C' Q A) = forger C C' Q m A := by
  funext k
  have s (pk) : sparse (caps m) (ruledSim p N) pk = sparse (caps m) (sparing p) pk := by funext x s; cases x <;> rfl
  have e : sparseHost (caps m) (ruledSim p N) k = sparseHost (caps m) (sparing p) k := by
    funext x t; cases x
    · rfl
    · simp only [sparseHost, s]
  rw [forger, toNmaStrict, toNmaStrict, e]

theorem close (core : StepCore) (track : StepTrack) (alike : StepAlike) (good' : FormOk) {p : Profile} (ok : p.Ok) (N : Counts) (ball) (key : Key)
    (gb : GoodKey key → GoodBall key.2 ball) : Bounded (α := Prop × Bytes × High)
      ⟨_, detached (ruled p N) N.caps ball key, ((ruled p N).start, 0), fun r => r.1.1 ∧ (ruled p N).valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2⟩
      ⟨_, spared N.caps (ruledSim p N) ball key.pub, ((ruledSim p N).start, 0, []), fun r => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩
      (chain (⟨smoothFactor ^ N.tries, 1, 0⟩ :: stages p.row N)) := by
  intro D
  have s1 : 1 ≤ smoothFactor ^ N.tries := one_le_pow₀ one_le_smoothFactor
  have := one_le_smoothFactor; have := rest_pos p.row; have := bits_pos 340; have := bits_pos p.row.farBits; have := bits_pos 500
  have mono {x y : ℝ} (hx : 0 ≤ x) (l : x ≤ y) : chain (stages p.row N) x ≤ chain (stages p.row N) y := by
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    gcongr
  by_cases good : GoodKey key
  · have e1 := (track p N ball key D ok).1 good
    have e2 := core p.form p.toProfile N ball key (D.via Ask.prog) (good' _ _ _ ok.sizes.2.1) good (gb good)
    have e3 := mono (odds_nonneg _ _) (alike p N ball key.pub D ok good.2.1)
    rw [chain, Real.rpow_one, add_zero]
    exact e1.trans (mul_le_mul_of_nonneg_left (e2.trans e3) (by linarith))
  · refine ((track p N ball key D ok).2 good).trans_le ?_
    have n := odds_nonneg (R := Ask.Shown (p := p))
      ⟨_, spared N.caps (ruledSim p N) ball key.pub, ((ruledSim p N).start, 0, []), fun r : (Prop × Bytes × High) × _ => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩ D
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    positivity

theorem core_of_steps (core : StepCore) (signer : StepSigner) (rules : StepRules) (track : StepTrack) (alike : StepAlike) (fits : StepFits)
    (good' : FormOk) : Core := by
  intro p C C' Q A h m ok hC hf hQ calls
  obtain ⟨c1, c2⟩ := stepCounts p C C' Q _ A h m calls
  obtain ⟨fr, light⟩ := stepFresh p ⟨Q, 32 * m + 1⟩ ok
  obtain ⟨short, fit⟩ := fits p ⟨Q, 32 * m + 1⟩ ok
  have r := rules p C C' Q A h m ok hC hf calls
  have c := fun ball k gb => close core track alike good' ok ⟨Q, 32 * m + 1⟩ ball k gb
  simp only [← caps_eq] at fr fit r c
  rw [← forger_ruled C C' Q m ⟨Q, 32 * m + 1⟩]
  exact r.trans (signer (ruled p _) (ruledSim p _) excused p.row Q h m _ hQ rfl fr light.step short (fun _ _ => trivial) (fun k => fit k.pub) c
    (Law.calls_map.2 c1) (Law.calls_map.2 (costs_iff.1 ((costs_iff.2 c2).le (by omega)))))

end LateApproval.Two
