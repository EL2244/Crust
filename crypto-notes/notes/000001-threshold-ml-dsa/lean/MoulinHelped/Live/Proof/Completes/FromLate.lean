import MoulinHelped.Live.Coordinator
import MoulinHelped.Proof.Findings.All
/-! # A failure gives a finding also if the coordinator starts with a list of late parties -/
open MoulinMajority
open Common.Hop Shared.Gauss MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Packed.Bound
open scoped ENNReal
variable {G : Setup}

def modelFrom (B : Cheaters G) (n : ℕ) : Adversary G (RunSummary G) := fun _ =>
  let p : Coordinator G _ := do let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (Live.startFrom a))
  (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) <$>
    (p.run {}).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first
theorem worth_from (batch : FindBatch) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (g : Oracles) (B : Cheaters G) (n : ℕ) (last : RunSummary G → State G → Box.X Bool)
    (hl : ∀ a s, fixed g (last a s) true ≤ if ∃ x ∈ a.2.2.1, ¬ x.2.Nonempty then 1 else 0) :
    worth Task.plan (realMode G g) (paid g last) (modelFrom B n ()) (GameState.init.2, false) ≤ n * eps := by
  unfold worth modelFrom
  rw [Tool.Hyb.val_map]
  refine le_trans (val_mono_reach g (fin' := fun (r : ((KeyInfo × Selector G × List (List (Party G) × Finding G)) × CoordRuns G) × B.σ) _ =>
    if ∃ x ∈ r.1.1.2.2, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) (fun r z _ => ?_) _ _ .refl) ?_
  · unfold paid
    by_cases h1 : z.2.2 = true
    · rw [if_pos h1]; exact bot_le
    · rw [if_neg h1]; exact hl _ _
  · simp only [StateT.run_bind]
    rw [serve_bind', Tool.Hyb.val_bind]
    refine val_le_supp g _ _ _ _ fun rr hrr => ?_
    obtain ⟨r, z'⟩ := rr
    have hz' : Reaches g (.empty, GameState.init.2, false) z' := supp_reaches g _ _ .refl _ hrr
    have hm' : MineOk r.1.2 z'.1 := supp_mine g B (keepsMine_hear hG hρ {}) {} _ _
      (reaches_sane' hG hρ g .refl) (fun c hc => by simp at hc) _ hrr
    dsimp only
    rw [serve_bind', Tool.Hyb.val_bind]
    refine le_trans (val_mono_reach g (fin' := fun (r3 : ((Selector G × List (List (Party G) × Finding G)) × CoordRuns G) × B.σ) _ =>
      if ∃ x ∈ r3.1.1.2, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) (fun r3 t3 _ => ?_) _ z' hz') ?_
    · show Hop.val _ _ (pure _) _ ≤ _
      rw [Tool.Hyb.val_pure]
    · have := life_le batch hG hρ g B r.1.1.key (if r.1.1.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then r.1.1.attempts else 4) n (Live.startFrom r.1.1)
        (by simp [Live.startFrom]) r.1.2 r.2 z' hz' hm'
      unfold hubChance at this
      convert this
      all_goals rfl

theorem finds_from_of (ends : MoulinHelped.Ends) (planned : Planned) (batch : FindBatch) (G : Setup) (B : Cheaters G) (n : ℕ) (hG : G.Ok) :
    (game fun (y : RunSummary G) s => pure (decide ((∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ s.reports))).chance (modelFrom B n) ≤
      blameError G + n / 2 ^ (22.88 : ℝ) := by
  have hD : (n : ℝ≥0∞) * eps ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top
  refine le_trans (chance_le_of_fixed _ _ _ hD fun g => ?_) ?_
  · refine le_trans (le_of_eq (ends G (RunSummary G) g _ (modelFrom B n) hG ?_).2) ?_
    · intro a s runs
      rfl
    · refine worth_from batch hG (planned G hG) g B n _ fun a s => ?_
      show (PMF.pure _ : PMF Bool) true ≤ _
      by_cases hb : ∃ x ∈ a.2.2.1, ¬ x.2.Nonempty
      · rw [if_pos hb]; exact PMF.coe_le_one _ _
      · rw [if_neg hb]; simp [hb]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
    have hr : 0 ≤ blameError G := by unfold blameError checkError; positivity
    have e2 : (2 : ℝ) ^ (-22.88 : ℝ) = 1 / 2 ^ (22.88 : ℝ) := by rw [Real.rpow_neg (by norm_num), one_div]
    rw [e2, mul_one_div]
    linarith

theorem finds_from (ends : MoulinHelped.Ends) (keeps : Keeps) (planned : Planned) (G : Setup) (B : Cheaters G) (n : ℕ) (hG : G.Ok) :
    (game fun (y : RunSummary G) s => pure (decide ((∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) ∧ ∃ j, (j, y.1) ∈ s.reports))).chance (modelFrom B n) ≤
      blameError G + n / 2 ^ (22.88 : ℝ) :=
  finds_from_of ends planned (findBatch_of (earlyHit_of keeps planned midTied (hitFixed_of hitRid)
    (fixedRare_of (shiftBound_of keeps planned) planned shifts (Packed.shifts sizes)) (quietHit planned)) (earlyAudit_of keeps planned)) G B n hG
end MoulinHelped.Find
