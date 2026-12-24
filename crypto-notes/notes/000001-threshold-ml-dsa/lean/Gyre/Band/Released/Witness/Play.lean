import Gyre.Band.Released.Proof.Top
import Gyre.Band.Witness.Play
/-! # The game can be won, and the further term is needed -/
noncomputable section
namespace Gyre.Band.Released
open Classical
open Finset hiding image
open Common hiding law
open Gyre.Online hiding Shown Forger Starts attempt game game_eq signature tryOut forward zero_accepted law_attempt search winnable
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- A forger with no bound on its work and no attempt wins for sure. -/
def search : Forger (.plain H expandA) := fun pk =>
  pure ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)
theorem winnable : Starts _ (search H expandA) 0 ∧ (World.plain H expandA).Pr (game _ (search H expandA)) = 1 := by
  refine ⟨fun _ => trivial, ?_⟩
  rw [← (Band.winnable H expandA true).2, game_eq]
  refine Eq.trans ?_ (band_eq H expandA (search H expandA)).symm
  unfold overRuns overKeys
  refine congrArg ENNReal.toReal (congrArg (mean _) (funext fun rho => congrArg (mean _) (funext fun s => ?_)))
  exact congrArg (_ * ·) (ind_congr (by simp [logOf]))

/-- The forger that starts one attempt, never asks for its mask, and bets that the mask is zero. -/
def bet : Forger (.plain H expandA) := fun pk => .ask (.inr (.inl (0, []))) fun y : Early =>
  let mu := muOf H (.of pk.1 pk.2) []
  .ret ([], Online.signature pk.1.2 pk.2 (ctOf H mu y.1.1) (cOf H mu y.1.1) y.1 0)

theorem mean_ne_zero {α : Type} {p : PMF α} {g : α → ℝ≥0∞} {a : α} (ha : a ∈ p.support) (hg : g a ≠ 0) : mean p g ≠ 0 :=
  fun h => mul_ne_zero ha hg (ENNReal.tsum_eq_zero.1 h a)

/-- Control: this forger wins here more often than in the strong game of `Gyre.Band`, so the bound needs a further term. -/
theorem needed : Starts _ (bet H expandA) 1 ∧ (World.plain H expandA).Pr (Band.game _ true (toBand _ (bet H expandA))) <
    (World.plain H expandA).Pr (game _ (bet H expandA)) := by
  refine ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, ?_⟩
  let extra (pk : PK) : Last := fun o es => valid H pk o * hit 0 o es
  have sum : overRuns H expandA (bet H expandA) (won H) =
      overRuns H expandA (bet H expandA) (fun pk o es => wins H pk true o (logOf es)) +
        overRuns H expandA (bet H expandA) extra := by
    unfold overRuns overKeys
    simp only [← mean_add, bet, value]
    refine congrArg _ (funext fun rho => congrArg _ (funext fun s => congrArg _ (funext fun r => ?_)))
    simp only [won, wins, extra, hit, ← mul_add]
    refine congrArg _ ?_
    generalize Online.signature _ _ _ _ _ 0 = σ
    rw [ind_pos (by simp), add_comm, ← ind_add_ind_not (r.2 = some σ)]
    exact congrArg₂ _ (ind_congr (by simp)) (ind_congr (by simp [logOf, eq_comm]))
  have pos : overRuns H expandA (bet H expandA) extra ≠ 0 := by
    obtain ⟨s, hs⟩ := Stock.key.support_nonempty
    have short := Stock.key_short hs
    let a : Rho × Mat := (0, expandA 0)
    obtain ⟨x, σ, h⟩ := zero_accepted H a.2 short 0 (muOf H (.of a (image a.2 s)) [])
    refine mean_ne_zero (a := 0) (PMF.mem_support_uniformOfFintype _) (mean_ne_zero hs ?_)
    refine mean_ne_zero (a := (x, some σ)) ?_ ?_
    · simp only [real, law_attempt, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨_, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, _,
        PMF.mem_support_uniformOfFintype _, h.symm⟩
    · have ok := passOut_valid short (forward short h).1
      have e : Online.signature a.2 (image a.2 s) (ctOf H (muOf H (.of a (image a.2 s)) []) x.1.1)
          (cOf H (muOf H (.of a (image a.2 s)) []) x.1.1) x.1 0 = σ := by
        obtain ⟨rfl, h2⟩ := Prod.mk.inj h
        rcases shown_cases _ _ _ _ _ with n | ⟨y, -⟩
        · rw [signature, n] at h2; cases h2
        · rw [signature_eq _ _ y] at h2
          refine Eq.trans ?_ (Option.some.inj h2)
          have hc (v : View) : cover v 0 = v := by simp [cover]
          simp only [shown, hc, viewOf]
      change extra _ ([], Online.signature a.2 (image a.2 s) (ctOf H _ x.1.1) (cOf H _ x.1.1) x.1 0) _ ≠ 0
      rw [e]
      refine mul_ne_zero ?_ (by rw [hit, ind_pos (by simp)]; exact one_ne_zero)
      unfold valid
      rw [ok, law_pure, PMF.pure_apply_self]
      exact one_ne_zero
  have a1 := le_one_ne_top (overRuns_le_one H expandA (bet H expandA) fun pk o es => wins_le_one H pk true o (logOf es))
  have a2 := le_one_ne_top (overRuns_le_one H expandA (bet H expandA) (last := extra) fun _ _ _ =>
    mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _))
  rw [game_eq, band_eq, sum, ENNReal.toReal_add a1 a2]
  exact lt_add_of_pos_right _ (ENNReal.toReal_pos pos a2)
end Gyre.Band.Released
