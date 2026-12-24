import Gyre.Online.Released.Proof.Top
import Gyre.Online.Witness.Play
/-! # The game can be won, and the further term is needed -/
noncomputable section
namespace Gyre.Online.Released
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- A forger with no bound on its work and no attempt wins for sure. -/
def search : Forger (.plain H expandA) := fun pk =>
  pure ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)
theorem winnable : Starts _ (search H expandA) 0 ∧ (World.plain H expandA).Pr (game _ (search H expandA)) = 1 := by
  refine ⟨fun _ => trivial, ?_⟩
  rw [← (Online.winnable H expandA true).2, game_eq]
  refine Eq.trans ?_ (online_eq H expandA (search H expandA)).symm
  unfold overRuns overKeys
  refine congrArg ENNReal.toReal (congrArg (mean _) (funext fun rho => congrArg (mean _) (funext fun s => ?_)))
  exact congrArg (_ * ·) (ind_congr (by simp [logOf]))

/-- The forger that starts one attempt, never asks for its mask, and guesses it. -/
def guess : Forger (.plain H expandA) := fun pk => .ask (.inr (.inl (0, []))) fun v : View =>
  .draw (boxInt 5 (-288) 575) fun m =>
    let mu := muOf H (.of pk.1 pk.2) []
    .ret ([], signature pk.1.2 pk.2 (ctOf H mu v.1) (cOf H mu v.1) v m)

theorem mean_ne_zero {α : Type} {p : PMF α} {g : α → ℝ≥0∞} {a : α} (ha : a ∈ p.support) (hg : g a ≠ 0) : mean p g ≠ 0 :=
  fun h => mul_ne_zero ha hg (ENNReal.tsum_eq_zero.1 h a)

/-- Control: this forger wins here more often than in the strong online game, so that game alone does not bound this one. -/
theorem needed : Starts _ (guess H expandA) 1 ∧ (World.plain H expandA).Pr (Online.game _ true (toOnline _ (guess H expandA))) <
    (World.plain H expandA).Pr (game _ (guess H expandA)) := by
  refine ⟨fun _ => ⟨le_rfl, fun _ _ => trivial⟩, ?_⟩
  let extra (pk : PK) : Last := fun o es => valid H pk o * hit 0 o es
  have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have sum : overRuns H expandA (guess H expandA) (won H) =
      overRuns H expandA (guess H expandA) (fun pk o es => wins H pk true o (logOf es)) +
        overRuns H expandA (guess H expandA) extra := by
    unfold overRuns overKeys
    simp only [← mean_add, guess, value]
    refine congrArg _ (funext fun rho => congrArg _ (funext fun s => congrArg _ (funext fun r => congrArg _ (funext fun m => ?_))))
    simp only [won, wins, extra, hit, ← mul_add]
    refine congrArg _ ?_
    generalize signature _ _ _ _ _ m = σ
    rw [ind_pos (by simp), add_comm, ← ind_add_ind_not (r.2 = some σ)]
    exact congrArg₂ _ (ind_congr (by simp)) (ind_congr (by simp [logOf, eq_comm]))
  have pos : overRuns H expandA (guess H expandA) extra ≠ 0 := by
    obtain ⟨s, hs⟩ := Stock.key.support_nonempty
    have short := Stock.key_short hs
    let a : Rho × Mat := (0, expandA 0)
    obtain ⟨x, σ, h⟩ := zero_accepted H a.2 short 0 (muOf H (.of a (image a.2 s)) [])
    refine mean_ne_zero (a := 0) (PMF.mem_support_uniformOfFintype _) (mean_ne_zero hs ?_)
    refine mean_ne_zero (a := (x, some σ)) ?_ (mean_ne_zero (a := 0) (mem_boxInt fun _ => by simp) ?_)
    · simp only [real, law_attempt, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨_, mem_masks inRange_zero, _, PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, h.symm⟩
    · have ok := passOut_valid short (forward short inRange_zero h).1
      have e : signature a.2 (image a.2 s) (ctOf H (muOf H (.of a (image a.2 s)) []) x.1.1)
          (cOf H (muOf H (.of a (image a.2 s)) []) x.1.1) x.1 0 = σ := by
        unfold tryOut at h
        dsimp only at h
        split_ifs at h
        · obtain ⟨rfl, h2⟩ := Prod.mk.inj h
          exact Option.some.inj h2
        · cases (Prod.mk.inj h).2
      change extra _ ([], _) _ ≠ 0
      rw [e]
      refine mul_ne_zero ?_ (by rw [hit, ind_pos (by simp)]; exact one_ne_zero)
      unfold valid
      rw [ok, law_pure, PMF.pure_apply_self]
      exact one_ne_zero
  have a1 := fin (overRuns_le_one H expandA (guess H expandA) fun pk o es => wins_le_one H pk true o (logOf es))
  have a2 := fin (overRuns_le_one H expandA (guess H expandA) (last := extra) fun _ _ _ =>
    mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _))
  rw [game_eq, online_eq, sum, ENNReal.toReal_add a1 a2]
  exact lt_add_of_pos_right _ (ENNReal.toReal_pos pos a2)

/-- The forger that starts one attempt, opens its mask and replays the signature. -/
def replay : Forger (.plain H expandA) := fun pk => .ask (.inr (.inl (0, []))) fun v : View =>
  .ask (.inr (.inr 0)) fun m : Option (Vec 5 ℤ) =>
    let mu := muOf H (.of pk.1 pk.2) []
    .ret ([], signature pk.1.2 pk.2 (ctOf H mu v.1) (cOf H mu v.1) v (m.getD 0))
/-- It makes the opening call, and wins exactly as often as in the strong online game. -/
theorem replayed : Starts _ (replay H expandA) 1 ∧ (World.plain H expandA).Pr (game _ (replay H expandA)) =
    (World.plain H expandA).Pr (Online.game _ true (toOnline _ (replay H expandA))) := by
  refine ⟨fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  rw [game_eq, online_eq]
  unfold overRuns overKeys
  simp only [replay, value]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun rho => congrArg _ (funext fun s => congrArg _ (funext fun r => ?_))))
  have key (pk : PK) (x : Shown) (y : Option Sig) (σ : Sig) : won H pk ([], σ) (openAt 0 ([] ++ [⟨[], x, y, false⟩])).2 =
      wins H pk true ([], σ) (logOf (openAt 0 ([] ++ [⟨[], x, y, false⟩])).2) := by
    refine congrArg (valid H pk ([], σ) * ·) (ind_congr (not_congr ?_))
    show (∃ e ∈ [(⟨[], x, y, true⟩ : Entry)], e.opened ∧ e.msg = [] ∧ e.sig = some σ) ↔ (([] : Bytes), some σ) ∈ [([], y)]
    rw [List.mem_singleton]
    refine ⟨?_, fun h => ⟨_, List.mem_singleton_self _, rfl, rfl, (Prod.mk.inj h).2.symm⟩⟩
    rintro ⟨e, he, -, -, h⟩
    obtain rfl := List.mem_singleton.1 he
    exact congrArg _ h.symm
  exact key _ _ _ _
end Gyre.Online.Released
