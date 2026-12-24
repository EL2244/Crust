import Rime.Witness.Controls.SeizeAll
/-! # Rime: all parties but one forge wherever N > T

Seized of Rime/Witness/ControlsStatement.lean stands at the rows with N = T + 1. The same adversary wins at each row with
N > T, 3 of 5 among them, if it holds all parties but the last. These are N - 1 parties, so T or more. At N = T all parties but
one are T - 1, and there the bounds on forgery hold. -/
open Rime.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_bind_iff path_map_iff chance_one chance_zero)
attribute [local irreducible] keyCheck gaussianSample

/-- At each row with N > T, on typed oracles, N - 1 corrupt parties reach both wins with probability 1, in 6 moves and 2^12 calls,
if the primitives work and the pieces pass their checks. -/
def AllButOne : Prop := ∀ ρ ∈ allowed, ρ.t < ρ.n → ∀ W : World ρ.n, Works W → Passes W → (∀ j, j ≤ W.h) → W.C = univ.erase W.h →
  ∀ D : PieceSet (setting ρ W), W.h ∈ D.1 → ∀ d (k : Counts) least weak e, 1 ≤ k.qRun → 1 ≤ k.qG → 2 ^ 12 ≤ k.qH →
  ρ.t ≤ #W.C ∧ Sends Sum.isLeft (winner D d) 6 ∧ (∀ vk, Law.Calls Sum.isLeft (winner D d vk) (2 ^ 12)) ∧
  printed ⟨false, e⟩ _ k least weak (winner D d) = 1
/-- The premises hold together at 3 of 5 with stock pieces. -/
def MetAtThreeOfFive : Prop := ∃ ρ ∈ allowed, ρ.dist = .uniform ∧ ρ.t = 3 ∧ ρ.n = 5 ∧ ∃ W : World ρ.n, Works W ∧ Passes W ∧ (∀ j, j ≤ W.h) ∧
  W.C = univ.erase W.h ∧ (∃ D : PieceSet (setting ρ W), W.h ∈ D.1) ∧ Nonempty (Output ρ W)

theorem allButOne : AllButOne := by
  intro ρ hρ n W w ps last hC D hD d k least weak e hN hR hq
  obtain ⟨few, t⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ 2 ≤ ρ.t) ρ hρ
  have calls (vk) : Law.Calls Sum.isLeft (winner D d vk) (2 ^ 12) := Law.calls_mono (winner_calls few weighs_calls D d vk) (by decide)
  refine ⟨?_, fun vk => winner_calls few weighs_moves D d vk, calls, ?_⟩
  · rw [hC, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  · rw [printed, game_typed]
    refine chance_one ?_
    rintro g ⟨y, ⟨⟨f, m⟩, s⟩, c₀, c₁, c₂⟩
    obtain ⟨seed, e₀, hv⟩ := path_opening c₀
    obtain ⟨c₁, le⟩ := tally c₁
    obtain ⟨v, c₃, rfl⟩ := path_winner c₁
    have := walk_of_le (w.fits g) t n last D hD hC hN hR least weak e seed y.1 hv v s (e₀ ▸ c₃)
    cases v with
    | ok f => exact absurd (this m (by have := le _ (calls _); omega) _ c₂) nofun
    | error b => exact this.2.1 ps
theorem metAtThreeOfFive : MetAtThreeOfFive := by
  refine ⟨rows[16], allowed_of_listed (List.getElem_mem _), rfl, rfl, rfl, ?_⟩
  let F := toyF ((rows[16].vp1, 256), rows[16].vp2, 256) (fun _ => dvWidth) fun _ => 0
  let h : Fin rows[16].n := ⟨4, by decide⟩
  let C : Finset (Fin rows[16].n) := univ.erase h
  have fit := rowToy_live rows[16] (allowed_of_listed (List.getElem_mem _)) C h F (fun _ _ => use_piece ..) fun _ _ _ => use_id ..
  refine ⟨toyWorld _ C h F, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl, fun _ => rfl, fun _ _ => rfl,
    spare_toy (by decide)⟩, ⟨fun _ _ => 0, fit.piece, fun E i S _ z => ?_⟩, fun j => Nat.le_of_lt_succ j.2, rfl,
    ⟨⟨{h, (0 : Fin 5)}, (by decide : #({4, 0} : Finset (Fin 5)) = 2)⟩, mem_insert_self ..⟩, ⟨⟨rec0 (rowToy rows[16] C h F), [], [], []⟩⟩⟩
  have : shareOf E i S = 0 := sum_eq_zero fun D _ => by
    by_cases m : i ∈ D.1
    · simp [m]
    · obtain ⟨_, _, e⟩ := z D m; rw [e, scaled_zero, smul_zero]
  rw [this]; exact fit.check i S.1
/-- The control and its premises. -/
theorem allButOneForge : AllButOne ∧ MetAtThreeOfFive := ⟨allButOne, metAtThreeOfFive⟩
end Rime.Witness.Controls
