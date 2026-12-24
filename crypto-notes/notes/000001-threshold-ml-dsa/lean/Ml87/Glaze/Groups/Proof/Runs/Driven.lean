import Ml87.Glaze.Groups.Proof.Runs.DrivenGame
import Ml87.Glaze.Groups.Proof.Runs.Main
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Driven` for keys on small groups.
/-! # The protocol signs over each session that a driver plays, and on the engine -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {J : Job Γ} {τ : Party Γ.ρ → Testing}

/-- **A signing path**, under a table whose tosses do not depend on the seed. -/
theorem exists_path {R Z tail' fail : ℝ} {Qa Qs} (lines : Γ.OnLines) (sound : Γ.Sound R) (chances : Chances J.B.line Γ.R Z tail' fail) (half : fail ≤ 1 / 2) (fits : J.Fits Qa Qs)
    (B : 0 < J.B.blocks) {k : Public} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) {d} (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) (keeps : Keeps τ) :
    ∃ g : Table₂ Γ, (∀ y, g y ∈ (laws₂ y).support) ∧ ∃ x ∈ (each J.B.quartets fun _ => J.B.line.quartet).support, ∃ e ∈ (entries J d).support, ∃ σ,
      ∀ t, some σ ∈ (tail (lower g) J k d τ e (spinsAt J g t) (coinAt J x ·)).support := by
  obtain ⟨o, -, h⟩ := blocks_mem (lines.2 _) fits.1 B even (sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S _ fits.1 fits.2.2.2.2)
    (fun κ c s f r => (chances.fail κ c s f r).trans (ENNReal.ofReal_le_ofReal half)) keeps
  obtain ⟨σ, hσ⟩ := h (fun | .inl _ => o | .inr z => z.law.support_nonempty.some) fun _ => rfl
  simp only [fixed_blocks, poolLaw, add_zero, ← coins_law, spins_law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hσ
  obtain ⟨e, he, _, ⟨w, hw, v, -, rfl⟩, _, ⟨x, hx, rfl⟩, hσ⟩ := hσ
  rw [← pi_eq_each, PMF.mem_support_iff, pi_apply, prod_ne_zero_iff] at hw
  refine ⟨fun
    | .inl _ => o | .inr (.inl z) => z.law.support_nonempty.some
    | .inr (.inr (.turn _ i b)) => padWith (turning Γ.R).support_nonempty.some (fun b => w (finProdFinEquiv (b, i))) b
    | .inr (.inr (.shifts _ i n)) => padWith (0 : Shifts) (fun n => v (finProdFinEquiv (n, i))) n
    | .inr (.inr z) => z.law.support_nonempty.some, ?_, x, hx, e, he, σ, fun t => ?_⟩
  · rintro (_ | _ | z)
    exacts [PMF.mem_support_uniformOfFintype (α := Out) _, Set.Nonempty.some_mem _, by
      cases z
      case turn => dsimp only [padWith]; split_ifs; exacts [hw _ (mem_univ _), Set.Nonempty.some_mem _]
      case shifts => exact PMF.mem_support_uniformOfFintype (α := Shifts) _
      all_goals exact Set.Nonempty.some_mem _]
  · convert hσ using 3
    · exact funext fun y => by cases y <;> rfl
    · exact funext₂ fun b i => by simp only [spinsAt, spinsOf, Table₂.G, number_place, padWith_coe]
end Run
open Common Common.Threshold Run Game.Run Groups.Sown

attribute [local irreducible] Begins.dealer in
theorem signsDriven : SignsDriven := by
  intro Γ S D n Qa Qs kept J last R pos lines spec sound long fits B hl plays
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  obtain ⟨J', e⟩ : ∃ J' : Job Γ, J' = { J with B := { J.B with name := 0 } } := ⟨_, rfl⟩
  have fits' : J'.Fits Qa Qs := e ▸ fits
  obtain ⟨A, even⟩ := Game.Path.exists_even
  obtain ⟨d, hd⟩ := (given (deal Γ.ρ) Γ.Δ.pass).support_nonempty
  obtain ⟨g₃, sup₃, rig, calm, free⟩ := exists_rigged J'
  obtain ⟨g₂, sup₂, x, hx, y, hy, σ, signs⟩ := exists_path lines sound (spec ▸ specFigured _ (lines.2 _)) (by norm_num) fits' (e ▸ B) (k := ((0, A), image A d.secret)) even hd keeps_flat
  obtain ⟨z₀, start, z₁, z₂, u, made, took, sum, rest⟩ := (show D.Plays J'.id J'.S J'.B.bare from e ▸ plays 0) (· ∈ (∅ : Finset _)) Finset.notMem_empty (inOrder J'.S)
    ((List.nodup_finRange _).filter _) (by simp [inOrder]) x hx
  let G : Table₄ Γ := fun | .inl x => g₂ (.inl x) | .inr (.inl z) => g₂ (.inr z) | .inr (.inr z) => g₃ z
  have two : G.two = g₂ := funext fun | .inl _ | .inr _ => rfl
  obtain ⟨s, m⟩ := lead_mem (T := teller _ D J') (K := 0) (last := last) rig (calm _) free lines (dealt_of hd) fits' (e ▸ B)
    (fun s i b => (spec ▸ nearHaarTamed _ Pingo.Scores.specNearHaar : Tamed Γ.R) _ (sup₂ (.inr (.inr (.turn s i b))))) (shorts sound fits' hd) made sum took rest y hy _ signs
  rw [← two] at m
  obtain ⟨_, ok⟩ := (valid_lead₂ (h := hosting G _ D J') (fun _ _ => rfl) last _).support m
  have win := pos_of_fixed_random (ν := laws₇ (argued Γ S)) (g := withNames G) (by
    rintro ((x | (x | x) | x) | _ | _ | _ | _)
    exacts [sup₂ (.inl x), sup₂ (.inr (.inl x)), sup₂ (.inr (.inr x)), sup₃ x, PMF.mem_support_uniformOfFintype (α := Dig) _,
      Set.Nonempty.some_mem _, PMF.mem_support_uniformOfFintype (α := Dig) _, PMF.mem_support_uniformOfFintype (α := Dig) _]) _ _
    ((mem_returns (F := fun ok _ => ok) _ _ fun _ _ => (fixed_below _).trans (verify₃ G ..)).2 ⟨_, σ, play_mem (kept := kept) long fits hl e hd start m, e ▸ ok σ rfl⟩)
  refine ENNReal.toReal_pos (fun z => ?_) (PMF.apply_ne_top _ _)
  have := first_le (B := begins Γ S) (D := n) (model₇ _ Qa Qs) (.random (laws₇ _)) ∅ (returns J.M fun ok _ => ok) (driving D J kept last)
    (win' := returns J.M fun ok _ => ok) (fun a g => by cases a; exacts [rfl, (via_map ..).symm]) rfl
  exact mul_ne_zero (fun z => by simpa [z] using sound.rate) win (le_zero_iff.1 (this.trans_eq z))
theorem OnEngine.signs_of (plays : OnEngine.Plays) : OnEngine.Signs := fun Γ r d Qa Qs kept J last R pos lines spec sound long fits B hl runs row ok =>
  signsDriven Γ _ _ d Qa Qs kept J last R pos lines spec sound long fits B hl fun _ => plays Γ r _ _ _ lines runs ((lines_signers _ (lines.2 _)).2.1.trans fits.1.ge) fits.1 row
    (by
      have a : J.B.blocks * 2 ≤ J.B.size := Nat.mul_le_mul_left _ ((by decide +kernel : ∀ L ∈ Joined.lines, 2 ≤ L.K) _ (lines.2 _))
      have b := fits.2.1
      show J.B.blocks < _; omega) rfl ok

end Glaze.Game.Joined
