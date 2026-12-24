import Ml87.Glaze.Groups.Statement.Met
import Ml87.Glaze.Groups.Proof.Runs.OnEngine
import Ml87.Glaze.Groups.Proof.Wire.HonestMain
/-! # The joined form on small groups: the top game signs under each dealt key -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest _root_.Glaze.Game.Joined.Run Game.Run Groups.Sown
open Finset hiding image pi

attribute [local irreducible] Begins.dealer in
theorem signsAs {Γ : Setting} {S : Session Γ} {D : S.Driver} {n Qa Qs kept} {J : Job Γ} {last R} (pos : 0 < n) (lines : Γ.OnLines) (spec : Γ.R = .spec) (sound : Γ.Sound R)
    (long : J.B.file.length = 619072) (fits : J.Fits Qa Qs) (B : 0 < J.B.blocks) (hl : last ∈ J.S) {a : Rho × Mat} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2)
    {d} (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) (plays : ∀ name, D.Plays J.id J.S { J.B with name }.bare) : SignsAs D J n Qa Qs kept last (a, image a.2 d.secret) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  obtain ⟨J', e⟩ : ∃ J' : Job Γ, J' = { J with B := { J.B with name := 0 } } := ⟨_, rfl⟩
  have fits' : J'.Fits Qa Qs := e ▸ fits
  obtain ⟨g₃, sup₃, rig, calm, free⟩ := exists_rigged J'
  obtain ⟨g₂, sup₂, x, hx, y, hy, σ, signs⟩ := exists_path lines sound (spec ▸ specFigured _ (lines.2 _)) (by norm_num) fits' (e ▸ B) (k := (a, image a.2 d.secret)) even hd keeps_flat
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
    ((mem_returns (F := fun ok k => ok ∧ k = (a, image a.2 d.secret)) _ _ fun _ _ => (fixed_below _).trans (verify₃ G ..)).2 ⟨_, σ, play_mem (kept := kept) long fits hl e hd start m, e ▸ ok σ rfl, rfl⟩)
  refine ⟨ENNReal.toReal_pos win (PMF.apply_ne_top _ _), ENNReal.toReal_pos (fun z => ?_) (PMF.apply_ne_top _ _)⟩
  have := first_le (B := begins Γ S) (D := n) (model₇ _ Qa Qs) (.random (laws₇ _)) ∅ (returns J.M fun ok k => ok ∧ k = (a, image a.2 d.secret)) (driving D J kept last)
    (win' := returns J.M fun ok k => ok ∧ k = (a, image a.2 d.secret)) (fun a g => by cases a; exacts [rfl, (via_map ..).symm]) rfl
  exact mul_ne_zero (fun z => by simpa [z] using sound.rate) win (le_zero_iff.1 (this.trans_eq z))
theorem signsKeyed : SignsKeyed := by
  intro Γ r d Qa Qs kept J last R pos lines spec sound long fits B hl a even x mem pass Signs
  have hx : x ∈ (given (deal Γ.ρ) Γ.Δ.pass).support := by
    rw [given, dif_pos ⟨x, pass, mem⟩]
    exact (PMF.mem_support_filter_iff _).2 ⟨pass, mem⟩
  have few := (lines_signers _ (lines.2 J.B.row)).2.1.trans fits.1.ge
  have small : J.B.blocks < 2 ^ 16 := by
    have a : J.B.blocks * 2 ≤ J.B.size := Nat.mul_le_mul_left _ ((by decide +kernel : ∀ L ∈ Joined.lines, 2 ≤ L.K) _ (lines.2 _))
    have b := fits.2.1
    omega
  exact ⟨signsAs pos lines spec sound long fits B hl even hx fun _ => earlyPlays Γ _ _ _ ⟨last, hl⟩ fits.1 fits.2.1, fun runs row ok =>
    ⟨signsAs pos lines spec sound long fits B hl even hx fun _ => OnEngine.plays Γ r _ _ _ lines runs few fits.1 row small rfl ok,
      fun Φ => signsAs pos lines spec sound long fits B hl even hx fun _ => OnEngine.Wire.Honest.playable Γ Φ r _ _ _ lines runs few fits.1 row small rfl ok⟩⟩

end Glaze.Game.Joined
