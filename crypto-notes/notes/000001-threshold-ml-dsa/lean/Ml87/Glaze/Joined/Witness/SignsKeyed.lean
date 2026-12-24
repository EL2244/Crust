import Ml87.Glaze.Joined.Statement.Met
import Ml87.Glaze.Joined.Proof.Runs.Driven
-- A copy of a part of `Glaze.Joined.Witness.SignsKeyed` at the constants of ML-DSA-87.
/-! # The joined form: over each session that a driver plays, the top game signs under the key of each deal that passes -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest _root_.Glaze.Game.Joined.Run Game.Run Seeded
open Finset hiding image pi

theorem direct {Γ : Setting} {S : Session Γ} {D : S.Driver} {Qa Qs kept} {J : Job Γ} {last R} (lines : Γ.OnLines) (spec : Γ.R = .spec) (sound : Γ.Sound R)
    (long : J.B.file.length = 619072) (fits : J.Fits Qa Qs) (B : 0 < J.B.blocks) (hl : last ∈ J.S) (plays : ∀ name, D.Plays J.id J.S { J.B with name }.bare) :
    SignsDirect D J Qa Qs kept last := by
  intro a even d hd
  obtain ⟨J', e⟩ : ∃ J' : Job Γ, J' = { J with B := { J.B with name := 0 } } := ⟨_, rfl⟩
  have fits' : J'.Fits Qa Qs := e ▸ fits
  obtain ⟨g₃, sup₃, rig, calm, free⟩ := exists_rigged J'
  obtain ⟨g₂, sup₂, x, hx, y, hy, σ, signs⟩ := exists_path lines sound (spec ▸ specFigured _ (lines.2 _)) (by norm_num) fits' (e ▸ B) (k := (a, image a.2 d.secret)) even hd keeps_flat
  obtain ⟨z₀, start, z₁, z₂, u, made, took, sum, rest⟩ := (show D.Plays J'.id J'.S J'.B.bare from e ▸ plays 0) (· ∈ (∅ : Finset _)) Finset.notMem_empty (inOrder J'.S)
    ((List.nodup_finRange _).filter _) (by simp [inOrder]) x hx
  let G : Table₄ Γ := fun | .inl x => g₂ (.inl x) | .inr (.inl z) => g₂ (.inr z) | .inr (.inr z) => g₃ z
  have two : G.two = g₂ := funext fun | .inl _ | .inr _ => rfl
  obtain ⟨s, m⟩ := lead_mem (T := teller _ D J') (K := 0) (last := last) rig (calm _) free lines fits' (e ▸ B)
    (fun s i b => (spec ▸ nearHaarTamed _ Pingo.Scores.specNearHaar : Tamed Γ.R) _ (sup₂ (.inr (.inr (.turn s i b))))) (shorts sound fits' hd) made sum took rest y hy _ signs
  rw [← two] at m
  obtain ⟨_, ok⟩ := (valid_lead₂ (h := hosting G _ D J') (fun _ _ => rfl) last _).support m
  have win := pos_of_fixed_random (ν := laws₇ (argued Γ S)) (g := withNames G) (by
    rintro ((x | (x | x) | x) | _ | _ | _ | _)
    exacts [sup₂ (.inl x), sup₂ (.inr (.inl x)), sup₂ (.inr (.inr x)), sup₃ x, PMF.mem_support_uniformOfFintype (α := Dig) _,
      Set.Nonempty.some_mem _, PMF.mem_support_uniformOfFintype (α := Dig) _, PMF.mem_support_uniformOfFintype (α := Dig) _]) _ _
    ((mem_returns (F := fun ok k => ok ∧ k = (a, image a.2 d.secret)) _ _ fun _ _ => (fixed_below _).trans (verify₃ G ..)).2 ⟨_, σ, play_mem (kept := kept) long fits hl e hd start m, e ▸ ok σ rfl, rfl⟩)
  exact ENNReal.toReal_pos win (PMF.apply_ne_top _ _)
theorem underEach {Γ : Setting} {S : Session Γ} {D : S.Driver} {oneKey n Qa Qs kept} {J : Job Γ} {last R} (pos : 0 < n) (sound : Γ.Sound R) (h : SignsDirect D J Qa Qs kept last) :
    SignsDirect D J Qa Qs kept last ∧ SignsUnderEach D J oneKey n Qa Qs kept last := by
  refine ⟨h, fun a even d hd => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have win := (ENNReal.toReal_pos_iff.1 (h a even d hd)).1.ne'
  refine ENNReal.toReal_pos (fun z => ?_) (PMF.apply_ne_top _ _)
  have := first_le (B := begins Γ S) (oneKey := oneKey) (D := n) (model₇ _ Qa Qs) (.random (laws₇ _)) ∅ (returns J.M fun ok k => ok ∧ k = (a, image a.2 d.secret)) (driving D J kept last)
    (win' := returns J.M fun ok k => ok ∧ k = (a, image a.2 d.secret)) (fun a g => by cases a; exacts [rfl, (via_map ..).symm]) rfl
  exact mul_ne_zero (fun z => by simpa [z] using sound.rate) win (le_zero_iff.1 (this.trans_eq z))

end Glaze.Game.Joined
