import Rime.Mldsa87.Proof.Commitments.StepOne
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply prodPMF_apply)
variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M] [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n)

theorem D_shift (A : 𝒜) (b : Bool) (R : Rm) : (H.S A).D b 0 + (H.S A).D false R = (H.S A).D b R := by
  rw [← H.D_add, zero_add]
theorem blank_hide : (blank (U := U) (Y := Y) (X := X) (Hn := Hn)).map (fun e => (e.1, none)) =
    blank (U := U) (Y := Y) (X := X) (Hn := Hn) := by
  rw [blank, PMF.map_comp]; rfl
theorem realWith_hide (A : 𝒜) (p : ℝ) (R : Rm) : (H.realWith A p R).map (hide none) =
    ((H.S A).P.bind fun w => tape ((H.S A).D false R) ((H.S A).rd0 w) blank).map (hide none) := by
  simp only [realWith, PMF.map_bind, mix_map, tape_hide, blank_hide, PMF.map_comp]
  congr 1; funext w
  exact mix_same _ _
theorem late_fst (A : 𝒜) (d : Dt) : (H.late A d).map Prod.fst = unif U := by
  simp only [late, PMF.map_bind, mix_map, PMF.map_comp, PMF.pure_map]
  conv_rhs => rw [← PMF.bind_pure (unif U)]
  congr 1; funext u
  rw [show (Prod.fst ∘ fun w : X × Gf => (u, some w)) = const _ u from rfl, PMF.map_const, mix_same]
theorem gadget_hide (A : 𝒜) (R : Rm) : (H.gadget A (H.late A) R).map (hide none) =
    (H.mute A ((H.S A).D true R)).map (hide none) := by
  simp only [gadget, mute, PMF.map_bind, tape_hide, blank_hide, PMF.map_comp]
  congr 1; funext d; congr 1
  rw [blank, unif_prod, ← H.late_fst A d]
  simp only [prodPMF, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  congr 1; funext a
  rw [comp_apply, PMF.map_comp]; rfl

theorem never : H.Never := by
  intro F A θ κ
  refine ⟨fun b hb hA => ?_, ?_, ?_⟩
  · rw [one, plain, W_update_bind, ← Ex_mul_left]
    refine Ex_mono _ fun R => ?_
    rw [testN, H.D_shift]
    refine (W_never (F.sound A) θ _ (H.realWith_hide A H.η₂ R)).trans_le ?_
    exact W_update_le _ _ _ (H.aborting_le hb hA R)
  · rw [one, W_update_bind]
    refine congrArg _ (funext fun R => ?_)
    rw [testN, H.D_shift]
    exact W_never (F.sound A) θ _ (H.gadget_hide A R)
  · exact (Ex_unif_add _ fun D => W (upon (H.V A) θ false) (update (H.typed A κ) θ (H.mute A D))).trans
      (Ex_unif_add _ fun D => W (upon (H.V A) θ false) (update (H.typed A κ) θ (H.mute A D))).symm

theorem others_zero (A : 𝒜) (κ : Fin n → Bool) (Ds : Dm) : H.others A κ Ds 0 = H.typed A κ := by
  funext θ; simp [others, typed]
theorem conv : H.Conv := by
  intro cc hcc A K b θ κ
  have e : H.comp A K b θ κ 0 = H.one A θ true κ (((H.PS A).bind fun R => (H.PP A).map (R + ·)).bind K) := by
    simp only [comp, one, H.others_zero, W_update_bind, Ex_bind, Ex_map]
  rw [e]
  exact ⟨W_update_le _ _ _ (bind_le_left (fun R => (hcc A R).1) K), W_update_le _ _ _ (bind_le_left (fun R => (hcc A R).2) K)⟩
end Hop
end Rime.Lemmas.OneRound.Tok
