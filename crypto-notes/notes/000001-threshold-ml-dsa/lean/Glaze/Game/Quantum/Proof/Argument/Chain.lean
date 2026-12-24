import Glaze.Game.Quantum.Proof.Argument.Plan
import Common.OracleGames.Proof.Chains
import Common.Hops.Main
import Quantum.Proof.BaseLaw
/-! # Lemma P from its parts -/
noncomputable section
namespace Glaze.Game.Quantum.Argument
open Common hiding Vec
open Common.Threshold Function Classical _root_.Quantum

theorem signed_quantum (q d h : ℕ) : Signed (.quantum q d h) := fun k n m μ hμ => by
  have : (0 : ℝ) ≤ max (2 * (k : ℝ) - 1) 0 := le_max_right _ _
  simp only [Gains.quantum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
/-- A routine that calls oracles alone sends no message. -/
theorem plain_sends {Q β : Type} {R : Q → Type} {o : Q → Bool} {f : Prog Q R β} {j : ℕ} (u : Law.Plain o f j) : Law.Calls (!o ·) f 0 := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact u.elim
  | ask x k ih => exact ⟨by simp [u.1], fun r => by simpa using ih r (u.2.2 r)⟩
theorem lemmaP_of (hR : Routed) (hA : Salted) (hB : Blinded) (hC : Planted) (hD : Toiled) (hE : Measured) (hF : Agreed) (hG : Boarded) :
    LemmaP := by
  intro Γ C cap q d h m 𝒟 row caps uses
  have gains : (Gains.quantum q d h).Bounds Sum.isLeft fun _ : Unit => 𝒟.shadow () := (Hop.meets _ _ _ _ _).2 𝒟 q d h caps
  have sends : Law.Calls (!·.isLeft) (𝒟.shadow ()) m := calls_shadow_skel (caps.2 ()) (fun _ => plain_sends) uses _
  have a := hA Γ C cap m _ _ row gains sends
  have b := hB Γ C cap (𝒟.shadow ()) row
  have c := hC Γ C cap m _ _ row gains sends (signed_quantum q d h)
  have e := hD Γ C cap m _ _ row gains sends
  have f := hE Γ C cap q d h m 𝒟 row caps uses
  have g := hF Γ C cap q d h m 𝒟 row caps uses
  have i := hG Γ C cap q d h m 𝒟 row caps uses
  have split : deeply (five C cap) 𝒟 (·.1) ≤ deeply (five C cap) 𝒟 (fun r => r.1 ∧ ¬ r.2) + deeply (five C cap) 𝒟 (·.2) :=
    Env.pr_le_add_of_imp _ _ fun r _ x => (Classical.em r.2).symm.imp_left fun y => ⟨x, y⟩
  have six : deeply (six C cap) 𝒟 id = (Env.random Apart.law).Pr (Extract.simulated mark ((six C cap).player 𝒟 ()) 𝒟.start) := by
    rw [deeply, id_map]
  rw [hR]
  obtain ⟨plain, join, more, -⟩ := chains
  have pos (F : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) Prop) : 0 ≤ truly F (𝒟.shadow ()) id := Env.pr_nonneg _ _
  have pos' {β : Type} (F : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) β) (E) : 0 ≤ deeply F 𝒟 E := Env.pr_nonneg _ _
  simp only [Gains.quantum] at a c e
  have round (ε) : 0 ≤ roundLoss q d h m cap ε := sq_nonneg _
  have f' : Near (truly (fake C cap true true) (𝒟.shadow ()) id) (deeply (five C cap) 𝒟 (·.1))
      (8 * (q + digestReads h m cap) * √(extractions m / 2 ^ 384)) 0 := by rw [Near, add_zero]; exact f
  have g' := plain _ _ _ (split.trans (add_le_add i g))
  have s₁ := join _ _ _ _ _ _ _ (pos _) (add_nonneg (pos _) (by positivity)) (by positivity) (by positivity)
    (more _ _ _ _ _ _ _ (add_le_add b le_rfl) le_rfl a) c
  have s₂ := join _ _ _ _ _ _ _ (pos _) (add_nonneg (pos _) (by positivity)) (by positivity) (by positivity) s₁ e
  have s₃ := join _ _ _ _ _ _ _ (pos _) (add_nonneg (pos' _ _) le_rfl) (by positivity) (by positivity) s₂ f'
  have s₄ := join _ _ _ _ _ _ _ (pos' _ _) (add_nonneg (pos' _ _) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (round _) (round _)) (round _)) (round _)) (by positivity))) (by positivity) le_rfl s₃ g'
  have reads : (digestReads 0 m cap : ℝ) + h = digestReads h m cap := by simp only [digestReads, argumentCalls]; push_cast; ring
  have toil : ((q : ℝ) + ((2 ^ 21 * m : ℕ) + h)) * m * (1 / 2 ^ 7000) ≤ (q + challengeReads h m) * m / 2 ^ 6000 := by
    have e : (2 : ℝ) ^ 7000 = 2 ^ 6000 * 2 ^ 7 * 2 ^ 993 := by rw [← pow_add, ← pow_add]
    have l : (1 : ℝ) ≤ 2 ^ 993 := one_le_pow₀ one_le_two
    have p : (0 : ℝ) < 2 ^ 6000 := by positivity
    rw [e, challengeReads]
    generalize (2 : ℝ) ^ 6000 = y at p ⊢; generalize (2 : ℝ) ^ 993 = z at l ⊢
    calc _ ≤ (2 ^ 7 * ((q : ℝ) + (h + 2 ^ 14 * m : ℕ))) * m * (1 / (y * 2 ^ 7 * 1)) := by
          gcongr; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) h]
      _ = _ := by field_simp
  simp only [Nat.cast_one, one_mul, reads] at s₄
  rw [six] at s₄
  refine more _ _ _ _ _ _ _ (add_le_add le_rfl ?_) ?_ s₄
  · simp only [proofPlain, ← div_eq_mul_one_div] at toil ⊢; linarith
  · have := Real.sqrt_le_sqrt toil
    simp only [proofRoot, ← div_eq_mul_one_div] at this ⊢; linarith
end Glaze.Game.Quantum.Argument
