import LowerBounds.Generic.Dispersed.Proof.DispersalRun
import LowerBounds.Generic.Dispersed.Proof.DispersalSpans
import LowerBounds.Generic.Dispersed.Proof.ManyKeys
import LowerBounds.Generic.Dispersed.Proof.Windows
/-! # Games G1 to G3 of proofs/generic-dispersed.md -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact Dispersal
open scoped ENNReal
variable {S : Signer} {F : Type} [Field F] [Fintype F] {ρ : Params S F} {E : ρ.Enc} [Fact E.P.Prime]

namespace Dispersal
/-- The game on simulated answers, where `x` names the plaintext that is encrypted. -/
def shape (B : ρ.Forger E) (D : Finset (Fin ρ.N)) (x : S.Γ.SK → Key F → S.Γ.SK × Key F) : ℝ≥0∞ :=
  mean (law S.Γ.keygen) fun k => mean (unif (Key F)) fun key => mean (unif (Key F)) fun eta => mean E.keygen fun pd =>
    mean (E.enc pd.1 (x k.2 key)) fun ct => mean (law (ρ.opened (ρ.simulation E B D pd.1 ct) k key eta)) ind

theorem cpa_eq (B : ρ.Forger E) (D : Finset (Fin ρ.N)) (b : Bool) :
    law (E.cpaGame (ρ.toCpaA E) (ρ.toCpaD E B D) b) True = shape B D fun sk key => if b then (sk, key) else ρ.blank := by
  rw [← mean_ind_true]
  simp only [FHE.cpaGame, Params.toCpaA, Params.toCpaD, shape, bind_assoc, pure_bind, mean_law_bind, law_sample]
  rw [mean_comm E.keygen]
  refine congrArg _ (funext fun k => ?_)
  rw [mean_comm E.keygen]
  refine congrArg _ (funext fun key => ?_)
  rw [mean_comm (unif (Key F))]
  refine congrArg _ (funext fun pd => ?_)
  rw [mean_comm (unif (Key F))]

theorem opener_eq (B : ρ.Forger E) (D : Finset (Fin ρ.N)) :
    mean (law (ρ.toWrap.game (ρ.toOpener E B D))) ind = shape B D fun _ _ => ρ.blank := by
  simp only [Wrap.game, shape, mean_law_bind, law_sample]
  refine congrArg _ (funext fun k => congrArg _ (funext fun key => congrArg _ (funext fun eta => ?_)))
  have : ρ.opened (ρ.toOpener E B D) k key eta = (do
      let pd ← sample E.keygen
      let ct ← sample (E.enc pd.1 ρ.blank)
      ρ.opened (ρ.simulation E B D pd.1 ct) k key eta) := by
    simp only [Wrap.opened, Params.toOpener, serve_seq, serve_sample, bind_map_left, bind_assoc]
    rfl
  rw [this]
  simp only [mean_law_bind, law_sample]

/-- G2. -/
theorem smudged {B' Qs Qm : ℕ} {δ : ℝ} {B : ρ.Forger E} {D : Finset (Fin ρ.N)} (h : ρ.Premises E B' δ B D)
    (hB : ρ.Asks E B Qs Qm) : mean (law (mixed ρ.noise B.corrupt (fun _ => ρ.withNoise E B) ρ.N)) ind ≤
      shape B D (fun sk key => (sk, key)) + Qs * .ofReal δ := by
  obtain ⟨⟨-, -, h0⟩, hN, cor, hC, hD, -, hφ⟩ := h
  rw [mixed_eq]
  simp only [shape, opened_eq, mean_law_bind, law_sample, mean_const, ← mean_add_const]
  refine mean_mono _ fun k hk => mean_mono _ fun key _ => mean_mono _ fun eta _ => mean_mono _ fun pd hpd =>
    mean_mono _ fun ct hct => ?_
  simp only [mean_add_const]
  rw [← secrecy hN hD pd.2 _ fun sh sh' e => by rw [run_sim_congr B hC _ _ _ e], ← mean_add_const]
  refine mean_mono _ fun sh hsh => ?_
  rw [deal_eq, PMF.mem_support_map_iff] at hsh
  obtain ⟨R, -, rfl⟩ := hsh
  refine flood B _ _ _ _ _ _ (fun v => (hB v).1) fun i msg A φ ha => ?_
  choose a le eq using fun ν : Fin φ.np => value_eq (d := ⟨k.1, pd.1, ct, eta⟩) shifts h0 hN
    (cor pd.1 pd.2 hpd k hk key ct hct) ha.2.1 ha.2.2.2 (hφ φ ha.2.2.1).1 hD R i ν
  refine ⟨a, eq, le_trans ?_ (hφ φ ha.2.2.1).2⟩
  calc ∑ ν, ((a ν).natAbs : ℝ) ≤ ∑ _ν : Fin φ.np, ((spread ρ.N ρ.f φ.g * φ.κ * B' : ℕ) : ℝ) :=
        sum_le_sum fun ν _ => by exact_mod_cast le ν
    _ = _ := by simp; ring
end Dispersal

theorem disperses : Disperses := by
  intro S F _ _ ρ E _ B' Qs Qm δ B D h hB
  refine ⟨?_, values B D hB⟩
  have g1 := manyKeys ρ.noise B.corrupt (fun _ => ρ.withNoise E B) fun _ _ _ => rfl
  have d0 : 0 ≤ δ := h.2.2.2.2.2.1
  have g2 := smudged h hB
  have c1 := cpa_eq B D true
  have c0 := cpa_eq B D false
  simp only [if_true, Bool.false_eq_true, if_false] at c1 c0
  rw [← c1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at g2
  have g3 := toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) g2
  rw [← pr_eq] at g3
  rw [pr_eq (ρ.toWrap.game _), opener_eq, ← c0]
  unfold Params.dispersal FHE.cpa
  have e : Env.closed.Pr (ρ.game E B) = _ := g1
  linarith

end LowerBounds.Generic.Dispersed
