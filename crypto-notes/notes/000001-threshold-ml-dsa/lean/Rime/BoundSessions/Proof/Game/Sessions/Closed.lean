import Rime.BoundSessions.Proof.Game.Sessions.Spec
import Rime.BoundSessions.Proof.Sessions.Spec
import Rime.Proof.Closed.Base
open Rime.BoundSessions.Bound Rime.Constants Rime.Model.Closed
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.BoundSessions.Model.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
open Rime.Bound (rpow_small Fit)
export Rime.Model.Closed (Size Lin Caps Nums Plain Sizes ch flat sub cnt pair pair' fresh end_nonneg unset_le expo_mem ending_pow box_real end_pow lin_counted run_le terms_le heading_le entry rate_le)
variable {ρ : Row} {W : World ρ.n} {v : Gains} {f : ℕ → ℕ → ℕ} {Q : ℕ}
theorem loose_le (S : Size Q) (L : Lin v f) (c : Caps ρ W) {k Λ flip} (u : Nums k Λ flip) (H : Plain ρ W k Λ flip)
    (C' : PieceSet (Masked.setting ρ W)) (weak : Bool) (B) (N : ℕ) (hf : ∀ j ≤ 2, ∀ n ≤ 2 ^ 86 + 2 * Share.mine ρ N, f j n ≤ Q) :
    let F := Core.Many.frame ρ W 480; let D := (Core.Many.toIdeal C').run ((Share.toSums C').run B)
    loose C' ch weak B v N ≤ 2 * Model.Closed.eps Q + 1 / Core.passRate (Masked.setting ρ W) * (151 / 100 *
      (mlweAt ρ.dist.exact ((Core.toKey F (.claim weak)).run D) ^ expo + (if weak then 1 else (flip : ℝ) / 1000) *
        Core.endAdv F (v.under (max · 2) (Share.mine ρ N)) D ^ expo) + Model.Closed.eps Q) := by
  intro F D
  have na : W.qS * ρ.K ≤ 244 * 2 ^ 64 := (Nat.mul_le_mul c.Qs c.K).trans (by norm_num)
  have L' := L.under (max · 2) (Share.mine ρ N)
  have fa : F.na = W.qS * ρ.K := rfl
  have ft : F.tries = 480 := rfl
  have e0 : 0 ≤ Core.endAdv F _ D := end_nonneg S L' (hf _ (by norm_num) _ (by rw [fa, ft]; omega))
  obtain ⟨u0, u1⟩ := unset_le S L' (F := F) (φ := figMasked ρ 4096) (D := D) (by rw [fa]; omega) rfl rfl rfl
    (hf _ (by norm_num) _ (by rw [fa, ft]; omega)) (hf _ (by norm_num) _ (by omega)) e0
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have up := (rpow_le_rpow u0 u1 p0).trans ((sub e0 (by positivity) p0 p1).trans (add_le_add le_rfl
    (rpow_small 299 (by positivity) le_rfl (by push_cast; linarith only [p2]))))
  have x0 : 0 ≤ mlweAt ρ.dist.exact ((Core.toKey F (.claim weak)).run D) := abs_nonneg _
  have hX := ending_pow u.lo u.hi x0 u0 (rpow_nonneg e0 _) up weak
  have hy := H C' (v.under (max · 2) (Share.mine ρ N)) ((Share.toSums C').run B) weak (le_of_eq (L'.freshX ..).symm)
  simp only [Num.plain, L'.freshX, L'.freshE] at hy
  obtain ⟨fr0, fr1⟩ := fresh S (a := f (max 1 2) (8 * F.na + 8 + 1 * Share.mine ρ N)) (m := F.na)
    (hf _ (by norm_num) _ (by rw [fa]; omega)) (by rw [fa]; omega)
  have d : (Share.drawn ρ W : ℝ) ≤ 1220 * 2 ^ 68 := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul c.Qt c.K) c.n).trans (by norm_num)
  have k' : (k : ℝ) ≤ 1221 := by exact_mod_cast u.k
  have Λ' : (Λ : ℝ) ≤ 1632 := by exact_mod_cast u.Λ
  have g0 : 0 ≤ (if weak then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have E0 : 0 ≤ Num.ending flip (mlweAt ρ.dist.exact ((Core.toKey F (.claim weak)).run D)) (Core.unsetBound F (figMasked ρ 4096)
      (v.under (max · 2) (Share.mine ρ N)) D) weak := by unfold Num.ending; split_ifs <;> positivity
  have y0 : 0 ≤ Core.Many.bound C' (figMasked ρ 4096) (ec - 1) (fR (ofRow ρ) 4096 (ofRow ρ).bmax) 480
      (v.under (max · 2) (Share.mine ρ N)) ((Share.toSums C').run B) weak :=
    mul_nonneg (zero_le_one.trans c.P) (add_nonneg (add_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))
      (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _)))
  have b := box_real (mk := 1280 * Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) (γ := 1 - 1 / ((2 ^ 18 : ℕ) : ℝ)) c.P y0
    (mul_nonneg (by norm_num) E0) fr0 (fr1.trans (by norm_num))
    (by positivity) (by positivity) (by push_cast; linarith only [d, k', Λ']) (rpow_nonneg x0 _)
    (mul_nonneg g0 (rpow_nonneg e0 _)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold expo; norm_num) hX hy
  obtain ⟨ε0, ε1⟩ := S.eps
  have m := hf 1 (by norm_num) (Share.mine ρ N) (by omega)
  obtain ⟨a0, a1⟩ := pair S m
  obtain ⟨-, a2⟩ := pair' S m
  have h1 : (f 1 (Share.mine ρ N) : ℝ) * (W.qC / 2 ^ 384) ≤ _ := (cnt m (a := W.qC) 128 (Nat.cast_nonneg _)).2
  have qt : (W.qC : ℝ) ≤ 2 ^ 68 := by exact_mod_cast c.Qt
  have no : (W.qOff : ℝ) ≤ 2 ^ 94 := by exact_mod_cast c.No
  have s₁ : ((W.qOff : ℝ) + W.qC) ^ 2 ≤ (2 ^ 94 + 2 ^ 68) ^ 2 := by gcongr
  have s₂ : (W.qC : ℝ) ^ 2 ≤ (2 ^ 68) ^ 2 := by gcongr
  have s₃ : (W.qC : ℝ) / 2 ^ 128 * Model.Closed.eps Q ≤ 2 ^ 68 / 2 ^ 128 * Model.Closed.eps Q := by gcongr
  have b' := b.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (show (1 : ℝ) / 2 ^ 215 ≤ Model.Closed.eps Q by linarith only [ε0]))
    (zero_le_one.trans c.P))
  have r0 := (mul_nonneg (exp_pos _).le (rpow_nonneg y0 _)).trans b'
  simp only [loose, ch, L.collide, L.factor, L.hideE, L.hideX]
  generalize 1 / Core.passRate (Masked.setting ρ W) * _ = R at b' r0 ⊢
  generalize exp _ * _ ^ (1 - 1 / ((2 ^ 18 : ℕ) : ℝ)) = Y at b' ⊢
  refine (add_le_add le_rfl (flat (y := R + 11 / 10 * Model.Closed.eps Q) ?_ (by linarith only [r0, ε0]))).trans ?_
  · linarith only [b', a1, a2, h1, s₃, ε0]
  · linarith only [a1, s₁, s₂, ε0]

end Rime.BoundSessions.Model.Closed
