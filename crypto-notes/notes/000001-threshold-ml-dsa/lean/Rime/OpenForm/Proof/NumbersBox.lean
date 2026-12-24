import Rime.OpenForm.Proof.NumbersReal
/-! # The terms of one run's sessions and ideal box -/
open Rime.Constants
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Tie.OpenTie.Outer.Num
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Model.Closed hiding ending_pow end_pow box_real Plain Caps Nums Capped
open Rime.Open (setting signer)
variable {v : Gains} {f : ℕ → ℕ → ℕ} {Q : ℕ} {ℓ : Line} {W : World ℓ.n}
def Plain (ℓ : Line) (W : World ℓ.n) (Λ flip : ℕ) : Prop := let F := frame ℓ W; let φ := figOpen ℓ 4096
  ∀ v B weak, Rime.Num.Fresh v F.na → let D := (Core.Single.toIdeal ℓ W mark).run B
  Core.Single.bound ℓ W mark φ vector F.least 480 v B weak ≤ Rime.Num.plain (Core.passRate (setting ℓ W)) (ℓ.K + 2) Λ 4096
    (Rime.Num.ending flip (mlweAt ℓ.dist.exact ((Core.toKey F (.claim weak)).run D)) (Core.unsetBound F φ v D) weak) v F.na
structure Sizes (ℓ : Line) : Prop where (t : 2 ≤ ℓ.t ∧ ℓ.t ≤ 5) (n : ℓ.n ≤ 5) (K : ℓ.K ≤ 125) (P : ℓ.n.choose (ℓ.t - 1) ≤ 10)
structure Nums (Λ flip : ℕ) : Prop where (Λ : Λ ≤ 1587) (lo : 1000 ≤ flip) (hi : flip ≤ 3484)
theorem opened_le (S : Size Q) (L : Lin v f) (z : Sizes ℓ) (c : Capped W) (hP : 1 ≤ 1 / Core.passRate (setting ℓ W)) {Λ flip}
    (u : Nums Λ flip) (H : Plain ℓ W Λ flip) (C' : PieceSet (setting ℓ W)) (weak : Bool) (B) (N : ℕ)
    (hf : ∀ j ≤ 2, ∀ n ≤ 2 ^ 86 + 2 * (Sess.work ℓ * (N + 2)), f j n ≤ Q) :
    let F := frame ℓ W; let T := (Sess.toTries C').run B; let D := (Core.Single.toIdeal ℓ W mark).run T
    opened C' ch weak B v N ≤ 3 * eps Q + streams W.prf ((Sess.toStreams ℓ W weak).run T ()) +
      (if weak then 0 else ∑ j : Sess.Signers W, euf W.identity ((toSigner W.identity j).run ((Sess.toForge C').run B))) +
      1 / Core.passRate (setting ℓ W) * (148 / 100 * (mlweAt ℓ.dist.exact ((Core.toKey F (.claim weak)).run D) ^ power +
        (if weak then 1 else (flip : ℝ) / 1000) * Core.endAdv F (v.under (max · 2) (Sess.work ℓ * (N + 2))) D ^ power) + eps Q) := by
  intro F T D
  generalize hn : Sess.work ℓ * (N + 2) = n at hf ⊢
  have na : W.qS * ℓ.K ≤ 125 * 2 ^ 64 := (Nat.mul_le_mul c.sessions z.K).trans (by norm_num)
  have L' := L.under (max · 2) n
  have fa : F.na = W.qS * ℓ.K := rfl
  have ft : F.tries = 480 := rfl
  have e0 : 0 ≤ Core.endAdv F _ D := end_nonneg S L' (hf _ (by norm_num) _ (by rw [fa, ft]; omega))
  obtain ⟨u0, u1⟩ := unset_le S L' (F := F) (φ := figOpen ℓ 4096) (D := D) (by rw [fa]; omega) rfl rfl rfl
    (hf _ (by norm_num) _ (by rw [fa, ft]; omega)) (hf _ (by norm_num) _ (by omega)) e0
  obtain ⟨p0, p1, p2⟩ := power_mem
  have up := (rpow_le_rpow u0 u1 p0).trans ((sub e0 (by positivity) p0 p1).trans (add_le_add le_rfl
    (rpow_small 299 (by positivity) le_rfl (by push_cast; linarith only [p2]))))
  have x0 : 0 ≤ mlweAt ℓ.dist.exact ((Core.toKey F (.claim weak)).run D) := abs_nonneg _
  have E0 : 0 ≤ Rime.Num.ending flip (mlweAt ℓ.dist.exact ((Core.toKey F (.claim weak)).run D))
      (Core.unsetBound F (figOpen ℓ 4096) (v.under (max · 2) n) D) weak := by unfold Rime.Num.ending; split_ifs <;> positivity
  have hX := (rpow_le_rpow E0 (le_mul_of_one_le_left E0 (by norm_num)) p0).trans
    (ending_pow u.lo (u.hi.trans (by norm_num)) x0 u0 (rpow_nonneg e0 _) up weak)
  have hy := H (v.under (max · 2) n) T weak (le_of_eq (L'.freshX ..).symm)
  simp only [Rime.Num.plain, L'.freshX, L'.freshE] at hy
  obtain ⟨fr0, fr1⟩ := Model.Closed.fresh S (a := f (max 1 2) (8 * F.na + 8 + 1 * n)) (m := F.na)
    (hf _ (by norm_num) _ (by rw [fa]; omega)) (by rw [fa]; omega)
  have k' : ((ℓ.K + 2 : ℕ) : ℝ) ≤ 127 := by exact_mod_cast (by have := z.K; omega : ℓ.K + 2 ≤ 127)
  have Λ' : (Λ : ℝ) ≤ 1587 := by exact_mod_cast u.Λ
  have g0 : 0 ≤ (if weak then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have b := box_real hP E0 fr0 (fr1.trans (by norm_num)) (by positivity) (by positivity) (by push_cast at k' ⊢; linarith only [k', Λ'])
    (rpow_nonneg x0 _) (mul_nonneg g0 (rpow_nonneg e0 _)) (by norm_num) (by norm_num) (by unfold power; norm_num) hX hy
  obtain ⟨ε0, ε1⟩ := S.eps
  have m := hf 1 (by norm_num) n (by omega)
  obtain ⟨a0, a1⟩ := pair S m
  obtain ⟨-, a2⟩ := pair' S m
  have sc : (Sess.seedCount W : ℝ) ≤ 2 ^ 103 := by
    have a := Nat.mul_le_mul (show 2 * (ℓ.K + 4) ≤ 258 by have := z.K; omega) c.offers
    have := c.commits
    exact_mod_cast (show Sess.seedCount W ≤ 2 ^ 103 by unfold Sess.seedCount; omega)
  have h1 : (f 1 n : ℝ) * (Sess.seedCount W / 2 ^ 384) ≤ _ := (cnt m (a := Sess.seedCount W) 128 (Nat.cast_nonneg _)).2
  have no : (W.qOff : ℝ) ≤ 2 ^ 94 := by exact_mod_cast c.offers
  have s₁ : (W.qOff : ℝ) ^ 2 ≤ (2 ^ 94) ^ 2 := by gcongr
  have s₂ : (Sess.seedCount W : ℝ) ^ 2 ≤ (2 ^ 103) ^ 2 := by gcongr
  have s₃ : (Sess.seedCount W : ℝ) / 2 ^ 128 * eps Q ≤ 2 ^ 103 / 2 ^ 128 * eps Q := by gcongr
  have s₄ : (W.qS : ℝ) * ℓ.K * Constants.void ^ 2 ≤ 125 * 2 ^ 64 * (1 / 2 ^ 240) := by
    have : (W.qS : ℝ) * ℓ.K ≤ 125 * 2 ^ 64 := by exact_mod_cast na
    exact mul_le_mul this (le_of_eq (by unfold Constants.void; norm_num)) (sq_nonneg _) (by norm_num)
  have b' := b.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (show (1 : ℝ) / 2 ^ 215 ≤ eps Q by linarith only [ε0]))
    (zero_le_one.trans hP))
  have r0 : 0 ≤ 1 / Core.passRate (setting ℓ W) * (148 / 100 * (mlweAt ℓ.dist.exact ((Core.toKey F (.claim weak)).run D) ^ power +
      (if weak then 1 else (flip : ℝ) / 1000) * Core.endAdv F (v.under (max · 2) n) D ^ power) + eps Q) :=
    mul_nonneg (zero_le_one.trans hP) (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (rpow_nonneg x0 _)
      (mul_nonneg g0 (rpow_nonneg e0 _)))) (by linarith only [ε0]))
  have t0 : 0 ≤ streams W.prf ((Sess.toStreams ℓ W weak).run T ()) := abs_nonneg _
  simp only [opened, ch, hn, L.collide, L.factor, L.hideE, L.hideX]
  generalize 1 / Core.passRate (setting ℓ W) * _ = R at b' r0 ⊢
  refine (add_le_add le_rfl (Model.Closed.flat (y := R + streams W.prf ((Sess.toStreams ℓ W weak).run T ()) + 248 / 100 * eps Q) ?_
    (by linarith only [r0, t0, ε0]))).trans ?_
  · have b'' : Core.Single.bound ℓ W mark (figOpen ℓ 4096) vector (leastM ℓ) 480 (v.under (max · 2) n) T weak ≤ R := b'
    linarith only [b'', a2, h1, s₃, s₄, ε0]
  · linarith only [a1, s₁, s₂, ε0]
end Rime.Tie.OpenTie.Outer.Num
