import Rime.Estimates.Proof.Statement.Num
import Rime.Estimates.Repair.Proof.HashBytes.Code
import Rime.Estimates.Repair.Proof.Statement.Terms
import Rime.Proof.Closed.Layers
open Rime.Constants Rime.Estimates.Bound Rime.Estimates.Figs
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Estimates.Repair.Closed
open Classical Real Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Closed (Lin pw sub expo expo_mem eps Size cnt pair pair' tiny)
open Rime.Bound (rpow_small exp_le)
theorem exp_of {x s c : ℝ} (h : x ≤ s) (s0 : 0 ≤ s) (s1 : s < 256) (hc : (1 / (1 - s / 256)) ^ 256 ≤ c) : exp x ≤ c := by
  have e : exp x = exp (x / 256) ^ 256 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  exact (pow_le_pow_left₀ (exp_pos _).le (exp_le (y := s / 256) (by linarith) (by positivity) (by linarith)) 256).trans hc
theorem exp_grid {x : ℝ} (h : x ≤ 3975 / 10000) : exp x ≤ 14895 / 10000 := exp_of h (by norm_num) (by norm_num) (by norm_num)
theorem exp_stock {x : ℝ} (h : x ≤ 176 / 1000) : exp x ≤ 1195 / 1000 := exp_of h (by norm_num) (by norm_num) (by norm_num)
theorem ending_pow {flip : ℕ} (f0 : 1000 ≤ flip) (f1 : flip ≤ 4000) {x U e : ℝ} (x0 : 0 ≤ x) (u0 : 0 ≤ U) (e0 : 0 ≤ e)
    (hu : U ^ expo ≤ e + 1 / 2 ^ 299) (weak) :
    ((1 + 1 / 2 ^ 31) * Num.ending flip x U weak) ^ expo ≤
      (1 + 1 / 2 ^ 13) * (x ^ expo + (if weak then 1 else (flip : ℝ) / 1000) * e) + 3 / 2 ^ 218 := by
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have g0 : (1 : ℝ) ≤ flip / 1000 := by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 1000 ≤ flip)
  have g1 : (flip : ℝ) / 1000 ≤ 4 := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : flip ≤ 4 * 1000)
  have s₁ : (1 / 2 ^ 218 : ℝ) ^ expo ≤ 1 / 2 ^ 217 := rpow_small 217 (by positivity) le_rfl (by norm_num; linarith)
  have s₂ : (1 / 2 ^ 307 : ℝ) ^ expo ≤ 1 / 2 ^ 306 := rpow_small 306 (by positivity) le_rfl (by norm_num; linarith)
  have xp := rpow_nonneg x0 expo
  have d0 : (0 : ℝ) ≤ 1 / 2 ^ 218 := by positivity
  have top {T t : ℝ} (T0 : 0 ≤ T) (ht : T ^ expo ≤ t) :
      ((1 + 1 / 2 ^ 31) * ((1 + 1 / 2 ^ 20) * ((1 + 1 / 2 ^ 14) * (x + 1 / 2 ^ 218 + T)))) ^ expo ≤
      (1 + 1 / 2 ^ 31) * ((1 + 1 / 2 ^ 20) * ((1 + 1 / 2 ^ 14) * (x ^ expo + 1 / 2 ^ 217 + t))) := by
    refine (pw (by norm_num) (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ((pw (by norm_num) (by positivity) p0 p1).trans
      (mul_le_mul_of_nonneg_left ((pw (by norm_num) (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
        (by norm_num))) (by norm_num))
    exact (sub (by positivity) T0 p0 p1).trans (add_le_add ((sub x0 d0 p0 p1).trans (add_le_add le_rfl s₁)) ht)
  cases weak
  · simp only [Num.ending, Bool.false_eq_true, if_false]
    generalize (flip : ℝ) / 1000 = g at *
    have gp : 0 ≤ g := by linarith
    have t : ((1 + 1 / 2 ^ 31) * (g * ((1 + 1 / 2 ^ 20) * U) + 1 / 2 ^ 307)) ^ expo ≤
        (1 + 1 / 2 ^ 31) * (g * ((1 + 1 / 2 ^ 20) * (e + 1 / 2 ^ 299)) + 1 / 2 ^ 306) := by
      refine (pw (by norm_num) (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (sub (by positivity) (by positivity) p0 p1).trans (add_le_add ?_ s₂)
      exact (pw g0 (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ((pw (by norm_num) u0 p0 p1).trans
        (mul_le_mul_of_nonneg_left hu (by norm_num))) gp)
    refine (top (by positivity) t).trans ?_
    have ge := mul_nonneg gp e0
    linarith
  · simp only [Num.ending, if_true]
    refine (top u0 hu).trans ?_
    linarith
theorem box_real {y X fr mk l L z α β γ s b c : ℝ} (y0 : 0 ≤ y) (X0 : 0 ≤ X) (fr0 : 0 ≤ fr) (fr1 : fr ≤ 1 / 2 ^ 300)
    (l0 : 0 ≤ l) (L0 : 0 ≤ L) (hs : mk + l + L ≤ s) (hb : ∀ x ≤ s, exp x ≤ b) (b2' : b ≤ 2) (hc : b * (1 + 1 / 2 ^ 13) ≤ c) (z0 : 0 ≤ z)
    (c1 : γ ≤ 1) (c2 : 217 / 218 ≤ γ) (b1 : β * γ ≤ 1) (b2 : 299 / 300 ≤ β * γ) (hp : expo = α * (β * γ))
    (hX : X ^ expo ≤ (1 + 1 / 2 ^ 13) * z + 3 / 2 ^ 218)
    (hy : y ≤ 1 / 2 ^ 218 + exp l * ((√(exp L * X ^ α + fr) + 0) ^ 2) ^ β) :
    exp mk * y ^ γ ≤ c * z + 1 / 2 ^ 214 := by
  have Xp := rpow_nonneg X0 α
  have Y0 : 0 ≤ exp L * X ^ α + fr := by positivity
  rw [add_zero, sq_sqrt Y0] at hy
  have c0 : (0 : ℝ) ≤ γ := by linarith only [c2]
  have b0 : (0 : ℝ) ≤ β * γ := by linarith only [b2]
  have s₁ : (1 / 2 ^ 218 : ℝ) ^ γ ≤ 1 / 2 ^ 217 := rpow_small 217 (by positivity) le_rfl (by push_cast; linarith only [c2])
  have s₂ : fr ^ (β * γ) ≤ 1 / 2 ^ 299 := rpow_small 299 fr0 fr1 (by push_cast; linarith only [b2])
  have a : ((exp L * X ^ α + fr) ^ β) ^ γ ≤ exp L * X ^ expo + 1 / 2 ^ 299 := by
    rw [← rpow_mul Y0]
    refine (sub (by positivity) fr0 b0 b1).trans (add_le_add ((pw (one_le_exp L0) Xp b0 b1).trans (le_of_eq ?_)) s₂)
    rw [← rpow_mul X0, hp]
  have Z0 := rpow_nonneg Y0 β
  have k : y ^ γ ≤ 1 / 2 ^ 217 + exp l * (exp L * X ^ expo + 1 / 2 ^ 299) :=
    (rpow_le_rpow y0 hy c0).trans ((sub (by positivity) (by positivity) c0 c1).trans (add_le_add s₁ ((pw (one_le_exp l0) Z0 c0 c1).trans
      (mul_le_mul_of_nonneg_left a (exp_pos _).le))))
  refine (mul_le_mul_of_nonneg_left k (exp_pos _).le).trans ?_
  have e₁ : exp mk ≤ 2 := (hb _ (by linarith only [hs, l0, L0])).trans b2'
  have e₂ : exp mk * exp l ≤ 2 := by rw [← exp_add]; exact (hb _ (by linarith only [hs, L0])).trans b2'
  have e₃ : exp mk * exp l * exp L ≤ b := by rw [← exp_add, ← exp_add]; exact hb _ hs
  have bp : 0 ≤ b := le_trans (by positivity) e₃
  have r : exp mk * exp l * exp L * X ^ expo ≤ b * ((1 + 1 / 2 ^ 13) * z + 3 / 2 ^ 218) := mul_le_mul e₃ hX (rpow_nonneg X0 _) bp
  have r' : b * (1 + 1 / 2 ^ 13) * z ≤ c * z := mul_le_mul_of_nonneg_right hc z0
  have q : exp mk * (1 / 2 ^ 217 + exp l * (exp L * X ^ expo + 1 / 2 ^ 299)) =
      exp mk * (1 / 2 ^ 217) + exp mk * exp l * exp L * X ^ expo + exp mk * exp l * (1 / 2 ^ 299) := by ring
  have q' : b * ((1 + 1 / 2 ^ 13) * z + 3 / 2 ^ 218) = b * (1 + 1 / 2 ^ 13) * z + b * (3 / 2 ^ 218) := by ring
  rw [q]; rw [q'] at r; linarith only [e₁, e₂, r, r', b2']

variable {v : Gains} {f : ℕ → ℕ → ℕ} {Q : ℕ}
theorem fresh (S : Size Q) {a m : ℕ} (ha : a ≤ Q) (hm : m ≤ 2 ^ 84) :
    0 ≤ (a : ℝ) * m * (ec * cell) ∧ (a : ℝ) * m * (ec * cell) ≤ 1 / 2 ^ 302 := by
  have a' : (a : ℝ) ≤ 2 ^ 256 := by exact_mod_cast ha.trans S.hi
  have m' : (m : ℝ) ≤ 2 ^ 84 := by exact_mod_cast hm
  exact ⟨mul_nonneg (by positivity) tiny.1, (mul_le_mul (mul_le_mul a' m' (by positivity) (by positivity)) tiny.2 tiny.1
    (by positivity)).trans (by norm_num)⟩
theorem sq_le (S : Size Q) {a : ℕ} (h : a ≤ 2 ^ 70) : (a : ℝ) ^ 2 ≤ 2 ^ 240 * (a * Model.Closed.eps Q) := by
  have a' : (a : ℝ) ≤ 2 ^ 240 * Model.Closed.eps Q := by
    have : (a : ℝ) ≤ 2 ^ 70 := by exact_mod_cast h
    linarith [S.eps.1]
  rw [sq, mul_left_comm]; exact mul_le_mul_of_nonneg_left a' (Nat.cast_nonneg _)
theorem problem_nonneg (d l D) : 0 ≤ Piece.problem d l D := by cases d <;> exact abs_nonneg _
theorem end_nonneg (S : Size Q) (L : Lin v f) {F : Rest.Core.Frame} {D} (h : f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) ≤ Q) :
    0 ≤ Rest.Core.endAdv F v D := by
  refine le_min ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg ?_)
  rw [(L.under _ _).factor]; exact (pair' S h).1
theorem unset_le (S : Size Q) (L : Lin v f) {F : Rest.Core.Frame} {φ : Rest.Core.Figures} (hn : F.na ≤ 2 ^ 73) (ht : F.tries = 512)
    (he : φ.e = ec) (hc : φ.cell = cell) {D} (h₁ : f 1 (8 * (F.na * (F.tries + 1)) + 8) ≤ Q) (h₂ : f 1 8 ≤ Q)
    (e0 : 0 ≤ Rest.Core.endAdv F v D) : 0 ≤ Rest.Core.unsetBound F φ v D ∧ Rest.Core.unsetBound F φ v D ≤ Rest.Core.endAdv F v D + 1 / 2 ^ 300 := by
  have hm : F.na * (F.tries + 1) ≤ 2 ^ 83 := by rw [ht]; omega
  obtain ⟨a0, a1⟩ := fresh S h₁ (m := F.na * (F.tries + 1)) (by omega)
  obtain ⟨b0, b1⟩ := fresh S h₂ (m := 2 * (F.na * (F.tries + 1))) (by omega)
  simp only [Rest.Core.unsetBound, he, hc, L.hideX, L.hideE, L.freshX, L.freshE, abs_zero]
  have e : (f 1 8 : ℝ) * (2 * ((F.na * (F.tries + 1) : ℕ) : ℝ) * ec * cell) =
      f 1 8 * ((2 * (F.na * (F.tries + 1)) : ℕ) : ℝ) * (ec * cell) := by push_cast; ring
  rw [e, abs_of_nonneg b0, add_zero, sq_sqrt (add_nonneg e0 a0)]
  constructor <;> linarith
theorem end_pow (S : Size Q) (L : Lin v f) {F : Rest.Core.Frame} {D} (h : f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) ≤ Q)
    {e : ℝ} (he : selfTarget ((Rest.Core.toSis F).run D) ^ expo ≤ e ∨
      forge (fun _ => unif _) (Rime.rename ((Rest.Core.toMu F).run D)) ^ expo + Model.Closed.eps Q ≤ e) : Rest.Core.endAdv F v D ^ expo ≤ e := by
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have e0 := end_nonneg (D := D) S L h
  rcases he with he | he
  · exact (rpow_le_rpow e0 (min_le_left _ _) p0).trans he
  · refine (rpow_le_rpow e0 (min_le_right _ _) p0).trans (le_trans ?_ he)
    rw [(L.under _ _).factor]
    obtain ⟨ε0, ε1⟩ := S.eps
    have ε : 0 < Model.Closed.eps Q := by linarith only [ε0]
    have a : (f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) : ℝ) ≤ Q := by exact_mod_cast h
    have z := (pair' S h).1
    refine (sub ENNReal.toReal_nonneg z p0 p1).trans (add_le_add le_rfl ?_)
    have b : (f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) : ℝ) * (f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) - 1) / 2 /
        ((2 ^ 512 : ℕ) : ℝ) ≤ Model.Closed.eps Q ^ (2 : ℝ) := by
      generalize f 2 _ = m at *
      have : (m : ℝ) * (m - 1) ≤ Q * Q := (mul_le_mul_of_nonneg_left (by linarith only [a] : (m : ℝ) - 1 ≤ Q) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _))
      have q0 : (0 : ℝ) ≤ Q * Q := by positivity
      rw [Nat.cast_pow, Nat.cast_ofNat, rpow_two]; unfold Model.Closed.eps; rw [div_pow, sq]; linarith only [this, q0]
    refine (rpow_le_rpow z b p0).trans ?_
    rw [← rpow_mul ε.le]
    exact (rpow_le_rpow_of_exponent_ge ε ε1 (by linarith only [p2] : 1 ≤ 2 * expo)).trans (le_of_eq (rpow_one _))

variable {ρ : Row} {W : World ρ.n}
def orders : Choice := ⟨4096, 2 ^ 18, 512⟩
def Boxed (ρ : Row) (W : World ρ.n) (k Λ flip : ℕ) : Prop := let F := Rest.Core.Many.frame ρ W 512; let φ := figFlags ρ 4096
  ∀ (C' : PieceSet (Masked.setting ρ W)) v B weak, Num.Fresh v F.na → let D := (Rest.Core.Many.toIdeal C').run B
  Rest.Core.Many.bound C' φ (ec - 1) (fR (ofRow ρ) 4096 (ofRow ρ).bmax) 512 v B weak ≤
    Num.plain k Λ 4096 ((1 + 1 / 2 ^ 31) * Num.ending flip
      (Piece.problem ρ.dist ρ.family ((Rest.Core.toGrid F (.claim weak)).run D)) (Rest.Core.unsetBound F φ v D) weak) v F.na
structure Nums (ρ : Row) (k Λ flip : ℕ) (c : ℝ) : Prop where
  (lo : 1000 ≤ flip) (hi : flip ≤ 4000)
  (sum : ∃ s b : ℝ, 1280 * (ρ.K * ρ.n : ℕ) / 2 ^ 30 + k / 128000 + Λ / 4096 ≤ s ∧ (∀ x ≤ s, exp x ≤ b) ∧ b ≤ 2 ∧ b * (1 + 1 / 2 ^ 13) ≤ c)
theorem masked_le (S : Size Q) (L : Lin v f) (hK : ρ.K ≤ 480) (hO : W.qOff ≤ 2 ^ 94) (hT : W.qC ≤ 2 ^ 68) (hS : W.qS ≤ 2 ^ 64)
    {k Λ flip c} (u : Nums ρ k Λ flip c) (H : Boxed ρ W k Λ flip)
    (C' : PieceSet (Masked.setting ρ W)) (weak : Bool) (B) (N : ℕ) (hf : ∀ j ≤ 2, ∀ n ≤ 2 ^ 87 + 2 * Rest.Share.mine ρ N, f j n ≤ Q) :
    let F := Rest.Core.Many.frame ρ W 512; let D := (Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run B)
    masked C' orders weak B v N ≤ 2 * Model.Closed.eps Q + c *
      (Piece.problem ρ.dist ρ.family ((Rest.Core.toGrid F (.claim weak)).run D) ^ expo + (if weak then 1 else (flip : ℝ) / 1000) *
        Rest.Core.endAdv F (v.under (max · 2) (Rest.Share.mine ρ N)) D ^ expo) := by
  intro F D
  obtain ⟨s, b, hs, hb, b2, hc⟩ := u.sum
  have na : W.qS * ρ.K ≤ 480 * 2 ^ 64 := (Nat.mul_le_mul hS hK).trans (by norm_num)
  have L' := L.under (max · 2) (Rest.Share.mine ρ N)
  have fa : F.na = W.qS * ρ.K := rfl
  have ft : F.tries = 512 := rfl
  have e0 : 0 ≤ Rest.Core.endAdv F _ D := end_nonneg S L' (hf _ (by norm_num) _ (by rw [fa, ft]; omega))
  obtain ⟨u0, u1⟩ := unset_le S L' (F := F) (φ := figFlags ρ 4096) (D := D) (by rw [fa]; omega) rfl rfl rfl
    (hf _ (by norm_num) _ (by rw [fa, ft]; omega)) (hf _ (by norm_num) _ (by omega)) e0
  obtain ⟨p0, p1, p2⟩ := expo_mem
  have up := (rpow_le_rpow u0 u1 p0).trans ((sub e0 (by positivity) p0 p1).trans (add_le_add le_rfl
    (rpow_small 299 (by positivity) le_rfl (by push_cast; linarith only [p2]))))
  have x0 := problem_nonneg ρ.dist ρ.family ((Rest.Core.toGrid F (.claim weak)).run D)
  have hX := ending_pow u.lo u.hi x0 u0 (rpow_nonneg e0 _) up weak
  have hy := H C' (v.under (max · 2) (Rest.Share.mine ρ N)) ((Rest.Share.toSums C').run B) weak (le_of_eq (L'.freshX ..).symm)
  simp only [Num.plain, L'.freshX, L'.freshE] at hy
  obtain ⟨fr0, fr1⟩ := fresh S (a := f (max 1 2) (8 * F.na + 8 + 1 * Rest.Share.mine ρ N)) (m := F.na)
    (hf _ (by norm_num) _ (by rw [fa]; omega)) (by rw [fa]; omega)
  have d : (Rest.Share.drawn ρ W : ℝ) ≤ 2 ^ 68 * (ρ.K * ρ.n : ℕ) := by
    have : Rest.Share.drawn ρ W ≤ 2 ^ 68 * (ρ.K * ρ.n) := by unfold Rest.Share.drawn; rw [mul_assoc]; exact Nat.mul_le_mul_right _ hT
    exact_mod_cast this
  have g0 : 0 ≤ (if weak then 1 else (flip : ℝ) / 1000) := by split_ifs <;> positivity
  have E0 : 0 ≤ Num.ending flip (Piece.problem ρ.dist ρ.family ((Rest.Core.toGrid F (.claim weak)).run D)) (Rest.Core.unsetBound F (figFlags ρ 4096)
      (v.under (max · 2) (Rest.Share.mine ρ N)) D) weak := by unfold Num.ending; split_ifs <;> positivity
  have y0 : 0 ≤ Rest.Core.Many.bound C' (figFlags ρ 4096) (ec - 1) (fR (ofRow ρ) 4096 (ofRow ρ).bmax) 512
      (v.under (max · 2) (Rest.Share.mine ρ N)) ((Rest.Share.toSums C').run B) weak :=
    add_nonneg (add_nonneg (zpow_nonneg zero_le_two _) (zpow_nonneg zero_le_two _))
      (mul_nonneg (exp_pos _).le (rpow_nonneg (sq_nonneg _) _))
  have z0 := add_nonneg (rpow_nonneg x0 expo) (mul_nonneg g0 (rpow_nonneg e0 expo))
  have b' := box_real (mk := 1280 * Rest.Share.drawn ρ W * ((2 ^ 18 : ℕ) : ℝ) / 2 ^ 116) (γ := 1 - 1 / ((2 ^ 18 : ℕ) : ℝ)) (s := s) y0
    (mul_nonneg (by norm_num) E0) fr0 (fr1.trans (by norm_num))
    (by positivity) (by positivity) (by rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]; linarith only [d, hs]) hb b2 hc z0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold expo; norm_num) hX hy
  obtain ⟨ε0, ε1⟩ := S.eps
  have m := hf 1 (by norm_num) (Rest.Share.mine ρ N) (by omega)
  obtain ⟨a0, a1⟩ := pair S m
  obtain ⟨-, a2⟩ := pair' S m
  have h1 : (f 1 (Rest.Share.mine ρ N) : ℝ) * (W.qC / 2 ^ 384) ≤ _ := (cnt m (a := W.qC) 128 (Nat.cast_nonneg _)).2
  have qt : (W.qC : ℝ) ≤ 2 ^ 68 := by exact_mod_cast hT
  have no : (W.qOff : ℝ) ≤ 2 ^ 94 := by exact_mod_cast hO
  have s₁ : (W.qOff : ℝ) ^ 2 ≤ (2 ^ 94) ^ 2 := by gcongr
  have s₂ : (W.qC : ℝ) ^ 2 ≤ (2 ^ 68) ^ 2 := by gcongr
  have s₃ : (W.qC : ℝ) / 2 ^ 128 * Model.Closed.eps Q ≤ 2 ^ 68 / 2 ^ 128 * Model.Closed.eps Q := by gcongr
  have bp : 0 ≤ b := (exp_pos s).le.trans (hb s le_rfl)
  have r0 := mul_nonneg ((mul_nonneg bp (by norm_num)).trans hc) z0
  simp only [masked, orders, L.collide, L.factor, L.hideE, L.hideX]
  generalize c * _ = R at b' r0 ⊢
  generalize exp _ * _ ^ (1 - 1 / ((2 ^ 18 : ℕ) : ℝ)) = Y at b' ⊢
  refine (add_le_add le_rfl (Model.Closed.flat (y := R + 11 / 10 * Model.Closed.eps Q) ?_ (by linarith only [r0, ε0]))).trans ?_
  · linarith only [b', a1, a2, h1, s₃, ε0]
  · linarith only [a1, s₁, s₂, ε0]
end Rime.Estimates.Repair.Closed
