import MoulinUnaided.Proof.Whole.Coins.DrawnTop
import MoulinUnaided.Proof.Whole.Coins.RealPlain
import MoulinUnaided.Proof.Whole.Coins.SourceTop
import MoulinUnaided.Whole.Coins.Both
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Shared.Games Common Shared.Gauss
set_option exponentiation.threshold 6000
variable {I Q α : Type} {R : Q → Type}

theorem Setting.hop_le (hashed : Hashed) {Γ : Game I R α} (S : Setting Γ) {o : Q → Bool} (A) {v : Gains} {n d h : ℕ}
    (hp : Γ.Profile o (fun _ => false) (fun _ => 1)) (d0 : 0 ≤ S.δ) (rd : Reads S.read S.δ) (hN : Fintype.card S.ι ≤ 2 ^ 100)
    (tb : Tabled n d h) (bv : v.Bounds (marked o) A) (ex : ∀ μ, v.hideX (max 1 1) 0 μ = 2 * √(d * n * μ))
    (ee : ∀ μ, v.hideE (max 1 1) 0 μ = h * μ) :
    (S.m.hashed S.K S.read).chance A ≤ (1 + 1 / 2 ^ 12) *
      (Γ.chance ((apartG I α S.B R S.K).run A) + Fintype.card S.ι * S.K * S.δ) + 1 / 2 ^ 180 := by
  have near := hashed S.ι S.L I Q α S.B R Γ S.m S.K S.read o 1 S.δ A v d0 rd hp bv
  obtain ⟨hq, hd, hh⟩ := tb
  have hq : (n : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have hd : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
  have hh : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
  have hN : (Fintype.card S.ι : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hN
  have n0 : (0 : ℝ) ≤ n := by positivity
  have N0 : (0 : ℝ) ≤ Fintype.card S.ι := by positivity
  have μ1 : (Fintype.card S.ι : ℝ) / 2 ^ 512 ≤ 1 / 2 ^ 412 :=
    (div_le_div_of_nonneg_right hN (by positivity)).trans (by norm_num)
  have μ0 : (0 : ℝ) ≤ Fintype.card S.ι / 2 ^ 512 := by positivity
  simp only [Near, ex, ee] at near
  have dn : (d : ℝ) * n * (Fintype.card S.ι / 2 ^ 512) ≤ 1 / 2 ^ 200 :=
    (mul_le_mul (mul_le_mul hd hq n0 (by positivity)) μ1 μ0 (by positivity)).trans (by norm_num)
  have dn0 : (0 : ℝ) ≤ d * n * (Fintype.card S.ι / 2 ^ 512) := by positivity
  have sx := Real.sq_sqrt dn0
  have sx0 := Real.sqrt_nonneg ((d : ℝ) * n * (Fintype.card S.ι / 2 ^ 512))
  have he : (h : ℝ) * (Fintype.card S.ι / 2 ^ 512) + (Fintype.card S.ι : ℝ) ^ 2 / 2 ^ 513 ≤ 1 / 2 ^ 230 := by
    have a : (h : ℝ) * (Fintype.card S.ι / 2 ^ 512) ≤ 2 ^ 180 * (1 / 2 ^ 412) := mul_le_mul hh μ1 μ0 (by positivity)
    have b : (Fintype.card S.ι : ℝ) ^ 2 / 2 ^ 513 ≤ (2 ^ 100) ^ 2 / 2 ^ 513 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ N0 hN 2) (by positivity)
    have : (2 : ℝ) ^ 180 * (1 / 2 ^ 412) + (2 ^ 100) ^ 2 / 2 ^ 513 ≤ 1 / 2 ^ 230 := by norm_num
    linarith
  have he0 : (0 : ℝ) ≤ (h : ℝ) * (Fintype.card S.ι / 2 ^ 512) + (Fintype.card S.ι : ℝ) ^ 2 / 2 ^ 513 := by positivity
  have L0 : 0 ≤ (S.m.hashed S.K S.read).chance A := ENNReal.toReal_nonneg
  have b0 : 0 ≤ Γ.chance ((apartG I α S.B R S.K).run A) := ENNReal.toReal_nonneg
  have P0 : (0 : ℝ) ≤ Fintype.card S.ι * S.K * S.δ := by positivity
  generalize (S.m.hashed S.K S.read).chance A = L at *
  generalize √((d : ℝ) * n * (Fintype.card S.ι / 2 ^ 512)) = x at *
  generalize (h : ℝ) * (Fintype.card S.ι / 2 ^ 512) + (Fintype.card S.ι : ℝ) ^ 2 / 2 ^ 513 = e at *
  generalize (Fintype.card S.ι : ℝ) * S.K * S.δ = P at *
  generalize Γ.chance ((apartG I α S.B R S.K).run A) = B at *
  generalize (d : ℝ) * n * (Fintype.card S.ι / 2 ^ 512) = D at *
  have a0 : 0 ≤ B + P + e := by linarith
  have sa := Real.sq_sqrt a0
  have s0 := Real.sqrt_nonneg (B + P + e)
  have sl := Real.sq_sqrt L0
  have l0 := Real.sqrt_nonneg L
  have sq : L ≤ (√(B + P + e) + 2 * x) ^ 2 := by nlinarith
  have am : (√(B + P + e) + 2 * x) ^ 2 ≤ (1 + 1 / 2 ^ 12) * (B + P + e) + (1 + 2 ^ 12) * (4 * D) := by
    nlinarith [sq_nonneg (√(B + P + e) / 2 ^ 6 - 2 ^ 7 * x)]
  nlinarith
theorem under_twice (v : Gains) : (v.under (max · 1) 0).under (max · 1) 0 = v.under (max · 1) 0 := by
  simp only [Gains.under, max_assoc, max_self, mul_zero, add_zero]
theorem Hops.under_of (hashed : Hashed) (pass : Passing) {Γ : Game I R α} {o : Q → Bool} (S : Hops Γ o) {F : S.T.Machine}
    (hp : Γ.Profile o (fun _ => false) (fun _ => 1)) (caps : S.Capped F) {c c' y : ℝ} (c0 : 1 / 2 ^ 100 ≤ c) (hc : 2 * c ≤ c')
    (y0 : 0 ≤ y) (hb : ∀ n d h M, Tabled n d h → M ≤ 2 ^ 76 → ((joint n d h).under (max · 1) 0).Bounds o (S.behind F) →
      Sends o (S.behind F) M → ∀ (ι L : Type) (m : Marking ι L Γ) g,
        (m.seeded g).chance (S.behind F) ≤ seeds g (m.solver.run (S.behind F)) + (c + 1.001 * y)) :
    S.Under F c' y := by
  obtain ⟨d0, rd, hN, d0', rd', hN', n, d, h, M, caps, sends, hM, tb⟩ := caps
  obtain ⟨bv, bs⟩ := S.T.behind_meets pass caps sends
  obtain ⟨p1, ⟨ans, r⟩, s0, -⟩ := pass S.S.ι S.S.L I Q α S.S.B R S.S.K o
  have p := tools.passes _ _ _ _ _ _ _ _ (apartG I α S.S.B R S.S.K) (marked o) o _ (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  have bv' := p.1 ⟨()⟩ (S.T.behind F) _ 0 (steps_zero (fun y hy => by cases y <;> simp_all) _ s0) bv
  rw [under_twice] at bv'
  have bs' := p.2.1 (S.T.behind F) M
    ((tools.owns _ _ _ _ _ _ _ _ (apartG I α S.S.B R S.S.K) _ _ _ M bs).2.1 _ _ (apart_budget S.S.K o M))
  have b : Γ.chance (S.behind F) ≤ c + 1.001 * y := chance_le_of (hb n d h M tb hM bv' bs')
  have inner := S.S.hop_le hashed (S.T.behind F) hp d0 rd hN tb bv
    (fun μ => by simp only [Gains.under, joint, Gains.quantum]; norm_num) fun μ => by simp only [Gains.under, joint, Gains.quantum]; norm_num
  have outer := S.T.hop_le hashed F.shadow (counted_profile (p1 Γ S.S.m S.S.read 1 hp)) d0' rd' hN' tb
    (joint_bounds _ _ _ _ _ _ _ _ _ caps) (fun μ => by simp only [joint, Gains.quantum]; norm_num)
    fun μ => by simp only [joint, Gains.quantum]; norm_num
  rw [(counts _ _ _ _ _ _).2] at outer
  have P0 : (0 : ℝ) ≤ Fintype.card S.S.ι * S.S.K * S.S.δ := by positivity
  have P1 : (0 : ℝ) ≤ Fintype.card S.T.ι * S.T.K * S.T.δ := by positivity
  have e1 : (S.S.m.hashed S.S.K S.S.read).chance ((apartG I α S.T.B _ S.T.K).run F.shadow) =
    (S.S.m.hashed S.S.K S.S.read).chance (S.T.behind F) := rfl
  have e2 : Γ.chance ((apartG I α S.S.B R S.S.K).run (S.T.behind F)) = Γ.chance (S.behind F) := rfl
  rw [e1] at outer; rw [e2] at inner
  show (S.T.m.hashed S.T.K S.T.read).chance F.shadow ≤
    c' + 1.002 * (y + Fintype.card S.S.ι * S.S.K * S.S.δ + Fintype.card S.T.ι * S.T.K * S.T.δ)
  generalize (Fintype.card S.S.ι : ℝ) * S.S.K * S.S.δ = P at *
  generalize (Fintype.card S.T.ι : ℝ) * S.T.K * S.T.δ = P' at *
  linarith
end MoulinUnaided.Whole.Draws
