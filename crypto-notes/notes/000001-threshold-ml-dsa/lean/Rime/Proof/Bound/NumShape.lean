import Rime.Proof.Bound.NumEnv
import Rime.Proof.Figures.Rows
import Rime.Proof.Lemmas.Hybrids.TNSound
import Rime.Proof.Lemmas.Renyi.NumLoss
open Rime.Lemmas Rime.Lemmas.RenyiNumbers
noncomputable section
namespace Rime.Num
open Real Rime.Constants
open Rime.Lemmas.Hybrids.TN
open Rime.Lemmas.RenyiNumbers (rup le_rup expNeg exp_neg_le phi_le_exp)
open Rime.Lemmas.GaussianHints (gP mP dBar yOf)

structure Cert where (n : ℕ) (τ : ℤ) (i : ℕ) (pts : List ℕ)
def Cert.t (c : Cert) : ℚ := c.τ / 2 ^ 20
def Cert.hi (c : Cert) : ℚ := (c.pts.getLastD c.i : ℕ) / 2 ^ 16
def cp (s : Shape) (a : ℕ) (c : Cert) : CP := ⟨1 - 1183 ^ 2 / s.V, c.n / 2 ^ 40, (c.n + 1) / 2 ^ 40, s.L / s.Z, a, 0, 1⟩
def shapeOk (s : Shape) (a : ℕ) (c : Cert) (k : ℕ := 49) : Bool := let p := cp s a c
  decide (0 < p.g ∧ 0 < p.sgLo ∧ p.sgLo ^ 2 ≤ p.g ∧ p.g ≤ p.sgHi ^ 2 ∧ 0 < s.nom ∧ 0 ≤ c.hi ∧ 2 * (s.xe * s.nom) / s.Z ≤ c.hi ^ 2 ∧
    3 ≤ cKLo p c.hi ∧ cBh p c.hi * (expNeg (cKLo p c.hi ^ 2 / 2) * c0 * cUh p c.hi ^ 2) ≤ 1 / 2 ^ k ∧ c.t + s.lam * s.xe ≤ -20 ∧
    48 ≤ k ∧ k ≤ 50) &&
  firstOk p c.t (c.i / 2 ^ 16) && chainOk p (s.lam * s.Z / (2 * s.nom)) c.t c.i c.pts
variable {s : Shape} {D a κ : ℕ} {c : Cert} (f : s.Fine D) (h : shapeOk s a c κ = true)
include f
theorem V_pos : (0 : ℝ) < s.V := by have := f.2.2.1; exact_mod_cast (by omega : 0 < s.V)
theorem g_eq : 1 - s.ω ^ 2 = ((cp s a c).g : ℝ) := by
  have := V_pos f; simp only [cp, Shape.ω]; push_cast; rw [div_pow, sq_sqrt this.le]
theorem L_pos : 0 < (cp s a c).L := by
  have : (0 : ℝ) < ((cp s a c).L : ℚ) := by
    simp only [cp]; push_cast; exact div_pos (by exact_mod_cast f.2.2.2.1) f.Z_pos
  exact_mod_cast this
omit f in
theorem M_eq : s.M = exp ((cp s a c).L : ℝ) := by simp only [cp, Shape.M]; push_cast; rfl
theorem gP_eq (b : ℝ) : gP s.ω a s.M b = gAt (cp s a c) b := by
  unfold gP gAt; rw [g_eq (a := a) (c := c) f, M_eq (a := a) (c := c)]; simp [cp]
include h
theorem sound : (cp s a c).Sound := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1, h2, h3, -⟩, -⟩, -⟩ := h
  refine ⟨h0, ?_, le_sqrt_of_sq_le (by exact_mod_cast h2), sqrt_le_iff.2 ⟨?_, by exact_mod_cast h3⟩, h1, ?_, le_rfl, ?_, ?_⟩
  · simp only [cp]; have : (0 : ℚ) ≤ 1183 ^ 2 / s.V := by positivity
    linarith
  · simp only [cp]; push_cast; positivity
  · simp only [cp]; positivity
  · simp only [cp]; norm_num
  · simp [cp, Renyi.Resp.e1]
theorem bmax_le_hi : s.bmax ≤ c.hi := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -, -, -, -, h0, h1, -⟩, -⟩, -⟩ := h
  refine sqrt_le_iff.2 ⟨by exact_mod_cast h0, ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 h1; rw [Shape.xe_cast]; push_cast at this; exact this
theorem gP_le {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ s.XE) : gP s.ω a s.M (s.b (X * s.nom)) ≤ exp (c.t + s.lam * X) := by
  have p := sound f h; have hi := bmax_le_hi f h; have hZ := f.Z_pos
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -, -, -, hn, -⟩, hf⟩, hc⟩ := h
  have hn' : (0 : ℝ) < s.nom := by exact_mod_cast hn
  have sq : s.b (X * s.nom) ^ 2 = 2 * (X * s.nom) / s.Z := sq_sqrt (by positivity)
  have le : s.b (X * s.nom) ≤ c.hi := le_trans (sqrt_le_sqrt (by gcongr)) hi
  have e : ((s.lam * s.Z / (2 * s.nom) : ℚ) : ℝ) * s.b (X * s.nom) ^ 2 = s.lam * X := by rw [sq]; push_cast; field_simp
  rcases (sqrt_nonneg (2 * (X * s.nom) / s.Z)).eq_or_lt with z | pos
  · have z' : s.b (X * s.nom) = 0 := z.symm
    rw [z']; simp [gP, Renyi.Resp.gPlus, Renyi.Resp.kappa, (exp_pos _).le]
  · rw [gP_eq (c := c) f, ← e]
    rcases le_or_gt (s.b (X * s.nom)) (((c.i : ℚ) / 2 ^ 16 : ℚ) : ℝ) with u | u
    · exact first_sound p (L_pos f) (by positivity) hf pos u
    · exact chain_sound p (L_pos f) _ _ hc _ u le
theorem env_le : s.env a ≤ exp c.t := Real.iSup_le (fun X => by
  have := gP_le f h X.2.1 X.2.2
  refine (mul_le_mul_of_nonneg_right this (exp_pos _).le).trans (le_of_eq ?_)
  rw [← exp_add]; congr 1; ring) (exp_pos _).le
theorem top_le : gP s.ω a s.M s.bmax ≤ 1 / 2 ^ 28 := by
  have hx : 0 ≤ s.XE := by
    have := f.XE_pos; by_contra n; have : (0 : ℝ) ≤ s.nom := by positivity
    nlinarith
  refine (gP_le f h hx le_rfl).trans ?_
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have := (Rat.cast_le (K := ℝ)).2 h.1.1.2.2.2.2.2.2.2.2.2.1; push_cast at this; rw [← Shape.xe_cast] at this
  refine (exp_le_exp.2 this).trans ?_
  have := exp_neg_le (y := 20) (by norm_num); push_cast at this
  refine this.trans ?_; unfold expNeg; norm_num
omit f in
theorem cap_le : (1 / 2 ^ 50 : ℝ) ≤ 1 / 2 ^ κ ∧ (1 / 2 ^ κ : ℝ) ≤ 1 / 2 ^ 48 := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, b⟩ := h.1.1.2.2.2.2.2.2.2.2.2.2
  exact ⟨one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two b),
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two a)⟩
theorem mP_le : 0 ≤ mP s.ω s.M s.bmax ∧ s.M * mP s.ω s.M s.bmax ≤ 1 / 2 ^ κ := by
  have p := sound f h; have hi := bmax_le_hi f h; have hb := f.bmax_pos; have hM := f.one_lt_M
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -, -, -, -, -, -, h3, hm, -⟩, -⟩, -⟩ := h
  refine ⟨div_nonneg (mul_nonneg (div_nonneg hb.le (sqrt_nonneg _)) (Renyi.Resp.ps_nonneg _)) (by linarith), ?_⟩
  have k := kLo_le _ p hb hi h3 (L_pos f)
  have h3' : (3 : ℝ) ≤ cKLo (cp s a c) c.hi := by exact_mod_cast h3
  have e := etaPlus_le (g := (cp s a c).g) (L := (cp s a c).L) (by exact_mod_cast p.g0) hb (h3'.trans k)
  unfold mP; rw [g_eq (a := a) (c := c) f, M_eq (a := a) (c := c), mul_comm, ← le_div_iff₀ (exp_pos _)]
  refine e.trans (div_le_div_of_nonneg_right ?_ (exp_pos _).le)
  have hm' := (Rat.cast_le (K := ℝ)).2 hm; push_cast at hm'
  refine le_trans ?_ hm'
  have b1 : bgT (cp s a c).g s.bmax ≤ (cBh (cp s a c) c.hi : ℝ) := by
    unfold bgT cBh; push_cast
    exact div_le_div₀ (hb.trans_le hi).le hi (by exact_mod_cast p.sg0) p.lo
  have u1 : (kgT (cp s a c).g (cp s a c).L s.bmax)⁻¹ ≤ (cUh (cp s a c) c.hi : ℝ) := by
    have : (((1 / cKLo (cp s a c) c.hi : ℚ)) : ℝ) ≤ cUh (cp s a c) c.hi := by unfold cUh; exact_mod_cast le_rup _
    refine le_trans ?_ this
    push_cast; rw [one_div]; exact inv_anti₀ (by linarith) k
  have f1 : RenyiNumbers.phi (kgT (cp s a c).g (cp s a c).L s.bmax) ≤ (expNeg (cKLo (cp s a c) c.hi ^ 2 / 2) : ℝ) * c0 := by
    refine (phi_anti (by linarith) k).trans ((phi_le_exp _).trans ?_)
    have := exp_neg_le (y := cKLo (cp s a c) c.hi ^ 2 / 2) (by positivity); push_cast at this
    rw [neg_div, show (7978847 / 10000000 / 2 : ℝ) = (c0 : ℝ) by unfold c0; norm_num]
    exact mul_le_mul_of_nonneg_right this (by unfold c0; norm_num)
  have q0 := (RenyiNumbers.phi_pos (kgT (cp s a c).g (cp s a c).L s.bmax)).le
  have u0 : 0 ≤ (kgT (cp s a c).g (cp s a c).L s.bmax)⁻¹ := inv_nonneg.2 (by linarith)
  exact mul_le_mul b1 (mul_le_mul f1 (pow_le_pow_left₀ u0 u1 2) (by positivity) (q0.trans f1)) (by positivity)
    ((div_nonneg hb.le (sqrt_nonneg _)).trans b1)
end Rime.Num
