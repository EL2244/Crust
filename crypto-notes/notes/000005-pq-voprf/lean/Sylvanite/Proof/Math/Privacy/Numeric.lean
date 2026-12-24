import Sylvanite.Spec.Math.Privacy.Numeric
import Sylvanite.Proof.Math.Privacy.Theorem1
import Sylvanite.Proof.Math.Privacy.Short
/-!
# Privacy of one attempt and the norm test from a finite check on a suite's constants
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Params

namespace Consts
variable (c : Consts)

/-- The widths are positive and as the constants say. -/
structure Widths (sβ sr sw sy sy' : ℝ) : Prop where
  pos : 0 < sβ ∧ 0 < sr ∧ 0 < sw ∧ 0 < sy ∧ 0 < sy'
  β : 214308 / 100 * c.Wβ ≤ 4 ^ c.κ * sβ ^ 2
  r : 214308 / 100 * c.Wr ≤ sr ^ 2
  w : 214308 / 100 * c.Ww ≤ sw ^ 2
  y : 214308 / 100 * c.Wy ≤ sy ^ 2
  y' : 214308 / 100 * c.Wy' ≤ sy' ^ 2
  β_le : 4 ^ c.κ * sβ ^ 2 ≤ 214310 / 100 * c.Wβ
  r_le : sr ^ 2 ≤ 214310 / 100 * c.Wr
  w_le : sw ^ 2 ≤ 214310 / 100 * c.Ww

end Consts

/-- Privacy of one attempt for a suite whose constants pass the check: distance err / 2^108 plus twice the
errors of the samplers and of the mask. -/
theorem viewHides_of_fits {S : Suite} {X : S.cl.Sim} {J J' : Type} [Fintype J] [DecidableEq J]
    [Fintype J'] [DecidableEq J'] (F : ProjForm S X J J') {c : Consts} (hc : c.Fits S.P)
    (hJ : Fintype.card J = c.J) (hJ' : Fintype.card J' = c.J')
    {sβ sr sw sy sy' : ℝ} (hW : c.Widths sβ sr sw sy sy') {ctr} {εw εβ εr εy : ℝ≥0∞}
    (hS : Samplers S sβ sr sw ctr εw εβ εr)
    (hm : Close εy (S.Dmask.map F.y) (idealMask J J' sy sy')) :
    S.ViewHides X c.Good (2 * (εw + (εβ + (εr + εr)) + εy) + c.err / 2 ^ 108) := by
  have h := hc.ok
  simp only [Consts.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hk⟩, hpos⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, t1⟩, t2⟩, hb⟩, he⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hpos
  obtain ⟨q1, q2, q3, q4, q5⟩ := hW.pos
  have hd' := Nat.even_iff.2 hd
  have cτ : ((c.τ : ℚ) : ℝ) = (c.τn : ℝ) / c.τd := by simp [Consts.τ]
  have hτ := hc.τ
  rw [← cτ] at hτ
  have hτ0 : (0 : ℝ) ≤ c.τ := by rw [cτ]; positivity
  have k0 : (0 : ℝ) < c.kε := by exact_mod_cast (by omega : 0 < c.kε)
  have e0 : (0 : ℝ) < c.η2 := by simp only [Consts.η2]; push_cast; positivity
  have hη : 0 < √(c.η2 : ℝ) := Real.sqrt_pos.2 e0
  have hε : eps1 √(c.η2 : ℝ) ≤ 2 * (1 / 2) ^ c.kε * (1 + 1 / 1024) :=
    eps1_le_two_pow hη hk (by
      rw [Real.sq_sqrt e0.le]; simp only [Consts.η2]; push_cast; nlinarith)
  have hε1 : eps1 √(c.η2 : ℝ) ≤ 1 := hε.trans (by
    have : (1 / 2 : ℝ) ^ c.kε ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith)
  have a0 : √(c.a1 : ℝ) ^ 2 = c.a1 := Real.sq_sqrt (by positivity)
  have hG : ∀ w : S.P.PkWit, c.Good w → KeyBounds w c.a1 ((c.σv + c.σk) ^ 2) c.Φ1
      ((c.v + c.u) ^ 2) := fun w hw => by
    have := keyBounds_of_K1s (σk := c.σk) (v := c.v) (u := c.u) (Φ₁ := c.Φ1) hd' hτ hw
      (by positivity) (by simpa using (Rat.cast_le (K := ℝ)).2 h1)
      (h2.imp (fun h => by exact_mod_cast h) fun h => ⟨by positivity, by exact_mod_cast h⟩)
      (by positivity) (by exact_mod_cast h3)
      (h4.imp (fun h => by rw [a0]; exact_mod_cast h) fun h => by exact_mod_cast h)
    rwa [a0] at this
  have budget : 1 / sβ ^ 2 + ((c.a1 : ℝ) / sr ^ 2 + (c.σv + c.σk) ^ 2 / sw ^ 2) +
      (c.u1 ^ 2 : ℕ) / sy ^ 2 + (c.u2 ^ 2 : ℕ) / sy' ^ 2 ≤ 1 / √(c.η2 : ℝ) ^ 2 := by
    have hb' := (Rat.cast_le (K := ℝ)).2 hb
    simp only [Consts.s02] at hb'
    push_cast at hb' ⊢
    rw [Real.sq_sqrt e0.le]
    refine le_trans ?_ hb'
    have : 1 / sβ ^ 2 ≤ 4 ^ c.κ / (214308 / 100 * (c.Wβ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hW.β
    gcongr
    exacts [hW.r, hW.w, hW.y, hW.y']
  intro ck tag h w xs h₁ h₂ h₃ h₄
  refine (viewHides F hS hm q1 q2 q3 q4 q5 hη hε1 hd' hτ hG (by positivity) (by positivity) budget
    c.k1 c.k2 ck tag h w xs h₁ h₂ h₃ h₄).mono ?_
  rw [thm1Err, hJ, hJ', hc.t2]
  gcongr
  have T1 := (binTail_mono c.J c.k1 (u2 := (c.u1 ^ 2 : ℕ)) (by positivity) (by positivity)
    (by positivity) (F2 := S.P.G * S.P.N * (c.Φ1 + (S.P.e + 1) * S.P.m * (1 + S.P.L ^ 2) *
      ((c.t2 : ℤ) : ℝ) + S.P.e * S.P.m * (1 + S.P.Fh2)))
    (s2 := c.a1 + (1 + S.P.L ^ 2) * c.τ + S.P.e * (1 + S.P.d / 2 * S.P.Fh2))
    (by exact_mod_cast h6) (by simpa using (Rat.cast_le (K := ℝ)).2 h5) le_rfl).trans (binTail_le_of_nat t1)
  have T2 := binTail_le_of_nat t2
  have he' := (Rat.cast_le (K := ℝ)).2 he
  push_cast at T2 he'
  calc _ ≤ ENNReal.ofReal (4 * (S.P.G * ((S.P.e + 1) * S.P.m * S.P.N)) *
          (2 * (1 / 2) ^ c.kε * (1 + 1 / 1024))) +
        (ENNReal.ofReal (1 / 2 ^ c.b1) + ENNReal.ofReal (1 / 2 ^ c.b2)) := by
        gcongr
        simpa using T2
    _ ≤ ENNReal.ofReal (c.err / 2 ^ 108) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal he'
    _ = c.err / 2 ^ 108 := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp

/-- The norm test of Blind fails with probability at most 2^(-126) plus the samplers' error. -/
theorem shortWhp_of_fits {S : Suite} {c : Consts} (hc : c.Fits S.P)
    {sβ sr sw sy sy' : ℝ} (hW : c.Widths sβ sr sw sy sy') {ctr} {εw εβ εr : ℝ≥0∞}
    (hS : Samplers S sβ sr sw ctr εw εβ εr) (hctr : ∀ δ ∈ ctr.support, ∀ i, |δ i| ≤ 1 / 2) :
    S.ShortWhp (1 / 2 ^ 126 + (εw + (εβ + (εr + εr)))) := by
  have h := hc.ok
  simp only [Consts.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, -⟩, -, p2, p3, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have h := hc.shortOk
  simp only [Consts.shortOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, h0⟩, b1, b2, b3, b4⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  obtain ⟨q1, q2, q3, -, -⟩ := hW.pos
  have h0' : (4 : ℝ) * 4 ^ c.κ ≤ 2143 * c.Wβ := by exact_mod_cast h0
  have p2' : (1 : ℝ) ≤ c.Wr := by exact_mod_cast p2
  have p3' : (1 : ℝ) ≤ c.Ww := by exact_mod_cast p3
  have k0 : (0 : ℝ) < 4 ^ c.κ := by positivity
  have w0 : (0 : ℝ) ≤ c.Wβ := by positivity
  replace h1 := (Rat.cast_le (K := ℝ)).2 h1
  replace h2 := (Rat.cast_le (K := ℝ)).2 h2
  replace h3 := (Rat.cast_le (K := ℝ)).2 h3
  replace h4 := (Rat.cast_le (K := ℝ)).2 h4
  replace h5 := (Rat.cast_le (K := ℝ)).2 h5
  replace h6 := (Rat.cast_le (K := ℝ)).2 h6
  simp only [Consts.τ] at h4
  push_cast at h1 h2 h3 h4 h5 h6
  intro K h xs hh
  refine (shortWhp (η := 2) hS hctr two_pos
    ((eps1_le_two_pow two_pos (k := 12) (by norm_num) (by norm_num)).trans (by norm_num))
    (le_of_sq_le_sq (le_of_mul_le_mul_left (by linarith [hW.β]) k0) q1.le)
    (le_of_sq_le_sq (by linarith [hW.r]) q2.le) (le_of_sq_le_sq (by linarith [hW.w]) q3.le)
    (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast b3) (by exact_mod_cast b4)
    (le_of_mul_le_mul_left (hW.β_le.trans h1) k0) (hW.r_le.trans h2) (hW.w_le.trans h3)
    (Nat.even_iff.2 hd) (fun ω hω => (hc.τ ω hω).trans h4) ⟨h5, h6⟩ K h xs hh).trans ?_
  gcongr
  refine (shortTail_le n1 n2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp [ENNReal.inv_pow]

end Sylvanite.Privacy
