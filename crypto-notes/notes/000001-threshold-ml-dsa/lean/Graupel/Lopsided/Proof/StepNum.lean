import Graupel.Proof.GLawGLS2NumInst
import Graupel.Proof.GLawGLS2NumMono
import Graupel.Proof.GLawGLStepNumInst

open Finset

namespace Graupel.Lopsided.Step
open Mldsa.LawG
open Mldsa.LawG.Lb Mldsa.LawG.Lb.LStepP Mldsa.LawG.Lb.LNumP
open Mldsa.LawG.Lb.LNum2P (RM1c RM2c RM1c_cast RM2c_cast RM1v_le RM2v_le)

def R1q (gb cb zs ρ0 η r1 zh ε t1 bbm : ℚ) (Kx : ℕ) : ℚ :=
  RM1c gb cb zs ρ0 η (r1 : ℚ) zh 256 ε Kx (120 / 121)
    (bbm ^ 2 * (121 / 120)) (fun n => expUB (n * (n - 1) * bbm ^ 2 / 2)) (expUB t1) (expUB (-(Kx * t1)))
    (expUB (Kx * (Kx - 1) * bbm ^ 2 / 2)) (expUB (-(23 / 5 * (183 / 20)) + ((23 / 5) ^ 2 + 23 / 5 * bbm) / 2))
    (expUB (-(23 / 5 * (183 / 20)) + (23 / 5) ^ 2 / 2)) 71

def R2q (gb cb zs ρ0 η r1 zh ε t1 bbm : ℚ) (Kx : ℕ) : ℚ :=
  RM2c gb cb zs ρ0 η (r1 : ℚ) zh 256 ε
    (fun n => expUB (n * (n - 1) * bbm ^ 2 / 2 + n ^ 2 * (bbm ^ 2 * (121 / 120)) / 2))
    (fun n => expUB (n * (n - 1) * bbm ^ 2 / 2) *
      P2b 16 (expUB (a1q n 16 (bbm ^ 2 * (121 / 120)))) (expUB (a2q n 16 (120 / 121) (bbm ^ 2 * (121 / 120)))))
    (expUB t1) (expUB (-(Kx * t1)))
    (expUB (Kx * (Kx - 1) * bbm ^ 2 / 2 + Kx ^ 2 * (bbm ^ 2 * (121 / 120)) / 2))
    (P2b 16 (expUB (a1q 0 16 (bbm ^ 2 * (121 / 120)))) (expUB (a2q 0 16 (120 / 121) (bbm ^ 2 * (121 / 120)))))
    (expUB (Kx * (Kx - 1) * bbm ^ 2 / 2) *
      P2b 16 (expUB (a1q Kx 16 (bbm ^ 2 * (121 / 120)))) (expUB (a2q Kx 16 (120 / 121) (bbm ^ 2 * (121 / 120)))))
    (expUB (-(23 / 5 * (183 / 20)) + ((23 / 5) ^ 2 + 23 / 5 * bbm) / 2 +
      (23 / 5 + bbm) ^ 2 * (bbm ^ 2 * (121 / 120)) / (2 * bbm ^ 2)))
    (expUB (-(23 / 5 * (183 / 20)) + (23 / 5) ^ 2 / 2 + (23 / 5) ^ 2 * (bbm ^ 2 * (121 / 120)) / (2 * bbm ^ 2))) 71

def rangesOK (gb cb zs ε t1 bbm : ℚ) (Kx : ℕ) : Prop :=
  (∀ n ∈ range 72, |(n : ℚ) * (n - 1) * bbm ^ 2 / 2| ≤ 128 ∧
      |(n : ℚ) * (n - 1) * bbm ^ 2 / 2 + n ^ 2 * (bbm ^ 2 * (121 / 120)) / 2| ≤ 128 ∧
      |a1q n 16 (bbm ^ 2 * (121 / 120))| ≤ 128 ∧ |a2q n 16 (120 / 121) (bbm ^ 2 * (121 / 120))| ≤ 128) ∧
  |t1| ≤ 128 ∧ |-((Kx : ℚ) * t1)| ≤ 128 ∧ |(Kx : ℚ) * (Kx - 1) * bbm ^ 2 / 2| ≤ 128 ∧
  |(Kx : ℚ) * (Kx - 1) * bbm ^ 2 / 2 + Kx ^ 2 * (bbm ^ 2 * (121 / 120)) / 2| ≤ 128 ∧
  |a1q Kx 16 (bbm ^ 2 * (121 / 120))| ≤ 128 ∧ |a2q Kx 16 (120 / 121) (bbm ^ 2 * (121 / 120))| ≤ 128 ∧
  |-(23 / 5 * (183 / 20) : ℚ) + ((23 / 5) ^ 2 + 23 / 5 * bbm) / 2| ≤ 128 ∧
  |-(23 / 5 * (183 / 20) : ℚ) + (23 / 5) ^ 2 / 2| ≤ 128 ∧
  |-(23 / 5 * (183 / 20) : ℚ) + ((23 / 5) ^ 2 + 23 / 5 * bbm) / 2 +
      (23 / 5 + bbm) ^ 2 * (bbm ^ 2 * (121 / 120)) / (2 * bbm ^ 2)| ≤ 128 ∧
  |-(23 / 5 * (183 / 20) : ℚ) + (23 / 5) ^ 2 / 2 + (23 / 5) ^ 2 * (bbm ^ 2 * (121 / 120)) / (2 * bbm ^ 2)| ≤ 128 ∧
  gb * expUB t1 < 1 ∧ 0 ≤ gb ∧ 0 < ε ∧ 0 ≤ (1 + 1 / 256) / (1 - zs / (1 - cb)) ∧
  0 ≤ (1 + 1 / 256) * (cb ^ 2 / (1 - cb - zs)) ∧ 0 ≤ cb ^ 2 / (1 - cb)

instance (gb cb zs ε t1 bbm : ℚ) (Kx : ℕ) : Decidable (rangesOK gb cb zs ε t1 bbm Kx) := by unfold rangesOK; infer_instance

set_option maxHeartbeats 1600000 in
theorem rm1_of (gb cb zs ρ0 η r1 zh ε t1 bbm : ℚ) (Kx : ℕ) (B : ℚ)
    (hr : rangesOK gb cb zs ε t1 bbm Kx) (h : R1q gb cb zs ρ0 η r1 zh ε t1 bbm Kx ≤ B) :
    RM1v (gb : ℝ) cb zs ρ0 η r1 zh 256 ε (t1 : ℝ)
      (Kx : ℝ) (23 / 5) (183 / 20) (bbm : ℝ) (120 / 121) ((bbm : ℝ) ^ 2) ((bbm : ℝ) ^ 2 * (121 / 120)) 71 ≤
      (B : ℝ) := by
  obtain ⟨hn, ht1, hK1, hK2, -, -, -, h3, h4, -, -, hg, q1, q2, q3, q4, q5⟩ := hr
  refine (RM1v_le (C := fun n => ((expUB ((n : ℚ) * (n - 1) * bbm ^ 2 / 2) : ℚ) : ℝ))
    (e1 := (expUB t1 : ℝ)) (eK := (expUB (-((Kx : ℚ) * t1)) : ℝ))
    (cK := (expUB ((Kx : ℚ) * (Kx - 1) * bbm ^ 2 / 2) : ℝ))
    (e3 := (expUB (-(23 / 5 * (183 / 20)) + ((23 / 5) ^ 2 + 23 / 5 * bbm) / 2) : ℝ))
    (e4 := (expUB (-(23 / 5 * (183 / 20)) + (23 / 5) ^ 2 / 2) : ℝ))
    (by exact_mod_cast q1) (by norm_num) (by exact_mod_cast q2)
    (by have := (Rat.cast_le (K := ℝ)).2 q3; push_cast at this; exact this)
    (by have := (Rat.cast_le (K := ℝ)).2 q4; push_cast at this; exact this)
    (by have := (Rat.cast_le (K := ℝ)).2 q5; push_cast at this; exact this) (by positivity)
    (by have := (Rat.cast_lt (K := ℝ)).2 hg; push_cast at this; exact this) (fun n hn' => ?_) (exp_le' _ rfl ht1) (exp_le' _ (by push_cast; ring) hK1)
    (exp_le' _ (by push_cast; ring) hK2) (exp_le' _ (by push_cast; ring) h3)
    (exp_le' _ (by push_cast; ring) h4)).trans ?_
  · have hr' := (hn n (mem_range.2 (by have := (mem_Icc.1 hn').2; omega))).1
    exact exp_le' _ (by push_cast; ring) hr'
  · have := (Rat.cast_le (K := ℝ)).2 h
    rw [R1q, RM1c_cast] at this
    convert this using 2 <;> push_cast <;> ring

set_option maxHeartbeats 1600000 in
theorem rm2_of (gb cb zs ρ0 η r1 zh ε t1 bbm : ℚ) (Kx : ℕ) (B : ℚ)
    (hr : rangesOK gb cb zs ε t1 bbm Kx) (h : R2q gb cb zs ρ0 η r1 zh ε t1 bbm Kx ≤ B) :
    RM2v (gb : ℝ) cb zs ρ0 η r1 zh 256 ε (t1 : ℝ)
      (Kx : ℝ) 16 (23 / 5) (183 / 20) (bbm : ℝ) (120 / 121) ((bbm : ℝ) ^ 2) ((bbm : ℝ) ^ 2 * (121 / 120)) 71 ≤
      (B : ℝ) := by
  obtain ⟨hn, ht1, hK1, hKc, hK3, hK4, hK5, -, -, h3, h4, hg, q1, q2, q3, q4, q5⟩ := hr
  have hq : ∀ θ : ℚ, P2u (θ : ℝ) 16 (120 / 121) ((bbm : ℝ) ^ 2 * (121 / 120)) =
      P2u ((θ : ℚ) : ℝ) ((16 : ℚ) : ℝ) ((120 / 121 : ℚ) : ℝ) (((bbm ^ 2 * (121 / 120) : ℚ)) : ℝ) := by
    intro θ; push_cast; rfl
  have hP2 : ∀ θ : ℚ, |a1q θ 16 (bbm ^ 2 * (121 / 120))| ≤ 128 → |a2q θ 16 (120 / 121) (bbm ^ 2 * (121 / 120))| ≤ 128 →
      P2u (θ : ℝ) 16 (120 / 121) ((bbm : ℝ) ^ 2 * (121 / 120)) ≤
        ((P2b 16 (expUB (a1q θ 16 (bbm ^ 2 * (121 / 120)))) (expUB (a2q θ 16 (120 / 121) (bbm ^ 2 * (121 / 120)))) : ℚ) : ℝ) := by
    intro θ h1 h2
    rw [hq, P2b_cast]
    exact P2u_le_q θ 16 (120 / 121) _ h1 h2
  have hP2n : ∀ θ : ℝ, 0 ≤ P2u θ 16 (120 / 121) ((bbm : ℝ) ^ 2 * (121 / 120)) := fun θ => by
    unfold P2u; positivity
  refine (RM2v_le (D := fun n => ((expUB ((n : ℚ) * (n - 1) * bbm ^ 2 / 2 + n ^ 2 * (bbm ^ 2 * (121 / 120)) / 2) : ℚ) : ℝ))
    (P := fun n => (((expUB ((n : ℚ) * (n - 1) * bbm ^ 2 / 2) *
      P2b 16 (expUB (a1q n 16 (bbm ^ 2 * (121 / 120)))) (expUB (a2q n 16 (120 / 121) (bbm ^ 2 * (121 / 120))))) : ℚ) : ℝ))
    (e1 := (expUB t1 : ℝ)) (eK := (expUB (-((Kx : ℚ) * t1)) : ℝ))
    (DK := (expUB ((Kx : ℚ) * (Kx - 1) * bbm ^ 2 / 2 + Kx ^ 2 * (bbm ^ 2 * (121 / 120)) / 2) : ℝ))
    (P0 := ((P2b 16 (expUB (a1q 0 16 (bbm ^ 2 * (121 / 120)))) (expUB (a2q 0 16 (120 / 121) (bbm ^ 2 * (121 / 120)))) : ℚ) : ℝ))
    (PK := (((expUB ((Kx : ℚ) * (Kx - 1) * bbm ^ 2 / 2) *
      P2b 16 (expUB (a1q Kx 16 (bbm ^ 2 * (121 / 120)))) (expUB (a2q Kx 16 (120 / 121) (bbm ^ 2 * (121 / 120))))) : ℚ) : ℝ))
    (e3 := (expUB (-(23 / 5 * (183 / 20)) + ((23 / 5) ^ 2 + 23 / 5 * bbm) / 2 +
      (23 / 5 + bbm) ^ 2 * (bbm ^ 2 * (121 / 120)) / (2 * bbm ^ 2)) : ℝ))
    (e4 := (expUB (-(23 / 5 * (183 / 20)) + (23 / 5) ^ 2 / 2 + (23 / 5) ^ 2 * (bbm ^ 2 * (121 / 120)) / (2 * bbm ^ 2)) : ℝ))
    (by exact_mod_cast q1) (by norm_num) (by exact_mod_cast q2)
    (by have := (Rat.cast_le (K := ℝ)).2 q3; push_cast at this; exact this)
    (by have := (Rat.cast_le (K := ℝ)).2 q4; push_cast at this; exact this)
    (by have := (Rat.cast_le (K := ℝ)).2 q5; push_cast at this; exact this)
    (by have := (Rat.cast_lt (K := ℝ)).2 hg; push_cast at this; exact this)
    (fun n hn' => ?_) (fun n hn' => ?_) (exp_le' _ rfl ht1) (exp_le' _ (by push_cast; ring) hK1)
    (ct_exp_le _ (by push_cast; ring) hK3) ?_ ?_ (hP2n 0) ?_ ?_).trans ?_
  · have hr' := (hn n (mem_range.2 (by have := (mem_Icc.1 hn').2; omega))).2.1
    exact ct_exp_le _ (by push_cast; ring) hr'
  · obtain ⟨r1, -, r3, r4⟩ := hn n (mem_range.2 (by have := (mem_Icc.1 hn').2; omega))
    have c1 : Ct (n : ℝ) ((bbm : ℝ) ^ 2) ≤ ((expUB ((n : ℚ) * (n - 1) * bbm ^ 2 / 2) : ℚ) : ℝ) :=
      exp_le' _ (by push_cast; ring) r1
    have c2 := hP2 n r3 r4
    push_cast at c2 ⊢
    exact mul_le_mul c1 c2 (hP2n _) ((Real.exp_pos _).le.trans c1)
  · have c2 := hP2 0 (hn 0 (by simp)).2.2.1 (hn 0 (by simp)).2.2.2
    push_cast at c2 ⊢
    exact c2
  · have c1 : Ct (Kx : ℝ) ((bbm : ℝ) ^ 2) ≤ ((expUB ((Kx : ℚ) * (Kx - 1) * bbm ^ 2 / 2) : ℚ) : ℝ) :=
      exp_le' _ (by push_cast; ring) hKc
    have c2 := hP2 Kx hK4 hK5
    push_cast at c2 ⊢
    exact mul_le_mul c1 c2 (hP2n _) ((Real.exp_pos _).le.trans c1)
  · exact exp_le' _ (by push_cast; ring) h3
  · exact exp_le' _ (by push_cast; ring) h4
  · have := (Rat.cast_le (K := ℝ)).2 h
    rw [R2q, RM2c_cast] at this
    convert this using 2 <;> push_cast <;> ring

end Graupel.Lopsided.Step
