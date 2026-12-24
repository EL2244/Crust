import LowerBounds.Votes.Proof.Cert.PerOutcome
/-! Soundness makes the greedy process read many states. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] [DecidableEq X] [DecidableEq O] {m : ℕ}
variable {W : World Ω Party S X Pub m} {s QV QE : ℕ}

theorem hopA [Nonempty Y] (Sc : Scheme W O Y s QV QE) (lam g : ℕ) (hS : Sound Sc lam g) (hm : 1 ≤ m)
    (hlam : 10 ≤ lam) (hQE : QE * 2 ^ 10 ≤ 2 ^ lam) (hY : 2 ^ lam ≤ Fintype.card Y) :
    HopA (W := W) (8 * m / 2 ^ lam) g := by
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := W.w_sum; simp at this
  obtain ⟨k, rfl⟩ : ∃ k, lam = k + 10 := ⟨lam - 10, by omega⟩
  set θ : ℝ := 8 * m / 2 ^ (k + 10) with hθ
  set capT : ℕ := 3 * 2 ^ (k + 7) with hcapT
  have e3 : k + 10 - 3 = k + 7 := by omega
  have e1 : k + 10 - 1 = k + 9 := by omega
  have hQEk : QE ≤ 2 ^ k := by
    have : QE * 2 ^ 10 ≤ 2 ^ k * 2 ^ 10 := by rw [← pow_add]; exact hQE
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have hQb : capT + QE ≤ 2 ^ (k + 10 - 1) := by
    rw [e1, hcapT, show 2 ^ (k + 7) = 2 ^ k * 2 ^ 7 from pow_add 2 k 7,
      show 2 ^ (k + 9) = 2 ^ k * 2 ^ 9 from pow_add 2 k 9]
    norm_num
    nlinarith [hQEk]
  have hbnd : ∀ i, ((greedyAdv Sc θ capT g ω₀) i).Bnd (capT + QE) g := by
    intro i
    have := advT_bnd Sc (θ := θ) (capT := capT) (g := g) (ω₀ := ω₀) (d := i.1) (π := i.2) _
      (univ.filter fun u => W.pub u = i.1) rfl 0 0 (Nat.zero_le _) (Nat.zero_le _)
    simpa [greedyAdv] using this
  have hup := hS (capT + QE) hQb _ hbnd
  set P : ℝ := (2:ℝ) ^ (k + 10) with hP
  have hPpos : 0 < P := by positivity
  have hcapR : (capT : ℝ) = 3 * P / 8 := by
    rw [hcapT, hP]; push_cast; ring
  have hQER : (QE : ℝ) * 1024 ≤ P := by
    rw [hP]; exact_mod_cast (show QE * 1024 ≤ 2 ^ (k + 10) by simpa using hQE)
  have hP1024 : (1024 : ℝ) ≤ P := by rw [hP, pow_add]; norm_num; exact one_le_pow₀ (by norm_num)
  have hYR : P ≤ Fintype.card Y := by rw [hP]; exact_mod_cast hY
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hθpos : 0 < θ := by rw [hθ]; positivity
  set T : Ω → ℝ := fun ω => ((W.greedy θ (W.cell ω) ω).1 : ℝ)
  have hcount : θ * ∑ ω, W.w ω * T ω ≤ m := W.count hθpos.le
  have hET : ∑ ω, W.w ω * T ω ≤ P / 8 := by
    have : θ * (P / 8) = m := by rw [hθ, hP]; field_simp
    nlinarith
  have hlow : W.delta θ g - (1 / (capT : ℝ) + 1 / Fintype.card Y) * ∑ ω, W.w ω * T ω ≤
      prAdv Sc (greedyAdv Sc θ capT g ω₀) := by
    unfold World.delta prAdv
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum; intro ω _
    have hpo := per_omega Sc θ capT g ω₀ ω
    have hw := W.w_nonneg ω
    have hcapP : (0:ℝ) < capT := by rw [hcapR]; positivity
    have hind : (if (W.greedy θ (W.cell ω) ω).2 ≤ g then (1:ℝ) else 0) - T ω / capT ≤
        (if (W.greedy θ (W.cell ω) ω).1 ≤ capT ∧ (W.greedy θ (W.cell ω) ω).2 ≤ g then (1:ℝ) else 0) := by
      have hT0 : 0 ≤ T ω / capT := by positivity
      split_ifs with h1 h2 h2
      · linarith
      · have hgt : capT < (W.greedy θ (W.cell ω) ω).1 := by
          by_contra hle; exact h2 ⟨not_lt.1 hle, h1⟩
        have : (1:ℝ) < T ω / capT := by
          rw [lt_div_iff₀ hcapP, one_mul]; simp only [T]; exact_mod_cast hgt
        linarith
      · exact absurd h2.2 h1
      · linarith
    have : W.w ω * ((if (W.greedy θ (W.cell ω) ω).2 ≤ g then (1:ℝ) else 0) - T ω / capT - T ω / Fintype.card Y) ≤
        W.w ω * ((univ.filter fun G : Pt m X O → Y =>
          (Sc.V (W.pub ω) (pinsOf W G ω) (((greedyAdv Sc θ capT g ω₀) (W.pub ω, pinsOf W G ω)).run
            (fun i => W.st i ω) G)).run G = true).card / (Fintype.card (Pt m X O → Y) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hw
    calc W.w ω * (if (W.greedy θ (W.cell ω) ω).2 ≤ g then 1 else 0) -
          (1 / (capT : ℝ) + 1 / Fintype.card Y) * (W.w ω * T ω)
        = W.w ω * ((if (W.greedy θ (W.cell ω) ω).2 ≤ g then (1:ℝ) else 0) - T ω / capT - T ω / Fintype.card Y) := by
          ring
      _ ≤ _ := this
  have hcoef : (1 / (capT : ℝ) + 1 / Fintype.card Y) * ∑ ω, W.w ω * T ω ≤ 1 / 3 + 1 / 8 := by
    have hY0 : 0 < (Fintype.card Y : ℝ) := lt_of_lt_of_le hPpos hYR
    have hE0 : 0 ≤ ∑ ω, W.w ω * T ω := sum_nonneg fun ω _ => mul_nonneg (W.w_nonneg ω) (by positivity)
    have a1 : 1 / (capT : ℝ) * ∑ ω, W.w ω * T ω ≤ 1 / 3 := by
      rw [hcapR, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith [hET]
    have a2 : 1 / (Fintype.card Y : ℝ) * ∑ ω, W.w ω * T ω ≤ 1 / 8 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hY0]; linarith [hET, hYR]
    nlinarith
  unfold HopA
  have hup' : prAdv Sc (greedyAdv Sc θ capT g ω₀) ≤ (1 + (capT : ℝ) + QE) / P := by
    have := hup; push_cast at this; rw [← add_assoc] at this; exact this
  have hfin : (1 + (capT : ℝ) + QE) / P ≤ 3 / 8 + 1 / 2 ^ 9 := by
    rw [div_le_iff₀ hPpos, hcapR]; nlinarith
  linarith

end
end LowerBounds.Votes.Cert
