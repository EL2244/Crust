import Gyre.Async.Proof.Arith.Wit1
open Common

noncomputable section
namespace Gyre.Async.Arith.Witness
open Classical Finset

variable {h : Bytes → Out} {n : ℕ}

theorem app_zero (A : Mat) : A.app (0 : Vec 5 Fq) = 0 := by funext c; simp [Mat.app, ringMul]
theorem scale_zero (c : Fin 256 → Fq) : scale c (0 : Vec n Fq) = 0 := by funext i; simp [scale, ringMul]

theorem keygen_ok (A : Mat) : Ok h (· = (0, 0)) (keygen (S := Fq) A) 3 := by
  unfold keygen
  refine .fresh (fun _ => 1) fun a ha => .product fun a2 h2 => .multiply fun cube hc => ?_
  have h2' : a2 = a := by funext i; simp [h2, ha]
  have hc' : cube = a := by funext i; simp [hc, h2, ha]
  obtain ⟨place, hp, _⟩ := passing_all (m := 5632) (p := fun i => cube i ≠ 0) (fun i => by simp [hc', ha])
    (by norm_num)
  rw [hp]
  refine .reveal fun t ht => .pure ?_
  have trit : ∀ j, (1898495 : Fq)⁻¹ • ((nth cube j ^ 1862315)⁻¹ • nth a j - (nth cube j ^ 1862315)⁻¹ ^ 2 • nth a2 j)
      = 0 := fun j => by
    rw [hc', h2', ha, nth]
    split_ifs
    · rw [one_pow, inv_one, one_pow, sub_self, smul_zero]
    · rw [smul_zero, smul_zero, sub_self, smul_zero]
  have zero : ∀ n, (fun _ : Fin n => (0 : Fq)) = 0 := fun _ => rfl
  simp only [trit, smul_zero, add_zero, zero, app_zero] at ht ⊢
  rw [ht]

end Gyre.Async.Arith.Witness
