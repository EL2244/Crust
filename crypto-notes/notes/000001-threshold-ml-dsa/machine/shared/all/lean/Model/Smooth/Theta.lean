import Model.Smooth.Theta3
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp tsum rho th G

variable {s t t' : ℝ}

theorem widen_add {α : Type} {S : α → Prop} {a p : α → ℝ} {lo hi : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : ∀ y, S y → 0 ≤ a y)
    (h : ∀ c, ∃ v, HasSum S (fun y => a y * rho t (p y - c)) v ∧ lo * G t ≤ v ∧ v ≤ hi * G t) (c : ℝ) :
    ∃ v, HasSum S (fun y => a y * rho (s + t) (p y - c)) v ∧ lo * G (s + t) ≤ v ∧ v ≤ hi * G (s + t) := by
  obtain ⟨V, hV⟩ := Classical.axiomOfChoice h
  have τ0 := tau_pos hs ht
  have gτ := G_pos τ0
  have gt := G_tau hs ht
  have hi0 : 0 ≤ hi * G t := Std.le_trans (hV 0).1.nonneg (hV 0).2.2
  have f0 : ∀ y, S y → 0 ≤ a y * rho (s + t) (p y - c) := fun y hy => Noise.mul_nonneg' (ha y hy) (rho_nonneg _ _)
  have key : ∀ N : Nat, 0 < N → ∃ (W : α → ℝ) (Z : ℝ),
      HasSum S (fun y => a y * rho (s + t) (p y - c) * W y) Z ∧
      (∀ y, W y ≤ (N : ℝ) * G (s * t / (s + t)) + 4 ∧ (N : ℝ) * G (s * t / (s + t)) ≤ W y + 4) ∧
      Z ≤ ((N : ℝ) * G s + 4) * (hi * G t) ∧ (0 ≤ lo * G t → (N : ℝ) * G s * (lo * G t) ≤ Z + 4 * (lo * G t)) := by
    intro N hN
    obtain ⟨U, hU, u1, u2⟩ := grid_near hs hN 0
    have hW : ∀ y : α, ∃ W, HasSum All (fun m : Int =>
        rho (s * t / (s + t)) ((N : ℝ)⁻¹ * (m : ℝ) - (0 + (p y - c - 0) * s / (s + t)))) W ∧
        W ≤ (N : ℝ) * G (s * t / (s + t)) + 4 ∧ (N : ℝ) * G (s * t / (s + t)) ≤ W + 4 := fun y => grid_near τ0 hN _
    obtain ⟨W, hW⟩ := Classical.axiomOfChoice hW
    have g0 : HasSum All (fun m : Int => rho s ((N : ℝ)⁻¹ * (m : ℝ) - 0) * V (c + (N : ℝ)⁻¹ * (m : ℝ))) _ :=
      (hU.mul_right hi0).sub (fun _ h => h) (fun m _ => Noise.mul_nonneg' (rho_nonneg _ _) (hV _).1.nonneg)
        (fun m _ => Noise.mul_le_left (rho_nonneg _ _) (hV _).2.2)
    have sw := hasSum_swap (S := All) (T := S)
      (F := fun (m : Int) (y : α) => rho s ((N : ℝ)⁻¹ * (m : ℝ) - 0) * (a y * rho t (p y - (c + (N : ℝ)⁻¹ * (m : ℝ)))))
      (g' := fun y => a y * rho (s + t) (p y - c) * W y)
      (fun m _ => (hV _).1.mul_left (rho_nonneg _ _))
      (fun y hy => ((hW y).1.mul_left (f0 y hy)).congr (fun _ => Iff.rfl) (fun m _ => by
        have r := rho_mul hs ht 0 ((N : ℝ)⁻¹ * (m : ℝ)) (p y - c)
        rw [show p y - (c + (N : ℝ)⁻¹ * (m : ℝ)) = p y - c - (N : ℝ)⁻¹ * (m : ℝ) by grind, Semiring.mul_assoc]
        conv at r => rhs; rw [show rho (s + t) (p y - c - 0) = rho (s + t) (p y - c) by congr 1; grind]
        rw [← r]; grind)) g0
    refine ⟨W, _, sw, fun y => (hW y).2, ?_, fun l0 => ?_⟩
    · exact Std.le_trans (g0.le (hU.mul_right hi0).ub (fun _ h => h)
        (fun m _ => Noise.mul_le_left (rho_nonneg _ _) (hV _).2.2)) (Noise.mul_le_right hi0 u1)
    · have b1 := (hU.mul_right l0).le g0.ub (fun _ h => h) (fun m _ => Noise.mul_le_left (rho_nonneg _ _) (hV _).2.1)
      have b2 := Noise.mul_le_right l0 u2
      rw [Semiring.right_distrib] at b2
      generalize tsum (α := Int) All _ = Z at *
      generalize U * (lo * G t) = X at *
      generalize (N : ℝ) * G s * (lo * G t) = Y at *
      grind
  obtain ⟨N0, n0, hn⟩ := small_div 5 gτ
  obtain ⟨W0, Z0, z0, w0, -⟩ := key N0 n0
  have hv : HasSum S (fun y => a y * rho (s + t) (p y - c)) _ := z0.sub (fun _ h => h) f0 (fun y hy => by
    have w1 : 1 ≤ W0 y := by have := (w0 y).2; have := hn N0 (Nat.le_refl _); grind
    have := Noise.mul_le_left (f0 y hy) w1
    rwa [Semiring.mul_one] at this)
  generalize tsum S (fun y => a y * rho (s + t) (p y - c)) = v at hv
  have v0 := hv.nonneg
  refine ⟨v, hv, ?_, ?_⟩
  · by_cases l0 : 0 ≤ lo * G t
    · apply Noise.le_of_mul_le gτ
      rw [show G (s * t / (s + t)) * (lo * G (s + t)) = G s * (lo * G t) by grind]
      apply le_of_forall_nat (C := 4 * v + 4 * (lo * G t))
      intro N hN
      obtain ⟨W, Z, z, w, -, zl⟩ := key N hN
      have n1 := Noise.mul_nonneg' (Noise.cast_nonneg (K := ℝ) N) (Std.le_of_lt gτ)
      have b1 := z.le (hv.mul_right (c := (N : ℝ) * G (s * t / (s + t)) + 4) (by grind)).ub (fun _ h => h)
        (fun y hy => Noise.mul_le_left (f0 y hy) (w y).1)
      have b2 := zl l0
      generalize G (s * t / (s + t)) = g at *
      grind
    · have lo0 : lo ≤ 0 := by
        apply Classical.byContradiction
        intro c0
        exact l0 (Noise.mul_nonneg' (by grind) (Std.le_of_lt (G_pos ht)))
      have := Noise.mul_le_right (Std.le_of_lt (G_pos (t := s + t) (by grind))) lo0
      grind
  · apply Noise.le_of_mul_le gτ
    rw [show G (s * t / (s + t)) * (hi * G (s + t)) = G s * (hi * G t) by grind]
    apply le_of_forall_nat (C := 4 * v + 4 * (hi * G t))
    intro N hN
    obtain ⟨W, Z, z, w, zu, -⟩ := key N hN
    have n1 := Noise.mul_nonneg' (Noise.cast_nonneg (K := ℝ) N) (Std.le_of_lt gτ)
    have b1 := (hv.mul_right n1).le (z.ub.add (hv.mul_right (c := 4) (by grind)).ub) (fun _ h => h) (fun y hy => by
      have := Noise.mul_le_left (f0 y hy) (w y).2
      rwa [Semiring.left_distrib] at this)
    generalize G (s * t / (s + t)) = g at *
    grind

theorem widen {α : Type} {S : α → Prop} {a p : α → ℝ} {lo hi : ℝ} (ht : 0 < t) (htt : t ≤ t')
    (ha : ∀ y, S y → 0 ≤ a y)
    (h : ∀ c, ∃ v, HasSum S (fun y => a y * rho t (p y - c)) v ∧ lo * G t ≤ v ∧ v ≤ hi * G t) (c : ℝ) :
    ∃ v, HasSum S (fun y => a y * rho t' (p y - c)) v ∧ lo * G t' ≤ v ∧ v ≤ hi * G t' := by
  by_cases e : t' = t
  · rw [e]; exact h c
  · have := widen_add (s := t' - t) (by grind) ht ha h c
    rwa [show t' - t + t = t' by grind] at this

end Sm
