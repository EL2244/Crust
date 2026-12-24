import Moulin.Counted.Lay
import MoulinMajority.Counted.Proof.Forgery.AnsCode
import MoulinMajority.Counted.Proof.Forgery.AnsLazy
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Forgery.Ans
open Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy
variable {L : Lent} {a g : ℕ} {A : Ab'} {c : _root_.Cost.Code} {s w W : ℕ} {f q e : ℕ → ℕ} {t : Shape}

def around : Shape → Ab'
  | .known v => kn v | .table T u => tb T (around u) | .node x y => node (around x) (around y) | .cell w x y => .cell w 0 (around x) (around y)
theorem around_has : ∀ t : Shape, (around t).Has t
  | .known _ => rfl | .table _ u => ⟨u, rfl, around_has u⟩ | .node x y => ⟨trivial, around_has x, around_has y⟩
  | .cell _ x y => ⟨le_rfl, around_has x, around_has y⟩
theorem string_has (u : ℕ) : (Ab'.nat u 0).Has (.cell u (.known (num 0)) (.known (num 0))) := ⟨le_rfl, rfl, rfl⟩
theorem Tot.ends (H : Tot L a g c A w s f q e) (ht : A.Has t) (W : ℕ) : ∃ x ∈ lay L a g c t, ∀ d : Need, ∃ n ≤ w + 1,
    (n ≤ 1088 * ((d.cut (W + 1) + 1086) / 1088) + 1 ∨ W ≤ 1088 * ((d.cut (W + 1) + 1086) / 1088)) ∧
    x.pre + (x.back d).1 ≤ f n + g * q n + e n * a := by
  obtain ⟨F, N, h1, h2⟩ := H
  obtain ⟨x, k1, -, k3⟩ := h1.out t ht
  refine ⟨x, k1, fun d => ⟨lev d w, ?_, ?_, (k3 d d (le_refl' d)).1.trans (h2 d _ le_rfl)⟩⟩
  all_goals cases d <;> simp only [lev, Need.cut] <;> omega
variable {l : ℕ → ℕ} {j s₀ s₁ s₂ u₀ u₁ r₀ r₁ r₂ r₃ c₂ p₀ p₁ p₂ k ℓ : ℕ}
theorem Tot.row (H : Tot L a g c A w s f q e) (ht : A.Has t) (r : Row l j [s₀, s₁, s₂, u₀, u₁, r₀, r₁, r₂, r₃, 1, 1, c₂, p₀, p₁, p₂, k])
    (hj : j ≠ 1) (hW : (answer j).width = W) (h : ∀ n p, n ≤ w + 1 → n ≤ 1088 * p + 1 ∨ W ≤ 1088 * p →
      f n + 60 ≤ u₀ + u₁ * ℓ + p₀ * (p - 1) ∧ q n ≤ (if 2 < j ∧ 9 < p then 2 else 1) * (1 + (ℓ + c₂) / 1088) + p₂ * (p - 1) ∧
      e n ≤ (if ℓ < k then 0 else r₀ + r₁ * min ℓ r₂ + r₃ * a) + p₁ * (p - 1)) :
    ∃ x ∈ lay L a g c t, ∀ d, x.pre + (x.back d).1 + 60 ≤ units l a g j ℓ (perms j d) := by
  obtain ⟨x, k1, k2⟩ := H.ends ht W
  refine ⟨x, k1, fun d => ?_⟩
  obtain ⟨n, n1, n2, n3⟩ := k2 d
  have pe : perms j d = (d.cut (W + 1) + 1086) / 1088 := by rw [perms, if_neg hj, ← hW]; rfl
  rw [pe, r.units]
  generalize (d.cut (W + 1) + 1086) / 1088 = p at *
  obtain ⟨b1, b2, b3⟩ := h n p n1 n2
  replace b2 := Nat.mul_le_mul_left g b2; replace b3 := Nat.mul_le_mul_right a b3
  generalize (if 2 < j ∧ 9 < p then 2 else 1) = i at *; generalize (ℓ + c₂) / 1088 = K at *; generalize p - 1 = m at *
  have e1 : g * (i * (1 + K) + p₂ * m) = i * (1 * g + 1 * g * K) + p₂ * g * m := by ring
  have e2 : ((if ℓ < k then 0 else r₀ + r₁ * min ℓ r₂ + r₃ * a) + p₁ * m) * a =
      (if ℓ < k then 0 else (r₀ + r₁ * min ℓ r₂ + r₃ * a) * a) + p₁ * a * m := by split_ifs <;> ring
  rw [e1] at b2; rw [e2] at b3; rw [Nat.add_mul (p₀ + p₁ * a), Nat.add_mul p₀]
  omega
theorem width_stream (h : 2 < j) : (answer j).width = 2 ^ 28 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
  rw [show answer (i + 3) = .bits (2 ^ 28) by rw [answer] <;> omega, width_word]
end MoulinMajority.Counted.Forgery.Ans
