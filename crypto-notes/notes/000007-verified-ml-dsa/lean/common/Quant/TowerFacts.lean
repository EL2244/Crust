import Quant.Tower
/-! The levels of the tower are fields, and num is a numbering. -/
namespace MlDsa.Quant
open Lean.Grind FinSum

def IsField (K : Type) [CommRing K] : Prop := (0 : K) ≠ 1 ∧ ∀ a : K, a ≠ 0 → ∃ b, a * b = 1
variable {K : Type} [CommRing K]
theorem missed_spec [FinT K] (h : IsField K) (x : K) : x * x - x ≠ missed K := by
  have e : ∃ κ : K, ∀ x, x * x - x ≠ κ := Classical.byContradiction fun n => by
    have s : ∀ κ : K, ∃ x, x * x - x = κ := fun κ => Classical.byContradiction fun c => n ⟨κ, fun x e => c ⟨x, e⟩⟩
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice s
    have on := surj_of_injective g (fun a b e => by rw [← hg a, ← hg b, e]) (Nat.le_refl _)
    obtain ⟨a, ha⟩ := on 0
    obtain ⟨b, hb⟩ := on 1
    have x := hg a
    have y := hg b
    rw [ha] at x; rw [hb] at y
    have : a = b := by grind
    exact h.1 (by rw [← ha, ← hb, this])
  unfold missed; rw [dif_pos e]; exact Classical.choose_spec e x
theorem IsField.ext (h : IsField K) {κ : K} (hκ : ∀ x, x * x - x ≠ κ) : IsField (Ext κ) := by
  refine ⟨fun e => h.1 (congrArg Prod.fst e), fun a ha => ?_⟩
  have n : a.1 * a.1 + a.1 * a.2 - κ * (a.2 * a.2) ≠ 0 := fun n => by
    by_cases b : a.2 = 0
    · by_cases c : a.1 = 0
      · exact ha (Prod.ext c b)
      · obtain ⟨i, hi⟩ := h.2 _ c
        exact h.1 (by rw [b] at n; grind)
    · obtain ⟨i, hi⟩ := h.2 _ b
      exact hκ (-(a.1 * i)) (by grind)
  obtain ⟨i, hi⟩ := h.2 _ n
  refine ⟨(((a.1 + a.2) * i, -a.2 * i) : K × K), ?_⟩
  show Ext.mul a _ = ((1, 0) : K × K)
  refine Prod.ext ?_ ?_ <;> (dsimp only [Ext.mul]; grind)
theorem IsField.mul_ne (h : IsField K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun e => by
  obtain ⟨i, hi⟩ := h.2 _ ha
  exact hb (by grind)
theorem tower_field : ∀ n, IsField (tower n).T
  | 0 => by show (0 : Fin 2) ≠ 1 ∧ ∀ a : Fin 2, a ≠ 0 → ∃ b, a * b = 1; decide
  | n + 1 => (tower_field n).ext (missed_spec (tower_field n))
theorem two_sq (n : Nat) : 2 ^ 2 ^ (n + 1) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
theorem tower_card : ∀ n, card (tower n).T = 2 ^ 2 ^ n
  | 0 => card_fin 2
  | n + 1 => (card_prod (tower n).T (tower n).T).trans (by rw [tower_card n, two_sq])
theorem num_lt : ∀ n a, num n a < 2 ^ 2 ^ n
  | 0, a => Fin.isLt a
  | n + 1, a => by
    have x := num_lt n (Prod.fst a)
    have y := Nat.mul_le_mul_left (2 ^ 2 ^ n) (Nat.succ_le_of_lt (num_lt n (Prod.snd a)))
    rw [two_sq, num]
    rw [Nat.mul_succ] at y
    omega
theorem num_inj : ∀ n a b, num n a = num n b → a = b
  | 0, _, _, e => Fin.ext e
  | n + 1, a, b, e => by
    have x := congrArg (· % 2 ^ 2 ^ n) e
    simp only [num, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (num_lt ..)] at x
    rw [num, num, x] at e
    exact Prod.ext (num_inj n _ _ x) (num_inj n _ _ (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel e)))
theorem num_ofNum : ∀ n m, num n (ofNum n m) = m % 2 ^ 2 ^ n
  | 0, _ => rfl
  | n + 1, m => by
    show num n (ofNum n m) + 2 ^ 2 ^ n * num n (ofNum n (m / 2 ^ 2 ^ n)) = _
    rw [num_ofNum, num_ofNum, two_sq, Nat.mod_mul]
end MlDsa.Quant
