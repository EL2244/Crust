import Rime.Counted.Claim
import Rime.Counted.Covered
/-! # Rime with counted reductions: the quantum row

A program that meets Fast at the shadow of a quantum adversary is covered by the quantum row of Cost.Statement. Each
slot of the adversary becomes a routine of up to t + 1 calls, so the usual model counts up to 12 calls and 12 layers
for each at 5 of 5. In Printed no query is marked, so the row says nothing there on queries in superposition. -/
open Cost.Circuit Rime.Counted
noncomputable section
namespace Cost.Superposed
open Classical Shared.Games Shared.GamesRime Common Quantum Cost.Val
open Cost.Data (code)
open Rime.Shake (Hash Signs)
variable {I' Q' α' : Type} {R' : Q' → Type} [Data I'] [Data Q'] [∀ z, Data (R' z)] [Data α'] [Nonempty α'] {M : Reduction} {c : ℕ → ℕ}
  {D : Val → PMF ℤ} {x : Caps} {y : Prices} {i T : ℕ} {o : Call x → Bool} {below : Q' → Bool}
/-- The programs run around a quantum adversary with the same slots, each a routine of the stated number of calls, and
their bounds hold in each state that can occur. -/
theorem _root_.Rime.Counted.quantum {A : Attacker _ (Call x) _ _} (h : Fast x D y i c o T A.shadow M I' R' α' below) :
    ∃ (φ : Shape) (Φ : Val → ℕ), M.size + 16 * φ.text ≤ c 0 ∧ Covered I' α' R' (library x D y i) M o A below (c 3) (2 ^ 23) (2 ^ 18) T fun s =>
      M.Quick (Rime.Shake.Replies x.ρ x.W Bytes x.L) R' (library x D y i) o (2 ^ 23) (c 1)
        (fun z => steps y c (kind x z) (code z).size) s ∧ Copies x D y i c o M R' φ Φ s ∧
      ∀ z, o z → ∀ a ≥ (room x c).size, ∀ g w, Wired (lends x i) a g M φ (site (kind x z) w)
        (fun d => units c a g (kind x z) w (perms x (kind x z) d)) s := let ⟨φ, Φ, h0, hT, hk⟩ := h; ⟨φ, Φ, h0, covered_of_costs hk hT⟩
theorem _root_.Rime.Counted.perms_pos (x : Caps) (h : 0 < x.L) (j : ℕ) : 0 < perms x j .all := by
  refine Nat.div_pos ?_ (by split <;> norm_num)
  rcases j with _ | _ | j <;> simp [answer, Need.cut, Shape.width, Shape.bits]
  omega
theorem _root_.Rime.Counted.long_pos (x : Caps) : 0 < x.L := by unfold Caps.L Rime.Encoding.reach; omega
theorem _root_.Rime.Counted.toll_own (z : ℕ × Val) : y.g ≤ (library x D y i).toll (.inr z) := by
  have := perms_pos x (long_pos x) 0; have := perms_pos x (long_pos x) 1
  refine Nat.le_mul_of_pos_right _ ?_
  split <;> omega
/-- Each call of an oracle pays g or more in each of the five libraries. -/
theorem _root_.Rime.Counted.floors : let signs : Hash ⊕ Rime.Signed × Rime.Key → Bool := Sum.isLeft
    Floor (library x D y 0) signs y.g ∧ (∀ i, Floor (library x D y i) (fun _ : Q' => false) y.g) ∧
    Floor (library x D y 4) (fun _ : Bytes => true) y.g :=
  have f (n j) : y.g ≤ y.g * (n + perms x j .all) := Nat.le_mul_of_pos_right _ (Nat.add_pos_right _ (perms_pos x (long_pos x) j))
  ⟨fun | .inl (.inl _), _ => (f ..).trans_eq (if_pos (Or.inr ⟨rfl, rfl⟩)).symm | .inr z, _ => toll_own z,
    fun _ => fun | .inr z, _ => toll_own z, fun | .inl _, _ => (f _ 2).trans_eq (by simp only [library, Sum.map_inl, true_or, if_true]; rfl) | .inr z, _ => toll_own z⟩
end Cost.Superposed
