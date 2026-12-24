import Ogive.Proof.Attempt.Shapes
import Common.Tools.GaussVec
import Common.Tools.Ratio
/-! # On uniform values the sum that opens is nearly uniform -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
set_option maxRecDepth 4000
namespace Row
variable (ρ : Row)
/-- The bracket at one place, and the most values that it sends to one point. -/
def cell (x : ZMod ρ.span) : ZMod ρ.m := ((if ρ.L = 0 then (x.val + x.val / 2 ^ 10) / 2 ^ 13 else x.val : ℕ) : ZMod _)
def most : ℕ := if ρ.L = 0 then 8185 else 1
theorem cell_le (b : ZMod ρ.span) (t : ZMod ρ.m) : mean (unif (ZMod ρ.span)) (fun a => ind (ρ.cell (a + b) = t)) ≤ ρ.most / ρ.span := by
  refine (mean_unif_equiv (Equiv.addRight b) fun a => ind (ρ.cell a = t)).trans_le ?_
  have := mean_unif_set {a | ρ.cell a = t} ρ.most (by
    rw [← card_range ρ.most, ← Set.encard_coe_eq_coe_finsetCard]
    refine Set.encard_le_encard_of_injOn (f := fun a => a.val % ρ.most) (fun a _ => ?_) fun a ha a' ha' e => ?_
    · exact mem_coe.2 (mem_range.2 (Nat.mod_lt _ (by unfold most; split <;> omega)))
    · have h := (ZMod.natCast_eq_natCast_iff' ..).1 (ha.trans ha'.symm)
      have h1 := a.val_lt; have h2 := a'.val_lt
      refine ZMod.val_injective _ ?_
      dsimp only at e
      generalize a.val = n at *; generalize a'.val = n' at *
      by_cases c : ρ.L = 0 <;> simp only [span, m, most, c, if_true, if_false, q] at h h1 h2 e
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
        have : n < n' + 8185 ∧ n' < n + 8185 := by clear e; constructor <;> omega
        clear h; omega
      · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h)
  rwa [ZMod.card] at this
theorem most_pow : ((ρ.most : ℝ≥0∞) / ρ.span) ^ 1536 ≤ .ofReal 1.207 * (Fintype.card ρ.Wrap : ℝ≥0∞)⁻¹ := by
  have c : Fintype.card ρ.Wrap = ρ.m ^ 1536 := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
  have n : 1000 * (ρ.most ^ 1536 * ρ.m ^ 1536) ≤ 1207 * ρ.span ^ 1536 := by
    by_cases c : ρ.L = 0 <;> simp only [span, m, most, c, if_true, if_false]
    · decide +kernel
    · rw [one_pow, one_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have s0 : (0 : ℝ) < ρ.span := Nat.cast_pos.2 (NeZero.pos _)
  have m0 : (0 : ℝ) < ρ.m := Nat.cast_pos.2 (NeZero.pos _)
  rw [c]
  generalize 1536 = N at n
  have n' : (1000 : ℝ) * (ρ.most ^ N * ρ.m ^ N) ≤ 1207 * ρ.span ^ N := by exact_mod_cast n
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast ρ.span, ← ENNReal.ofReal_natCast (_ ^ _), ← ENNReal.ofReal_div_of_pos s0,
    ← ENNReal.ofReal_pow (by positivity), Nat.cast_pow, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
/-- Both halves of a uniform value, each shifted before and after its bracket. -/
theorem halves_le (off : ρ.Wrap) (b b' : Fin 768 → ZMod ρ.span) (W : ρ.Wrap) : mean (unif ρ.Value) (fun a =>
    ind (off + (ρ.bracket (half 768 false a + b), ρ.bracket (half 768 true a + b')) = W)) ≤ .ofReal 1.207 * unif ρ.Wrap W := by
  let B : ρ.Value := join (b, b') (by decide)
  let T : Fin (6 * 256) → ZMod ρ.m := join (W - off) (by decide)
  rw [unif_apply]
  refine le_trans (mean_mono _ (g' := fun a => ∏ p, ind (ρ.cell (a p + B p) = T p)) fun a _ => ?_) (le_trans ?_ ρ.most_pow)
  · by_cases e : off + (ρ.bracket (half 768 false a + b), ρ.bracket (half 768 true a + b')) = W
    · rw [ind_pos e, prod_eq_one fun p _ => ind_pos ?_]
      subst e
      simp only [B, T, join, add_sub_cancel_left]
      split_ifs with h
      · rfl
      · show _ = ρ.cell (a ⟨p - 768 + 768, _⟩ + _)
        congr 3; ext; dsimp only; omega
    · rw [ind_neg e]; exact zero_le
  · rw [unif_pi, Gauss.mean_each_prod (fun _ => unif _) fun p x => ind (ρ.cell (x + B p) = T p)]
    exact (prod_le_pow_card _ _ _ fun p _ => ρ.cell_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])
end Row

namespace Three
variable {Γ : Setting}
/-- Some hidden group enters each half of the sum through one bracket. -/
theorem exists_lead (k : Kind Γ) : ∃ g, Hidden k.1 g ∧ ∀ a : Fin 3 → Γ.ρ.Value, ∃ (off : Γ.ρ.Wrap) (b b' : Fin 768 → ZMod Γ.ρ.span), ∀ y,
    (Form.three.add fun p => if k.1 p = Γ.u then 0 else Γ.ρ.part .three (update a g y) p) =
      off + (Γ.ρ.bracket (half 768 false y + b), Γ.ρ.bracket (half 768 true y + b')) := by
  have inj : Injective k.1 := StrictMono.injective k.2
  have ne {i j : Fin 3} (h : k.1 i = Γ.u) (e : j ≠ i) : k.1 j ≠ Γ.u := fun h' => e (inj (h'.trans h.symm))
  by_cases h0 : k.1 0 = Γ.u
  · have h1 := ne h0 (j := 1) (by decide); have h2 := ne h0 (j := 2) (by decide)
    refine ⟨1, (hidden_iff ..).2 ⟨h1, h2⟩, fun a => ⟨(Γ.ρ.bracket (half 768 true (a 2)), Γ.ρ.bracket (half 768 true (a 2))), 0,
      half 768 true (a 0), fun y => ?_⟩⟩
    simp [Form.add, Row.part, Form.part, h0, h1, h2, add_comm]; abel
  by_cases h1 : k.1 1 = Γ.u
  · have h2 := ne h1 (j := 2) (by decide)
    refine ⟨2, (hidden_iff ..).2 ⟨h2, h0⟩, fun a => ⟨(Γ.ρ.bracket (half 768 false (a 1)), Γ.ρ.bracket (half 768 false (a 1))),
      half 768 false (a 0), 0, fun y => ?_⟩⟩
    simp [Form.add, Row.part, Form.part, h0, h1, h2, add_comm]; constructor <;> abel
  refine ⟨0, (hidden_iff ..).2 ⟨h0, h1⟩, fun a => ?_⟩
  by_cases h2 : k.1 2 = Γ.u
  · refine ⟨(-Γ.ρ.bracket (half 768 true (a 2)), -Γ.ρ.bracket (half 768 false (a 1))), half 768 false (a 2), half 768 true (a 1), fun y => ?_⟩
    simp [Form.add, Row.part, Form.part, h0, h1, h2, sub_eq_neg_add]
  · refine ⟨(Γ.ρ.bracket (half 768 false (a 1)), Γ.ρ.bracket (half 768 true (a 2))), half 768 false (a 2), half 768 true (a 1), fun y => ?_⟩
    simp [Form.add, Row.part, Form.part, h0, h1, h2]; constructor <;> abel
theorem cells : Cells := by
  intro Γ A k x off W
  obtain ⟨g, hg, h⟩ := exists_lead k
  rw [← mean_ind_eq, mean_map', Core.Sim.values, mean_each_update _ g, mean_comm, if_pos (by simpa [hiddenSet] using hg)]
  refine mean_le _ fun v _ => ?_
  obtain ⟨off', b, b', e⟩ := h fun i => if Hidden k.1 i then v i else Γ.ρ.value (image A ((Γ.D.nonce A (x i).1).getD 0))
  refine le_of_eq_of_le (mean_congr _ fun y _ => ?_) (Γ.ρ.halves_le (off + off') b b' W)
  rw [add_assoc, ← e y]
  have : (fun i => if Hidden k.1 i then update v g y i else Γ.ρ.value (image A ((Γ.D.nonce A (x i).1).getD 0))) =
      update (fun i => if Hidden k.1 i then v i else Γ.ρ.value (image A ((Γ.D.nonce A (x i).1).getD 0))) g y := funext fun i => by
    by_cases c : i = g
    · subst c; simp [hg]
    · simp [c]
  rw [← this]; rfl
end Three
end Ogive
