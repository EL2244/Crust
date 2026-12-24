import SelfTarget.InterpB
/-! Bounds for polynomials near 0, from interpolation at the nodes i^2 h. -/
namespace Threshold.Target
open MM Ip

theorem Ip.const_of {P : Rat → Rat} (hP : IsPoly 1 P) (x y : Rat) : P x = P y := by
  obtain ⟨cs, l, e⟩ := hP
  rw [e, e]
  match cs, l with
  | [], _ => rfl
  | [c], _ => simp only [peval_cons, peval_nil]; grind
theorem Ip.one_le_succ (d : Nat) : (1 : Rat) ≤ (d + 1 : Nat) := by rw [cast_succ]; have := cast_nn d; grind
theorem Ip.sq_le {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := Skel.mul_le_mul' h h h0 h0
theorem Ip.near_bd {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) : Bd (a - b) b := ⟨by grind, by grind⟩
theorem Ip.diff_bd {a b : Rat} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : Bd (a - b) 1 := ⟨by grind, by grind⟩
theorem interp_rare {d : Nat} {P : Rat → Rat} (hP : IsPoly (d + 1) P) (h : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ P x ∧ P x ≤ 1) {ε : Rat}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : P ε ≤ P 0 + 4 * (d : Rat) ^ 2 * ε := by
  have z := h 0 Rat.le_refl (by decide)
  cases d with
  | zero => rw [const_of hP ε 0]; simp only [Rat.natCast_ofNat]; grind
  | succ d =>
    have D1 := one_le_succ d
    have DD : (0 : Rat) < ((d + 1 : Nat) : Rat) * (d + 1 : Nat) := Rat.mul_pos (by grind) (by grind)
    have c := cancel DD
    have hh := inv_pos DD
    have e0 := Rat.mul_nonneg h0 (Rat.le_of_lt DD)
    by_cases big : 1 ≤ ε * (((d + 1 : Nat) : Rat) * (d + 1 : Nat))
    · have := (h ε h0 h1).2
      grind
    · have small : ε ≤ (((d + 1 : Nat) : Rat) * (d + 1 : Nat))⁻¹ := le_of_mul DD (by rw [Rat.mul_comm _⁻¹, c]; grind)
      have k := core (Q := fun x => P x - P 0) (hP.sub (IsPoly.const _ _)) (by grind) hh (Bd.self h0) (δ := fun _ => 0)
        (fun _ => Rat.le_refl) (fun j l => by
          have p := node_pos hh l
          have j1 : (1 : Rat) ≤ j := Rat.natCast_le_natCast.2 l
          have q := Rat.mul_le_mul_of_nonneg_right (sq_le (by decide) j1) (Rat.le_of_lt hh)
          have a := near_bd h0 (Rat.le_trans small (Rat.le_trans (Skel.le_of_eq' (by simp only [Rat.one_mul])) q))
          exact (a.mul (Bd.self (Rat.le_of_lt (inv_pos p)))).mono (Skel.le_of_eq' ((cancel p).trans (Rat.add_zero 1).symm)))
        (K := 1) (fun i => Skel.le_of_eq' (lprod_eq_one fun _ _ => by grind)) (M := 1) (by decide) (b := fun _ => 1) fun i l l' => by
          have q := Rat.mul_le_mul_of_nonneg_right (sq_le (cast_nn i) (Rat.natCast_le_natCast.2 l')) (Rat.le_of_lt hh)
          have a := h _ (Rat.le_of_lt (node_pos hh l)) (by rw [c] at q; exact q)
          exact ⟨diff_bd a z, by rw [Rat.one_mul]; exact bet_le l'⟩
      have k2 := k.2
      rw [Rat.inv_inv] at k2
      grind

end Threshold.Target
