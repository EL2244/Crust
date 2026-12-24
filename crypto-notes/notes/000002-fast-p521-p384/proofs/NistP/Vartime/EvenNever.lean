import NistP.Protocol.UndecidedHalf
import NistP.Cert.Shell.Ideal

/-!
# A routine that never decides is not rarely inconclusive
-/
namespace NistP.Vartime
open Finset Curve Shell Api ByteGame
variable {C : Curve}

private theorem gives_of {l : ℕ} (x : Signing C l) (hr : (C.xNat (pub x.2.2) : C.S) ≠ 0)
    (hs : (C.xNat (pub x.2.2) : C.S) * x.2.1 + C.scalar x.e ≠ 0) : ∃ rs, x.Gives rs := by
  have range (x : (C.S)ˣ) : 0 < beNat (beBytes C.bytes (x : C.S).val) ∧ beNat (beBytes C.bytes (x : C.S).val) < C.n := by
    rw [beNat_beBytes (val_lt_bytes_S _)]
    exact ⟨Nat.pos_of_ne_zero fun e => x.ne_zero ((ZMod.val_eq_zero _).1 e), ZMod.val_lt _⟩
  obtain ⟨a, b, h⟩ := exists_isAff (unit_ne x.2.2)
  refine ⟨_, api_ecdsaSign (range _) (range _) (r := C.xNat (pub x.2.2)) (s := (x.2.2 : C.S)⁻¹ * (C.scalar x.e + C.xNat (pub x.2.2) * x.2.1)) ?_⟩
  simp only [scalar_be]
  exact ⟨⟨a, b, h, by rw [pub, xNat_of_isAff h]⟩, rfl, hr, mul_ne_zero (inv_ne_zero x.2.2.ne_zero) (by rwa [add_comm])⟩

private theorem xNat_neg (k : (C.S)ˣ) : C.xNat (pub (-k)) = C.xNat (pub k) := by
  obtain ⟨a, b, h⟩ := exists_isAff (unit_ne k)
  have := h.neg
  rw [pub, pub, xNat_of_isAff h, Units.val_neg, neg_smul, xNat_of_isAff this]

private theorem pr_r_zero : pr (fun k : (C.S)ˣ => (C.xNat (pub k) : C.S) = 0) ≤ 4 * (1 / (C.n - 1)) := by
  classical
  refine (pr_mono (q := fun k : (C.S)ˣ => ∃ y ∈ ({2, 3} : Finset UInt8) ×ˢ ({0, C.n} : Finset ℕ),
    C.encodeC ((k : C.S) • C.G) = y.1 :: beBytes C.bytes y.2) fun k hk => ?_).trans
    ((pr_exists_finset_le _ (γ := 1 / (C.n - 1)) fun y _ => ?_).trans ?_)
  · obtain ⟨x, y, a⟩ := exists_isAff (unit_ne k)
    rw [pub, xNat_of_isAff a, ZMod.natCast_eq_zero_iff] at hk
    have := (mod_n_eq_iff (ZMod.val_lt x) C.n_prime.pos).1 (Nat.mod_eq_zero_of_dvd hk)
    refine ⟨(_, x.val), mem_product.2 ⟨?_, by simpa using this⟩, encodeC_of_isAff a⟩
    show (if y.val % 2 = 1 then (3 : UInt8) else 2) ∈ _
    split <;> simp
  · rw [← card_units]
    exact pr_le_of_unique fun a b ha hb => by
      have e := (decodeC_eq_some_iff.2 ⟨unit_ne a, rfl⟩).symm.trans ((congrArg C.decodeC (ha.trans hb.symm)).trans (decodeC_eq_some_iff.2 ⟨unit_ne b, rfl⟩))
      exact Units.ext (smul_left_injective C.S C.G_ne_zero (Option.some.inj e))
  · have : #(({2, 3} : Finset UInt8) ×ˢ ({0, C.n} : Finset ℕ)) ≤ 4 := by
      rw [card_product]; exact Nat.mul_le_mul card_le_two card_le_two
    have := n_sub_one_pos (C := C)
    gcongr; exact_mod_cast ‹_ ≤ 4›

/-- Signing succeeds but for a share of `5 / (n - 1)`. -/
theorem pr_not_gives {l : ℕ} : pr (fun x : Signing C l => ¬ ∃ rs, x.even.Gives rs) ≤ 5 * (1 / (C.n - 1)) := by
  have h1 : pr (fun x : Signing C l => (C.xNat (pub x.2.2) : C.S) = 0) ≤ 4 * (1 / (C.n - 1)) :=
    pr_prod_le_of_right fun _ => pr_prod_le_of_right fun _ => pr_r_zero
  have h2 : pr (fun x : Signing C l => (C.xNat (pub x.2.2) : C.S) ≠ 0 ∧ (C.xNat (pub x.2.2) : C.S) * x.2.1 + C.scalar x.e = 0) ≤ 1 / (C.n - 1) :=
    pr_prod_le_of_right fun y => pr_prod_le_of_left fun k => by
      by_cases z : (C.xNat (pub k) : C.S) = 0
      · exact pr_le_of_false (fun _ h => h.1 z) (by have := n_sub_one_pos (C := C); positivity)
      · exact (pr_mono fun _ h => h.2).trans (pr_unit_eq (c₀ := C.scalar (digestToE C.toParams (beBytes l y))) fun h => z h.1)
  refine le_trans (pr_mono fun x h => ?_) ((pr_or_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
  by_contra! c
  refine h (gives_of _ ?_ ?_) <;> unfold Signing.even <;> split
  · exact c.1
  · simpa only [xNat_neg] using c.1
  · exact c.2 c.1
  · simp only [xNat_neg]; exact c.2 c.1

/-- STATUS: (Negative) A routine that always returns `Z = 0` does not meet `RareEven` with the bound `1 / 2`, for the proposals of `RareFour`. -/
theorem not_rareEven_never {l : ℕ} {su} : ¬ RareEven (C := C) (fun _ _ _ _ _ _ _ => (0, 0, 0)) su
    (fun x => x.Fits ((C.bits + 1) / 2) ∧ x.Lowest 16) l (1 / 2) := by
  intro H
  obtain ⟨W, h1, h2⟩ := euclidHint_lowest (C := C) le_rfl 16
  have t := H.total (ideal C 1 one_ne_zero) _ W h2
  have one : (1 : ℝ) ≤ _ := le_trans (le_trans (by simp [pr, ind]) (pr_mono (p := fun _ => True) fun x _ => ?_))
    ((pr_or_le _ _).trans (add_le_add pr_not_gives t))
  · have n : (2 : ℝ) ^ 255 < C.n := by
      exact_mod_cast (Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega)).trans_lt C.n_lower
    have w : (#W : ℝ) ≤ 2 ^ 33 := by exact_mod_cast h1
    have p := n_sub_one_pos (C := C)
    have : (5 + #W : ℝ) / (C.n - 1) < 1 / 2 := by rw [div_lt_iff₀ p]; nlinarith
    have e : 5 * (1 / ((C.n : ℝ) - 1)) + (1 / 2 + #W / (C.n - 1)) = 1 / 2 + (5 + #W : ℝ) / (C.n - 1) := by ring
    linarith
  · refine or_iff_not_imp_left.2 fun g => ?_
    obtain ⟨rs, g⟩ := not_not.1 g
    refine ⟨rs, fun _ _ _ => (C.G, true), g, ?_⟩
    simp only [ecdsaVerifyWith, guessEven, halfEquation]
    split <;> simp
end NistP.Vartime
