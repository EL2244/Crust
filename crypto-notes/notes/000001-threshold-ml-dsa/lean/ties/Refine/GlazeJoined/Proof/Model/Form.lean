import Refine.GlazeJoined.Statement.Model
/-! # A law as a polynomial: the map is linear, and what it does on places, products and constants -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Classical Finset
open _root_.Glaze.Game.Joined (Kind Form spot)
open Glaze (F)

variable (κ : Kind) (pairs : List (ℕ × ℕ))
abbrev at' (n : ℕ) : Form κ := Glaze.Game.Joined.entry (κ := κ) n
theorem form_add (g h : Law) : form κ pairs (g + h) = form κ pairs g + form κ pairs h := by
  simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib, List.sum_map_add, map_add]; ring
theorem form_smul (a : F) (g : Law) : form κ pairs (a • g) = a • form κ pairs g := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, smul_sum, List.smul_sum, List.map_map,
    Function.comp_def, map_mul, MvPolynomial.smul_eq_C_mul, mul_sum]
/-- The map as a linear one. -/
def formL : Law →ₗ[F] Form κ := ⟨⟨form κ pairs, form_add κ pairs⟩, form_smul κ pairs⟩
theorem formL_apply (g : Law) : formL κ pairs g = form κ pairs g := rfl
theorem form_const (a : F) : formL κ pairs (const a) = MvPolynomial.C a := by simp [formL_apply, form, const]
theorem form_entry {p : ℕ} (h : p < 17 * κ.rows) : formL κ pairs (entry p) = at' κ p := by
  simp only [formL_apply, form, entry, Pi.zero_apply, zero_smul, sum_const_zero, List.map_const', List.sum_replicate, smul_zero, map_zero, add_zero]
  rw [sum_eq_single p (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) (fun n => absurd (mem_range.2 h) n), Pi.single_eq_same, one_smul]
theorem form_times (hn : pairs.Nodup) {p p' : ℕ} (h : p % 17 = p' % 17) (hm : (p / 17, p' / 17) ∈ pairs) :
    formL κ pairs (times p p') = at' κ p * at' κ p' := by
  simp only [formL_apply, form, times, Pi.zero_apply, zero_smul, sum_const_zero, map_zero, add_zero, zero_add]
  rw [← List.sum_toFinset _ hn, sum_eq_single (p / 17, p' / 17), sum_eq_single (p % 17)]
  · rw [Nat.div_add_mod, h, Nat.div_add_mod, Pi.single_eq_same, one_smul]
  · intro c hc e
    rw [Pi.single_eq_of_ne, zero_smul]
    intro q; have := congrArg Prod.fst q; have := mem_range.1 hc; simp only at *; omega
  · exact fun n => absurd (mem_range.2 (Nat.mod_lt _ (by norm_num))) n
  · rintro ⟨a, b⟩ _ e
    refine sum_eq_zero fun c hc => ?_
    rw [Pi.single_eq_of_ne, zero_smul]
    intro q; have := mem_range.1 hc
    obtain ⟨q1, q2⟩ := Prod.mk.inj q
    exact e (Prod.ext (by simp only; omega) (by simp only; omega))
  · exact fun n => absurd (List.mem_toFinset.2 hm) n

/-! ## The spread -/
section
open _root_.Glaze.Game.Joined (spread Spot)
variable {κ} (w : Fin 17 → F) (row : Fin κ.rows → F)
/-- The value of one monomial. -/
def term (m : Spot κ →₀ ℕ) : F := if m = 0 then 0 else w (if h : m.support.Nonempty then h.choose.2 else 0) * m.prod fun c k => row c.1 ^ k
def spreadL : Form κ →ₗ[F] F := (MvPolynomial.basisMonomials (Spot κ) F).constr F (term w row)
theorem spread_mono (m : Spot κ →₀ ℕ) : spreadL w row (MvPolynomial.monomial m 1) = term w row m := by
  have := (MvPolynomial.basisMonomials (Spot κ) F).constr_basis F (term w row) m
  rwa [MvPolynomial.coe_basisMonomials] at this
theorem spreadL_apply (g : Form κ) : spreadL w row g = spread g w row := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff g]
  rw [map_sum, spread, ← sum_erase (s := g.support) (a := 0) (by
    rw [← mul_one (g.coeff 0), ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul, spread_mono]; simp [term])]
  refine sum_congr rfl fun m hm => ?_
  rw [← mul_one (g.coeff m), ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul, spread_mono, term, if_neg (ne_of_mem_erase hm)]; simp
theorem term_of (m : Spot κ →₀ ℕ) (c : Fin 17) (h0 : m ≠ 0) (h : ∀ x ∈ m.support, x.2 = c) : term w row m = w c * m.prod fun x k => row x.1 ^ k := by
  have hn := Finsupp.support_nonempty_iff.2 h0
  rw [term, if_neg h0, dif_pos hn, h _ hn.choose_spec]
theorem spread_one (x : Spot κ) : spreadL w row (MvPolynomial.X x) = w x.2 * row x.1 := by
  rw [MvPolynomial.X, spread_mono, term_of w row _ x.2 (by simp) (by simp [Finsupp.support_single_ne_zero])]; simp
theorem spread_two (x y : Spot κ) (h : x.2 = y.2) : spreadL w row (MvPolynomial.X x * MvPolynomial.X y) = w x.2 * row x.1 * row y.1 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, spread_mono, term_of w row _ x.2 (by simp), mul_assoc,
    Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
  · simp
  · intro z hz
    rcases mem_union.1 (Finsupp.support_add hz) with m | m <;> rw [Finsupp.support_single_ne_zero _ one_ne_zero, mem_singleton] at m <;> simp [m, h]
theorem spread_C (a : F) : spreadL w row (MvPolynomial.C a : Form κ) = 0 := by
  rw [show (MvPolynomial.C a : Form κ) = a • MvPolynomial.monomial 0 1 by simp [MvPolynomial.smul_eq_C_mul], map_smul, spread_mono]; simp [term]
end

theorem spreads' : Spreads := by
  intro κ pairs g w row _
  constructor
  · rw [← spreadL_apply, form, Law.spread]
    simp only [map_add, map_sum, map_smul, map_list_sum, List.map_map, Function.comp_def, spread_C, add_zero]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun p _ => by rw [Glaze.Game.Joined.entry, spread_one]; simp [spot, Fin.ofNat]
    · refine congrArg List.sum (List.map_congr_left fun r _ => sum_congr rfl fun c hc => ?_)
      have := mem_range.1 hc
      rw [Glaze.Game.Joined.entry, Glaze.Game.Joined.entry, spread_two _ _ _ _ (by simp [spot, Fin.ofNat])]
      have e (a : ℕ) : (17 * a + c) / 17 = a := by omega
      simp [spot, Fin.ofNat, e]
  · simp only [form, MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Glaze.Game.Joined.entry,
      MvPolynomial.coeff_zero_X, smul_zero, sum_const_zero, zero_add, MvPolynomial.coeff_zero_C, add_eq_right]
    rw [← MvPolynomial.constantCoeff_eq, map_list_sum]
    simp [List.map_map, Function.comp_def]

end Refine.GlazeJoined.Model
