import Mathlib
import Balance
import BalanceSumStep
import SparseMatrix
/-! Theorem 1 for classical queries, over the setup and the oracle. -/
open Finset Function Matrix

namespace FieldChallenge
open OneWordPerRow

theorem dens_prod {α β : Type*} [Finite α] [Finite β] [Nonempty α] [Nonempty β] (W : Set (α × β)) (Bad : Set α)
    (ε : ℝ) (ε0 : 0 ≤ ε) (h : ∀ a ∉ Bad, dens {b | (a, b) ∈ W} ≤ ε) : dens W ≤ dens Bad + ε := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  have a0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have b0 : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have e : (W.ncard : ℝ) = ∑ a, ({b | (a, b) ∈ W}.ncard : ℝ) := by
    simp only [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, card_filter]
    rw [← Nat.cast_sum, ← Fintype.sum_prod_type' fun a b => if (a, b) ∈ W then 1 else 0, ← card_filter]
    congr 2; ext; simp
  have : ∀ a, ({b | (a, b) ∈ W}.ncard : ℝ) ≤ ((if a ∈ Bad then 1 else 0) + ε) * Fintype.card β := fun a => by
    rw [← div_le_iff₀ b0, ← Nat.card_eq_fintype_card]
    split_ifs with c
    · refine le_add_of_le_of_nonneg (div_le_one_of_le₀ ?_ (by positivity)) ε0
      exact_mod_cast Set.ncard_le_card _
    · rw [zero_add]; exact h a c
  rw [dens, dens, e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.cast_mul,
    div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
  rw [← sum_mul, sum_add_distrib, sum_boole, Set.ncard_eq_toFinset_card']
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [show filter (· ∈ Bad) univ = Bad.toFinset by ext; simp]
  field_simp

abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- the generator G = (G₁, G₂) on 192-bit seeds, and the encodings: enc of the values in range in nv bits, and
word, which reads G₂(sd) as a word if it encodes one. The string cw has nv + 516 bits: 568 for a value of 52 bits,
and 600 for a value and an asset index. -/
structure Generator (F : Type) {Val : Type} (range : Set Val) (nv nw : ℕ) where
  G1 : Bits 192 → Bits (nv + 516)
  G2 : Bits 192 → Bits nw
  enc : Val → Bits nv
  enc_inj : Set.InjOn enc range
  word : Bits nw → Option F

variable {F Val : Type} {range : Set Val} {nv nw : ℕ}
/-- cw = G₁(sd) ⊕ M_c(v, w) with w = G₂(sd) and v in range -/
def Generator.Commits (G : Generator F range nv nw) (Mc : Matrix (Fin (nv + 516)) (Fin nv ⊕ Fin nw) (ZMod 2))
    (cw : Bits (nv + 516)) (v : Val) (w : F) : Prop :=
  v ∈ range ∧ ∃ sd, G.word (G.G2 sd) = some w ∧ cw = G.G1 sd + Mc *ᵥ Sum.elim (G.enc v) (G.G2 sd)

theorem collisions {k m nv nw : ℕ} (G1 : Bits k → Bits m) (G2 : Bits k → Bits nw) :
    dens {M : Matrix (Fin m) (Fin nv ⊕ Fin nw) (ZMod 2) | ∃ s s' v v', (v, G2 s) ≠ (v', G2 s') ∧
        G1 s + M *ᵥ Sum.elim v (G2 s) = G1 s' + M *ᵥ Sum.elim v' (G2 s')} ≤
      ((2 ^ k * (2 ^ k - 1) / 2 + 1) * 2 ^ nv : ℕ) / 2 ^ m := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, 2 ^ k = S + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  let e : Fin (S + 1) ≃ Bits k := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  have h := CommitWordBinding.del_cw (nv := Fin nv) (G1 ∘ e) (G2 ∘ e)
  rw [dens, Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Nat.card_eq_fintype_card,
    div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity), hS]
  simp only [Fintype.card_fun, ZMod.card, Nat.choose_two_right, Fintype.card_fin] at h
  simp only [e.surjective.exists]
  exact_mod_cast h

/-- δ_cw: for any generator, every cw fixes at most one pair (v, w), except with probability 2^-133 over M_c. -/
theorem not_binding (G : Generator F range nv nw) : dens {Mc | ¬ Binding (G.Commits Mc)} ≤ 1 / 2 ^ 133 := by
  refine (dens_mono fun Mc hM => ?_).trans ((collisions (nv := nv) G.G1 G.G2).trans ?_)
  · by_contra c
    refine hM fun cw v w v' w' ⟨r, s, a, b⟩ ⟨r', s', a', b'⟩ => ?_
    by_cases x : (G.enc v, G.G2 s) = (G.enc v', G.G2 s')
    · obtain ⟨x1, x2⟩ := Prod.mk.inj x
      exact ⟨G.enc_inj r r' x1, Option.some.inj (by rw [← a, x2, a'])⟩
    · exact (c ⟨s, s', _, _, x, b.symm.trans b'⟩).elim
  · rw [div_le_iff₀ (by positivity), pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm, mul_left_comm,
      show 516 = 200 + 200 + 116 from rfl, pow_add, pow_add]
    gcongr; norm_num

variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {P : Neg d K} [Field F]
  {sp : Scheme P F} {Dg Msg : Type}

theorem over_setup (hv : sp.Valid) (G : Generator F range nv nw) {Ω : Type*} [Finite Ω] [Nonempty Ω]
    (W : Set (((Fin sp.M → sp.Vec) × Matrix (Fin (nv + 516)) (Fin nv ⊕ Fin nw) (ZMod 2)) × Ω)) (ε : ℝ) (ε0 : 0 ≤ ε)
    (h : ∀ A M, Sparse A → Binding (G.Commits M) → dens {ω | ((A, M), ω) ∈ W} ≤ ε) :
    dens W ≤ 1 / 2 ^ 133 + sp.δA + ε := by
  have := hv.finite
  refine (dens_prod W {s | ¬ (Sparse s.1 ∧ Binding (G.Commits s.2))} ε ε0 fun s hs => ?_).trans ?_
  · simp only [Set.mem_setOf_eq, not_not] at hs
    exact h _ _ hs.1 hs.2
  have := dens_prod {s : (Fin sp.M → sp.Vec) × _ | ¬ (Sparse s.1 ∧ Binding (G.Commits s.2))} {A | ¬ Sparse A} _
    (by positivity) fun A hA => le_trans (dens_mono fun M (hM : ¬ _) b => hM ⟨not_not.1 hA, b⟩) (not_binding G)
  have := not_sparse hv.toValid
  linarith

/-- the setup: the matrix A and the map M_c -/
abbrev Setup (sp : Scheme P F) (nv nw : ℕ) :=
  (Fin sp.M → sp.Vec) × Matrix (Fin (nv + 516)) (Fin nv ⊕ Fin nw) (ZMod 2)

/-- Theorem 1, classical queries. For any generator and any attacker that sees the setup and makes at most Q
queries, Ver's included, the probability over the setup and the oracle that Ver accepts, that extraction succeeds
and that the values do not add up to V is at most δ_cw + δ_A + Q max(δ₂, (n* - 1)/N). -/
theorem balance [Finite F] [Finite Dg] (hv : sp.Valid) (G : Generator F (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) 52 nw)
    (H0 : Oracle sp (Bits 568) Dg Msg) (Dom : Finset (Query sp (Bits 568) Dg Msg)) (Q : ℕ) 
    (T : Setup sp 52 nw → Alg _ _ (Output sp (Bits 568) Dg Msg)) (hT : ∀ s, (T s).Within Dom Q (Output.Reads s.1)) :
    dens {p : Setup sp 52 nw × Oracles H0 Dom | ((T p.1).run p.2.1).Wins p.1.1 (G.Commits p.1.2) p.2.1} ≤
      1 / 2 ^ 133 + sp.δA + Q * sp.ε := by
  have := hv.finite
  have : ∀ ξ : Query sp (Bits 568) Dg Msg, Finite ξ.Out := fun ξ => by cases ξ <;> infer_instance
  exact over_setup hv G _ _ (mul_nonneg (Nat.cast_nonneg _) hv.ε_nonneg) fun A M a b => by
    simp only [Set.mem_setOf_eq]; exact balance_good_setup A _ hv a b H0 (hT (A, M))

#print axioms not_binding
#print axioms balance
end FieldChallenge
