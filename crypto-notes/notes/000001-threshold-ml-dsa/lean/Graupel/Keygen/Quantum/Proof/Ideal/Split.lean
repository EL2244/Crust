import Graupel.Keygen.Quantum.Proof.Ideal.Tables
/-! # The items of the checks -/
set_option exponentiation.threshold 1100
noncomputable section
namespace Graupel.Keygen.Quantum.Ideal
open Classical Finset Function Common Common.Projection Polynomial
open Checks
open scoped ENNReal
variable {L : Layout} {T : ℕ}

/-! ## Long vectors under the first coin -/
/-- A vector and an offset modulo M. -/
abbrev Long (M : ℕ) := (Fin 61440 → ZMod M) × (Fin 512 → ZMod M)
def Long.bad {M : ℕ} (T B : ℕ) (y : Long M) (bits : Bits) : Prop :=
  (T : ℤ) * B ≤ 128 * normSq M (fun j => ((y.1 j).val : ℤ)) ∧
    128 * normSq M (Projection.image bits (fun j => ((y.1 j).val : ℤ)) fun r => ((y.2 r).val : ℤ)) ≤ 88 * T * B
theorem Long.rare {M B : ℕ} (h1 : 1 ≤ T) (hT : T ≤ 128) (hB : 0 < B) (hM : 16 * B ≤ M ^ 2) (y : Long M) :
    mean (unif Bits) (fun b => ind (y.bad T B b)) ≤ 2 ^ (-136.26 : ℝ) := by
  by_cases h : (T : ℤ) * B ≤ 128 * normSq M (fun j => ((y.1 j).val : ℤ))
  · exact (mean_ind_mono _ fun b _ e => e.2).trans (projection_any _ _ h1 hT hB hM h)
  · simp only [Long.bad, h, false_and, ind_false, Common.mean_const, zero_le]
theorem normSq_congr {ι : Type} [Fintype ι] {M : ℕ} {v w : ι → ℤ} (h : ∀ i, (v i : ZMod M) = w i) : normSq M v = normSq M w :=
  sum_congr rfl fun i _ => by rw [h i]
theorem Long.of {M B : ℕ} [NeZero M] {v : Fin 61440 → ℤ} {o : Fin 512 → ℤ} {bits : Bits} (hv : (T : ℤ) * B ≤ 128 * normSq M v)
    (h : 128 * normSq M (Projection.image bits v o) ≤ 88 * T * B) : Long.bad T B ((fun j => v j, fun r => o r) : Long M) bits := by
  refine ⟨hv.trans_eq (congrArg _ (normSq_congr fun j => by simp)), le_of_eq_of_le (congrArg _ (normSq_congr fun r => ?_)) h⟩
  simp [Projection.image]
instance (b : Fin L.G) : NeZero (L.modulus b) := ⟨prod_ne_zero_iff.2 fun l _ => (prime_prime l).ne_zero⟩
instance : NeZero P' := ⟨by norm_num [P']⟩
theorem modulus_le (b : Fin L.G) : L.modulus b ≤ 2 ^ 1020 := by
  refine (prod_le_pow_card _ _ _ fun l _ => prime_le l).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos (by have := card_le_univ (L.holds b); rw [Fintype.card_fin] at this; omega)
theorem few_long {M : ℕ} [NeZero M] (h : M ≤ 2 ^ 1020) : Few (Long M) (2 ^ 27) :=
  (((Few.fin (a := 16) (by norm_num)).fn (.zmod h)).pair ((Few.fin (a := 9) (by norm_num)).fn (.zmod h))).mono (by norm_num)
/-- The masks, u, or the error of one group. -/
def lengths (h1 : 1 ≤ T) (hT : T ≤ 128) (fits : Whole.layout.Fits) : Items Bits (2 ^ (-136.26 : ℝ)) where
  Y := ((_ : Fin 2) × Long P') ⊕ (b : Fin 55) × Long (Whole.layout.modulus b)
  some := ⟨.inl ⟨0, 0⟩⟩
  bad | .inl y => y.2.bad T (if y.1 = 0 then 2 ^ 63 else 2 ^ 69) | .inr y => y.2.bad T (Whole.layout.boundSq y.1)
  few := (Few.either (.cases (.fin (a := 6) (by norm_num)) fun _ => few_long ((by norm_num [P'] : P' ≤ 2 ^ 44).trans
    (Nat.pow_le_pow_right two_pos (by norm_num)))) (.cases (.fin (a := 6) (by norm_num)) fun b =>
      few_long (modulus_le (L := Whole.layout) b))).real (by norm_num)
  rare
    | .inl y => Long.rare h1 hT (by split_ifs <;> norm_num) (by split_ifs <;> norm_num [P']) _
    | .inr y => Long.rare h1 hT (fits y.1).1 (fits y.1).2 _

/-! ## False relations under the second coin -/
/-- The differences of a false relation, and the values that its claims must meet. -/
def relations : Items (Weights Whole.layout) (2 ^ (-133.88 : ℝ)) where
  Y := ((l : Fin 34) × (Fin 55 → Fin 512 → ZMod (prime l)) × (Fin (count l) → ZMod (prime l))) ⊕
    ((Fin 1536 → ZMod q) × (Fin 6 → ZMod q)) ⊕ (l : Fin 6) × (Fin 15360 → ZMod (primeQ l)) × (Fin 10 → ZMod (primeQ l))
  some := ⟨.inr (.inl 0)⟩
  bad
    | .inl y => fun w => y.2.1 ≠ 0 ∧ ∀ k, ∑ b, (w.1 y.1 k).1 b * ∑ r, (w.1 y.1 k).2 r * y.2.1 b r = y.2.2 k
    | .inr (.inl y) => fun w => y.1 ≠ 0 ∧ ∀ k, ∑ r, w.2.1 k r * y.1 r = y.2 k
    | .inr (.inr y) => fun w => y.2.1 ≠ 0 ∧ ∀ k, ∑ j, w.2.2 y.1 k j * y.2.1 j = y.2.2 k
  few := by
    have hq : Few (ZMod q) 30 := .zmod (by norm_num [q])
    have hp (l) : Few (ZMod (prime l)) 30 := .zmod (prime_le l)
    have hQ (l) : Few (ZMod (primeQ l)) 30 := .zmod (prime_le _)
    refine (Few.either (a := 2 ^ 21) (.mono (.cases (.fin (a := 6) (by norm_num)) fun l => .pair (.fn (.fin (a := 6) (by norm_num))
      (.fn (.fin (a := 9) (by norm_num)) (hp l))) (.fn (.fin (a := 3) ((by decide : ∀ l, count l ≤ 2 ^ 3) l)) (hp l))) (by norm_num))
      (.mono (.either (a := 2 ^ 20) (.mono (.pair (.fn (.fin (a := 11) (by norm_num)) hq) (.fn (.fin (a := 3) (by norm_num)) hq)) (by norm_num))
        (.mono (.cases (.fin (a := 3) (by norm_num)) fun l => .pair (.fn (.fin (a := 14) (by norm_num)) (hQ l))
          (.fn (.fin (a := 4) (by norm_num)) (hQ l))) (by norm_num))) (by norm_num))).real (by norm_num)
  rare
    | .inl ⟨l, d, τ⟩ => by
      by_cases h : d = 0
      · simp only [h, ne_eq, not_true, false_and, ind_false, Common.mean_const, zero_le]
      refine (mean_ind_mono _ fun _ _ e => e.2).trans (odds_prod_le' fun _ => ?_)
      refine (odds_some' (C := fun l => Fin (count l) → (Fin 55 → ZMod (prime l)) × (Fin 512 → ZMod (prime l))) l
        fun c => ∀ k, ∑ b, (c k).1 b * ∑ r, (c k).2 r * d b r = τ k).le.trans ?_
      exact (odds_pow (fun k (c : (Fin 55 → ZMod (prime l)) × (Fin 512 → ZMod (prime l))) => ∑ b, c.1 b * ∑ r, c.2 r * d b r = τ k)
        fun k => row' _ h _).trans (counts_holds.2.2.2.2.2.1 l)
    | .inr (.inl ⟨v, τ⟩) => by
      by_cases h : v = 0
      · simp only [h, ne_eq, not_true, false_and, ind_false, Common.mean_const, zero_le]
      refine (mean_ind_mono _ fun _ _ e => e.2).trans (odds_prod_le fun _ => odds_prod_le' fun _ => ?_)
      exact (odds_pow (fun k (β : Fin 1536 → ZMod q) => ∑ r, β r * v r = τ k) fun k => line' _ h _).trans
        (counts_holds.2.2.2.2.2.2.1.trans (two_le (by norm_num)))
    | .inr (.inr ⟨l, v, τ⟩) => by
      by_cases h : v = 0
      · simp only [h, ne_eq, not_true, false_and, ind_false, Common.mean_const, zero_le]
      refine (mean_ind_mono _ fun _ _ e => e.2).trans (odds_prod_le fun _ => odds_prod_le fun _ => ?_)
      refine (odds_some' (C := fun l => Fin 10 → Fin 15360 → ZMod (primeQ l)) l fun c => ∀ k, ∑ j, c k j * v j = τ k).le.trans ?_
      exact (odds_pow (fun k (β : Fin 15360 → ZMod (primeQ l)) => ∑ j, β j * v j = τ k) fun k => line' _ h _).trans
        ((counts_holds.2.2.2.2.2.2.2 l).trans (two_le (by norm_num)))
/-- Points that do not share the secret give a vector other than 0, whose product with the weights a passed test fixes. -/
theorem share_line {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] {H : Finset ℕ} (hH : ∀ i ∈ H, 0 < i ∧ i < p) {a : ι → ZMod p}
    {y : ℕ → ι → ZMod p} (n₀ : κ → ZMod p) (n : κ → ℕ → ZMod p) (bad : ¬ ∀ j, OnPoly T H (a j) fun i => y i j) :
    ∃ (v : ι → ZMod p) (τ : κ → ZMod p), v ≠ 0 ∧ ∀ k (β : ι → ZMod p),
      OnPoly T H (∑ j, β j * a j + n₀ k) (fun i => ∑ j, β j * y i j + n k i) → ∑ j, β j * v j = τ k := by
  simp only [onPoly_iff hH] at bad ⊢
  push Not at bad
  obtain ⟨j₀, m, hm, hne⟩ := bad
  set I := Lagrange.interpolate (insert 0 H) (fun i : ℕ => (i : ZMod p)) with hI
  refine ⟨fun j => (I (values (a j) fun i => y i j)).coeff m, fun k => -(I (values (n₀ k) (n k))).coeff m,
    fun h => hne (congrFun h j₀), fun k β h => ?_⟩
  have e : values (∑ j, β j * a j + n₀ k) (fun i => ∑ j, β j * y i j + n k i) =
      ∑ j, β j • (values (a j) fun i => y i j) + values (n₀ k) (n k) := by
    funext i; by_cases h0 : i = 0 <;> simp [values, h0]
  have := h m hm
  rw [e, map_add, map_sum, coeff_add, finsetSum_coeff] at this
  simp only [map_smul, coeff_smul, smul_eq_mul] at this
  exact eq_neg_of_add_eq_zero_left this

theorem apart {ι G : Type} [AddGroup G] {u v : ι → G} (h : u ≠ v) : (fun r => u r - v r) ≠ 0 :=
  fun e => h (funext fun r => sub_eq_zero.1 (congrFun e r))
theorem splits : Splits := fun T h1 hT fits => by
  refine ⟨lengths h1 hT fits, relations, fun U => ?_⟩
  obtain ⟨any⟩ := (lengths h1 hT fits).some
  obtain ⟨any'⟩ := relations.some
  by_cases false : U.Sized ∧ U.False T
  swap; · exact ⟨any, fun _ _ _ => ⟨any', fun _ e => absurd ⟨e.1, e.2.1⟩ false⟩⟩
  obtain ⟨hS, hF⟩ := false
  by_cases hm : (T * 2 ^ 63 : ℤ) ≤ 128 * lenSq (centred U.mask)
  · refine ⟨Sum.inl ⟨0, fun j => Checks.padded (centred U.mask) j, fun r => centred U.mask₂ r⟩, fun b no S => ⟨any', fun x e => absurd ?_ no⟩⟩
    refine Long.of (B := 2 ^ 63) ?_ (by exact_mod_cast e.2.2.1.2.1)
    have := lenSq_le_padded (by norm_num) U.mask
    push_cast; linarith
  by_cases hu : (T * 2 ^ 69 : ℤ) ≤ 128 * lenSq (centred U.u)
  · refine ⟨Sum.inl ⟨1, fun j => Checks.padded (centred U.u) j, fun r => centred U.mask₃ r⟩, fun b no S => ⟨any', fun x e => absurd ?_ no⟩⟩
    refine Long.of (B := 2 ^ 69) ?_ (by exact_mod_cast e.2.2.1.2.2)
    have := lenSq_le_padded (by norm_num) U.u
    push_cast; linarith
  obtain ⟨hz, hz'⟩ := values_small U hT hS hm hu
  rcases hF with h | h | ⟨b, h⟩ | h | ⟨l, h⟩
  · exact absurd h hm
  · exact absurd h hu
  · refine ⟨Sum.inr ⟨b, fun j => U.error b j, fun r => groupMask U b r⟩, fun bits no S => ?_⟩
    by_cases hg : ∃ l, gap U bits S l ≠ 0
    · obtain ⟨l, hl⟩ := hg
      refine ⟨Sum.inl ⟨l, gap U bits S l, fun k => (joined (U.digitMask l k) : ℤ)⟩, fun w e => ⟨hl, fun k => ?_⟩⟩
      have g := e.2.2.2.1 l k
      have h1 := join_mod (prime_prime l).pos hT _ _ _ hz g.1
      have := gap_form U bits S l (w.1 l k)
      rw [← g.2, h1] at this
      exact this.trans (by ring)
    · refine ⟨any', fun x e => absurd (Long.of h ?_) no⟩
      have := no_gap U bits S b fun l r => by
        have e : gap U bits S l = 0 := by by_contra e; exact hg ⟨l, e⟩
        rw [e]; rfl
      linarith [e.2.2.1.1 b]
  · have hv : (fun r => U.t r - ∑ i, U.A r i * (U.secret i : ZMod q)) ≠ 0 := apart h
    refine ⟨any, fun _ _ S => ⟨Sum.inr (Sum.inl (fun r => U.t r - ∑ i, U.A r i * (U.secret i : ZMod q), fun k => (joined (U.digitMaskT k) : ℤ))),
      fun w e => ⟨hv, fun k => ?_⟩⟩⟩
    have g := e.2.2.2.2.1 k
    have h1 := join_mod (Fact.out : q.Prime).pos hT _ _ _ hz' g.1
    have h2 : ∑ i, (∑ r, w.2.1 k r * U.A r i) * (U.secret i : ZMod q) = ∑ r, w.2.1 k r * ∑ i, U.A r i * (U.secret i : ZMod q) := by
      simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
    simp only [mul_sub, sum_sub_distrib]
    rw [← g.2, h1, h2]; ring
  · have hk : ∑ j, |U.secret (Whole.layout.key j)| ≤ 1900000000000 := by
      refine le_trans ?_ hz'
      rw [← sum_map univ Whole.layout.key fun i => |U.secret i|]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
    have hp : ∀ l, 128 < primeQ l := by decide +kernel
    obtain ⟨v, τ, hv, line⟩ := share_line (fun i hi => ⟨(hS.2 i hi).1, (hS.2 i hi).2.trans_lt (hp l)⟩)
      (fun k => ((joined (U.digitMaskS l k) : ℤ) : ZMod (primeQ l))) (U.maskPoint l) h
    refine ⟨any, fun _ _ S => ⟨Sum.inr (Sum.inr ⟨l, v, τ⟩), fun w e => ⟨hv, fun k => line k _ ?_⟩⟩⟩
    have g := e.2.2.2.2.2 l k
    have h2 := g.2
    rw [join_mod (Fact.out : (primeQ l).Prime).pos hT _ _ _ hk g.1] at h2
    convert h2 using 1
    simp only [Int.cast_sub, mul_sub, sum_sub_distrib]; ring
end Graupel.Keygen.Quantum.Ideal
