import LowerBounds.Joint.Proof.Order

/-! # Values that every party hides in full -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Var

/-- A symmetry that keeps the weights and the view and negates `f` leaves all of `E f²` hidden. -/
theorem condVar_of_symm {Ω T : Type*} [Fintype Ω] (W : Ω → ℝ) (π : Ω → T) (f : Ω → ℝ) (σ : Ω ≃ Ω)
    (h1 : ∀ ω, W (σ ω) = W ω) (h2 : ∀ ω, π (σ ω) = π ω) (h3 : ∀ ω, f (σ ω) = -f ω) :
    condVar W π f = ∑ ω, W ω * f ω ^ 2 := by
  classical
  have : ∀ ω, condMean W π f ω = 0 := by
    intro ω
    have e : ∑ ω' ∈ univ.filter (fun ω' => π ω' = π ω), W ω' * f ω' =
        ∑ ω' ∈ univ.filter (fun ω' => π ω' = π ω), -(W ω' * f ω') :=
      Finset.sum_equiv σ (by intro a; simp [h2]) (by intro a _; rw [h1, h3]; ring)
    rw [Finset.sum_neg_distrib] at e
    have e2 : ∑ ω' ∈ univ.filter (fun ω' => π ω' = π ω), W ω' * f ω' = 0 := by linarith
    unfold condMean
    rw [div_eq_zero_iff]; left; convert e2
  simp [condVar, this]

def parPoly (N s : ℕ) : ℤ := ∑ k ∈ range N, (-2) ^ k * (s.choose (k + 1) : ℤ)

theorem parPoly_full (s : ℕ) : ∀ N, s ≤ N → parPoly N s = (s % 2 : ℕ) := by
  induction s with
  | zero => intro N _; simp [parPoly]
  | succ s ih =>
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have e : parPoly (M + 1) (s + 1) = parPoly (M + 1) s + 1 - 2 * parPoly M s := by
      unfold parPoly
      simp only [Nat.choose_succ_succ', Nat.cast_add, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun k => (-2 : ℤ) ^ k * (s.choose k : ℤ)), Finset.mul_sum]
      have : ∑ k ∈ range M, (-2 : ℤ) ^ (k + 1) * (s.choose (k + 1) : ℤ) =
          -∑ k ∈ range M, 2 * ((-2 : ℤ) ^ k * (s.choose (k + 1) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; simp; ring
    rw [e, ih (M + 1) (by omega), ih M (by omega)]
    omega

theorem parPoly_trunc (D s n : ℕ) : parPoly (D + n) s ≡ parPoly D s [ZMOD 2 ^ D] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : parPoly (D + (n + 1)) s = parPoly (D + n) s + (-2) ^ (D + n) * (s.choose (D + n + 1) : ℤ) :=
      Finset.sum_range_succ _ _
    rw [this]
    have z : (-2 : ℤ) ^ (D + n) * (s.choose (D + n + 1) : ℤ) ≡ 0 [ZMOD 2 ^ D] := by
      rw [Int.modEq_zero_iff_dvd]
      refine Dvd.dvd.mul_right ?_ _
      rw [pow_add, neg_pow]
      exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
    simpa using ih.add z

theorem parity_poly (D s : ℕ) : ((s % 2 : ℕ) : ℤ) ≡ parPoly D s [ZMOD 2 ^ D] := by
  rw [← parPoly_full s (D + s) (by omega)]; exact parPoly_trunc D s s

theorem choose_esymm {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → Bool) (k : ℕ) :
    (((univ.filter fun i => b i = true).card.choose k : ℕ) : ℤ) =
      ∑ A ∈ powersetCard k (univ : Finset ι), ∏ i ∈ A, (if b i = true then (1 : ℤ) else 0) := by
  rw [← Finset.card_powersetCard]
  have e : ∀ A : Finset ι, ∏ i ∈ A, (if b i = true then (1 : ℤ) else 0) =
      if A ⊆ univ.filter (fun i => b i = true) then 1 else 0 := by
    intro A
    split_ifs with hA
    · exact Finset.prod_eq_one fun i hi => by simp [(mem_filter.1 (hA hi)).2]
    · obtain ⟨i, hi, hn⟩ := Finset.not_subset.1 hA
      exact Finset.prod_eq_zero hi (by simpa using hn)
  simp only [e, Finset.sum_boole]
  norm_cast
  congr 1
  ext A
  simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
  tauto

theorem xor_degree {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℕ) (b : ι → Bool) :
    (((univ.filter fun i => b i = true).card % 2 : ℕ) : ℤ) ≡
      ∑ k ∈ range D, (-2) ^ k * ∑ A ∈ powersetCard (k + 1) (univ : Finset ι),
        ∏ i ∈ A, (if b i = true then (1 : ℤ) else 0) [ZMOD 2 ^ D] := by
  simp only [← choose_esymm]; exact parity_poly D _


variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_update_add {G : Type} [AddCommGroup G] (ω : ι → G) (h : ι) (x : G) :
    ∑ i, update ω h x i = x + ∑ i ∈ univ.erase h, ω i := by
  rw [← add_sum_erase _ _ (mem_univ h), update_self]
  exact congrArg _ (sum_congr rfl fun i hi => update_of_ne (ne_of_mem_erase hi) _ _)

/-- If the average over input `h` is a constant, it is the mean, and `h` hides all of the variance. -/
theorem hidden_eq_var {X : ι → Type} [∀ i, Fintype (X i)] (P : Inputs X) (f : (∀ i, X i) → ℝ) (h : ι) (c : ℝ)
    (hc : ∀ ω, P.avg h f ω = c) : P.mean f = c ∧ P.hiddenVar f h = P.var f := by
  have : P.mean f = c := by
    have := mean_avg P.isDist h f
    rw [show (∑ ω, pw P.p ω * avg P.p h f ω) = ∑ ω, pw P.p ω * c from sum_congr rfl fun ω _ => congrArg _ (hc ω),
      ← sum_mul, pw_sum P.isDist, one_mul] at this
    exact this
  exact ⟨this, by simp only [Inputs.hiddenVar, Inputs.var, hc, this]⟩

theorem avg_sum {G : Type} [AddCommGroup G] [Fintype G] (g : G → ℝ) (h : ι) (ω : ι → G) :
    (uniformInputs ι G).avg h (fun ω => g (∑ i, ω i)) ω = ∑ x, 1 / Fintype.card G * g x := by
  simp only [Inputs.avg, uniformInputs, sum_update_add]
  exact Equiv.sum_comp (Equiv.addRight _) fun x => 1 / (Fintype.card G : ℝ) * g x

theorem claimUniformSum : ClaimUniformSum := fun G _ _ g h => (hidden_eq_var _ _ h _ (avg_sum g h)).2

theorem parity_update (b : ι → Bool) (h : ι) :
    (univ.filter fun i => update b h true i = true).card % 2 + (univ.filter fun i => update b h false i = true).card % 2 = 1 := by
  have : (univ.filter fun i => update b h true i = true) = insert h (univ.filter fun i => update b h false i = true) := by
    ext i; by_cases c : i = h
    · subst c; simp
    · simp [c]
  rw [this, card_insert_of_notMem (by simp)]; omega

theorem claimParity : ClaimParity := by
  intro ι _ _ D Δ hΔ
  have two : ∀ b : ι → Bool, parity Δ b = 0 ∨ parity Δ b = Δ := fun b => by
    unfold parity
    rcases Nat.mod_two_eq_zero_or_one (univ.filter fun i => b i = true).card with e | e <;> simp [e]
  refine ⟨⟨0, fun b => by rcases two b with e | e <;> rw [e] <;> constructor <;> linarith⟩,
    ⟨fun e b => if 1 ≤ e.card ∧ e.card ≤ D then Δ * ((-2) ^ (e.card - 1) * ∏ i ∈ e, if b i = true then 1 else 0) else 0,
      fun e b b' hb => ?_, fun e he => ?_, fun b => ?_⟩, fun h => ?_⟩
  · beta_reduce
    rw [prod_congr rfl fun i hi => by rw [show b i = b' i from hb i hi]]
  · funext b; simp [not_le.2 he]
  · obtain ⟨k, hk⟩ := (xor_degree D b).symm.dvd
    refine ⟨k, ?_⟩
    have e : ∑ e : Finset ι, (if 1 ≤ e.card ∧ e.card ≤ D then
        Δ * ((-2) ^ (e.card - 1) * ∏ i ∈ e, if b i = true then 1 else 0) else 0 : ℝ) =
        Δ * ∑ k ∈ range D, (-2) ^ k * ∑ A ∈ powersetCard (k + 1) (univ : Finset ι),
          ∏ i ∈ A, (if b i = true then (1 : ℝ) else 0) := by
      rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := range D) (g := fun e : Finset ι => e.card - 1)
        (fun e he => by have := (mem_filter.1 he).2; rw [mem_range]; omega), mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [mul_sum, mul_sum]
      refine sum_congr (by ext e; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]; omega)
        fun e he => by rw [(mem_powersetCard.1 he).2, Nat.add_sub_cancel]
    have := congrArg (Int.cast : ℤ → ℝ) hk
    push_cast at this
    rw [e, parity, ← Int.cast_natCast (R := ℝ) (_ % 2)]; push_cast
    linear_combination Δ * this
  · have a : ∀ b, (uniformInputs ι Bool).avg h (parity Δ) b = Δ / 2 := fun b => by
      have := congrArg (Nat.cast : ℕ → ℝ) (parity_update b h)
      rw [Nat.cast_add, Nat.cast_one] at this
      simp only [Inputs.avg, uniformInputs, Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true,
        sum_insert, sum_singleton, parity, Fintype.card_bool, Nat.cast_ofNat]
      linear_combination Δ / 2 * this
    obtain ⟨m, e⟩ := hidden_eq_var _ _ h _ a
    have v : (uniformInputs ι Bool).var (parity Δ) = Δ ^ 2 / 4 := by
      rw [Inputs.var, m, Inputs.mean, sum_congr rfl fun b _ => by
        rw [show (parity Δ b - Δ / 2) ^ 2 = Δ ^ 2 / 4 by rcases two b with e | e <;> rw [e] <;> ring],
        ← sum_mul, Inputs.wt_sum, one_mul]
    exact ⟨e.trans v, v⟩

section Square
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {r : F → F}

theorem root_cases (hr : ∀ a, r (a ^ 2) ^ 2 = a ^ 2) (a : F) : a = r (a ^ 2) ∨ a = -r (a ^ 2) :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (hr a).symm

theorem rootSign_neg (h2 : (2 : F) ≠ 0) (hr : ∀ a, r (a ^ 2) ^ 2 = a ^ 2) (a : F) :
    rootSign r (-a) = -rootSign r a := by
  unfold rootSign
  by_cases h0 : a = 0
  · simp [h0]
  have ne : ¬ (a = r (a ^ 2) ∧ -a = r (a ^ 2)) := fun ⟨e1, e2⟩ =>
    h0 ((mul_eq_zero.1 (show 2 * a = 0 by linear_combination e1 - e2)).resolve_left h2)
  simp only [neg_eq_zero, h0, if_false, neg_sq]
  rcases root_cases hr a with e | e
  · rw [if_neg fun c => ne ⟨e, c⟩, if_pos e]
  · have e' : -a = r (a ^ 2) := by linear_combination -e
    rw [if_pos e', if_neg fun c => ne ⟨c, e'⟩]; rfl

theorem claimOpenedSquare : ClaimOpenedSquare := by
  intro ι F _ _ _ _ _ r h2 hr
  refine ⟨fun ω => ?_, fun h => ?_⟩
  · rw [← sum_div]
    generalize ∑ i, ω i = a
    unfold rootSign
    by_cases h0 : a = 0
    · simp [h0]
    have r0 : r (a ^ 2) ≠ 0 := fun c => h0 (by have := hr a; rw [c] at this; exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [← this]; ring))
    rw [if_neg h0, eq_div_iff r0]
    split_ifs with e
    · simpa using e.symm
    · have := (root_cases hr a).resolve_left e
      push_cast; linear_combination -this
  · have m := (hidden_eq_var _ _ h _ (avg_sum (ι := ι) (fun a : F => (rootSign r a : ℝ)) h)).1
    have z : ∑ x : F, 1 / (Fintype.card F : ℝ) * (rootSign r x : ℝ) = 0 := by
      have := Equiv.sum_comp (Equiv.neg F) fun x => 1 / (Fintype.card F : ℝ) * (rootSign r x : ℝ)
      simp only [Equiv.neg_apply, rootSign_neg h2 hr, Int.cast_neg, mul_neg, sum_neg_distrib] at this
      linarith
    have inv : Involutive fun ω : ι → F => update ω h (ω h - 2 * ∑ i, ω i) := fun ω => by
      have := add_sum_erase univ ω (mem_univ h)
      simp only [update_idem, update_self, sum_update_add]
      rw [show ω h - 2 * ∑ i, ω i - 2 * (ω h - 2 * ∑ i, ω i + ∑ i ∈ univ.erase h, ω i) = ω h by
        linear_combination -2 * this, update_eq_self]
    have neg : ∀ ω : ι → F, ∑ i, update ω h (ω h - 2 * ∑ i, ω i) i = -∑ i, ω i := fun ω => by
      have := add_sum_erase univ ω (mem_univ h)
      rw [sum_update_add]; linear_combination this
    rw [condVar_of_symm _ _ _ inv.toPerm (fun ω => by simp [Inputs.wt, uniformInputs]) (fun ω => by
        simp only [Involutive.coe_toPerm, neg, neg_sq, Prod.mk.injEq, true_and]
        exact funext fun i => update_of_ne i.2 _ _)
      (fun ω => by simp only [Involutive.coe_toPerm, neg, rootSign_neg h2 hr, Int.cast_neg])]
    have v : (uniformInputs ι F).var (fun ω => rootSign r (∑ i, ω i)) =
        (uniformInputs ι F).mean fun ω => (fun a : F => (rootSign r a : ℝ) ^ 2) (∑ i, ω i) := by
      simp only [Inputs.var, m, z, sub_zero]
    refine ⟨v.symm, ?_⟩
    rw [v, (hidden_eq_var _ _ h _ (avg_sum (ι := ι) (fun a : F => (rootSign r a : ℝ) ^ 2) h)).1, ← mul_sum]
    have c : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have : ∑ x : F, (rootSign r x : ℝ) ^ 2 = ∑ x : F, (1 - if x = 0 then 1 else 0) :=
      sum_congr rfl fun x _ => by unfold rootSign; split_ifs <;> norm_num
    rw [this, sum_sub_distrib]; simp; field_simp
end Square

end LowerBounds.Joint
