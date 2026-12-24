import MoulinMajority.Live.Hints.Proof.PairsPlan
import Common.Tools.RingRot
import Common.LowBits.Proof.KeysRing
/-! # Two low offsets: the moment over the matrix

The difference of two shifts reads two values of one column at each place. A colouring splits the values so that each place reads
one of each colour. Given the values of one colour, those of the other are independent, and each is read twice. -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games Common.Negacyclic
open scoped BigOperators

section Two
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] (π τ : ι ≃ ι) (col : ι → Bool) (hc : ∀ k, col (π k) = !col (τ k))
omit [DecidableEq ι] in
include hc in
theorem split_prod (g₁ g₂ : ι → ℝ) : ∏ k, (if col (π k) then g₁ k else g₂ k) = ∏ x, if col x then g₁ (π.symm x) * g₂ (τ.symm x) else 1 := by
  have e (k) : (if col (π k) then g₁ k else g₂ k) = (if col (π k) then g₁ k else 1) * (if col (τ k) then g₂ k else 1) := by
    rw [hc k]; cases col (τ k) <;> simp
  simp only [e, prod_mul_distrib]
  rw [← π.symm.prod_comp fun k => if col (π k) then g₁ k else 1, ← τ.symm.prod_comp fun k => if col (τ k) then g₂ k else 1,
    ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  simp only [Equiv.apply_symm_apply]
  cases col x <;> simp
/-- Two vectors trade the values of one colour. -/
def trade (u : (ι → X) × (ι → X)) : (ι → X) × (ι → X) :=
  (fun x => if col x then u.2 x else u.1 x, fun x => if col x then u.1 x else u.2 x)
omit [Fintype ι] [DecidableEq ι] [Fintype X] in
theorem trade_trade : Function.Involutive (trade (X := X) col) := fun u =>
  Prod.ext (funext fun x => by simp only [trade]; cases col x <;> simp) (funext fun x => by simp only [trade]; cases col x <;> simp)
theorem redraw [Nonempty X] (F : (ι → X) → ℝ) : 𝔼 b, F b = 𝔼 b' : ι → X, 𝔼 b : ι → X, F fun x => if col x then b x else b' x := by
  have e := expect_equiv (s := univ) (t := univ) (trade_trade (X := X) col).toPerm (f := fun u => F (trade col u).1) (g := fun u => F u.1)
    (fun _ => by simp only [mem_univ]) fun _ _ => rfl
  rw [← univ_product_univ, expect_product, expect_product] at e
  simp only [expect_const univ_nonempty] at e
  exact e.symm
include hc in
theorem read_two [Nonempty X] (f : ι → X → X → ℝ) {m : ℝ} (h₁ : ∀ k y, 𝔼 x, f k x y ^ 2 ≤ m ^ 2) (h₂ : ∀ k y, 𝔼 x, f k y x ^ 2 ≤ m ^ 2)
    (f0 : ∀ k x y, 0 ≤ f k x y) : 𝔼 b : ι → X, ∏ k, f k (b (π k)) (b (τ k)) ≤ m ^ Fintype.card ι := by
  rw [redraw col]
  refine expect_le univ_nonempty fun b' _ => ?_
  let G (x : ι) (y : X) : ℝ := if col x then f (π.symm x) y (b' (τ (π.symm x))) * f (τ.symm x) (b' (π (τ.symm x))) y else 1
  have e (b : ι → X) : ∏ k, f k (if col (π k) then b (π k) else b' (π k)) (if col (τ k) then b (τ k) else b' (τ k)) = ∏ x, G x (b x) := by
    have := split_prod π τ col hc (fun k => f k (b (π k)) (b' (τ k))) fun k => f k (b' (π k)) (b (τ k))
    simp only [Equiv.apply_symm_apply] at this
    rw [← this]
    refine prod_congr rfl fun k _ => ?_
    rw [hc k]; cases col (τ k) <;> simp
  have top := split_prod π τ col hc (fun _ => m) fun _ => m
  simp only [ite_self, prod_const, card_univ] at top
  simp only [e]
  rw [LowBits.expect_prod_pi, top]
  refine prod_le_prod₀ (fun x _ => expect_nonneg fun y _ => ?_) fun x _ => ?_
  · simp only [G]; split_ifs
    exacts [mul_nonneg (f0 ..) (f0 ..), zero_le_one]
  · simp only [G]; split_ifs
    · have a := h₁ (π.symm x) (b' (τ (π.symm x))); have b := h₂ (τ.symm x) (b' (π (τ.symm x)))
      calc _ ≤ 𝔼 y, (f (π.symm x) y (b' (τ (π.symm x))) ^ 2 + f (τ.symm x) (b' (π (τ.symm x))) y ^ 2) / 2 :=
            expect_le_expect fun y _ => by nlinarith [sq_nonneg (f (π.symm x) y (b' (τ (π.symm x))) - f (τ.symm x) (b' (π (τ.symm x))) y)]
        _ ≤ m * m := by rw [← expect_div, expect_add_distrib]; nlinarith
    · exact (expect_const univ_nonempty _).le
end Two

theorem dig_neg (x : Fq) : dig (-x) = -dig x := by
  have hx : x.val < 8380417 := ZMod.val_lt x
  rw [eq_neg_iff_add_eq_zero, dig, dig, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, ZMod.neg_val]
  have hq : q = 8380417 := rfl
  split_ifs with h
  · subst h; decide
  · have : x.val ≠ 0 := fun e => h ((ZMod.val_eq_zero x).1 e)
    generalize x.val = a at *
    rw [hq]
    have d := Nat.div_add_mod (2 ^ 15 * a + 8380417) (2 * 8380417)
    have l := Nat.mod_lt (2 ^ 15 * a + 8380417) (show 0 < 2 * 8380417 by norm_num)
    generalize (2 ^ 15 * a + 8380417) / (2 * 8380417) = c, (2 ^ 15 * a + 8380417) % (2 * 8380417) = r at d l ⊢
    have le : c ≤ 16384 := by omega
    rw [show 2 ^ 15 * (8380417 - a) + 8380417 = 2 * 8380417 - r + 2 * 8380417 * (16384 - c) by omega,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega)]
    omega
theorem cast_sum (a b : ℕ) : ((((a : ZMod (2 ^ 14)) + (b : ZMod (2 ^ 14))).val : ℕ) : ZMod 1024) = a + b := by
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
  omega
theorem step_eq (A : Mat) (n i) :
    step A n i = dig (rot (n.val : ZMod 512) (column A 0) i) + dig (rot (n.val / 512 : ℕ) (column A 1) i) := cast_sum ..
def signed (b : Bool) (x : Fq) : Fq := if b then -x else x
theorem expect_signed (b : Bool) (φ : Fq → ℝ) : 𝔼 x, φ (signed b x) = 𝔼 x, φ x := by
  cases b
  · rfl
  · exact expect_equiv (Equiv.neg Fq) (fun _ => by simp only [mem_univ]) fun _ _ => rfl
theorem dig_not (b : Bool) (x : Fq) : -dig (signed b x) = dig (signed (!b) x) := by
  cases b <;> simp [signed, dig_neg]
theorem colours : ∀ d : Fin 256, d ≠ 0 → ∃ v : Fin 8, ∀ x : Fin 256, x.val.testBit v = !(x + d).val.testBit v := by decide +kernel

variable {H : ZMod 1024 → ℝ} {p : ℕ} {μ : ℝ}
theorem one_column (H0 : ∀ D, 0 ≤ H D) (h₁ : ∀ c, 𝔼 x : Fq, H (dig x + c) ^ (2 * p) ≤ μ ^ 2)
    (h₂ : ∀ c, 𝔼 x : Fq, H (2 * dig x + c) ^ p ≤ μ) {g g' : ZMod 512} (ne : g ≠ g') (c : Fin (6 * 256) → ZMod 1024) :
    𝔼 a : Vec 6 Fq, ∏ i, H (dig (rot g' a i) - dig (rot g a i) + c i) ^ p ≤ μ ^ 1536 := by
  have form (g : ZMod 512) (a : Vec 6 Fq) (i) : rot g a i = signed (Negacyclic.flip g 6 i) (a (shiftE g 6 i)) := rot_apply g a i
  simp only [form]
  have lt := ZMod.val_lt g; have lt' := ZMod.val_lt g'
  have nev : g.val ≠ g'.val := fun e => ne (ZMod.val_injective _ e)
  by_cases same : g.val % 256 = g'.val % 256
  · have sh (i) : shiftE g 6 i = shiftE g' 6 i := by simp only [shiftE_apply, same]
    have fl (i) : Negacyclic.flip g' 6 i = !Negacyclic.flip g 6 i := by
      simp only [Negacyclic.flip, same]
      by_cases a : 256 ≤ g.val <;> by_cases b : 256 ≤ g'.val <;> first | omega | simp [a, b]
    have e (a : Vec 6 Fq) : ∏ i, H (dig (signed (Negacyclic.flip g' 6 i) (a (shiftE g' 6 i))) - dig (signed (Negacyclic.flip g 6 i) (a (shiftE g 6 i))) + c i) ^ p =
        ∏ x, H (2 * dig (signed (Negacyclic.flip g' 6 ((shiftE g' 6).symm x)) (a x)) + c ((shiftE g' 6).symm x)) ^ p := by
      refine Eq.trans (prod_congr rfl fun i _ => ?_) (Equiv.prod_comp (shiftE g' 6) _)
      rw [Equiv.symm_apply_apply, sh, sub_eq_add_neg, dig_not, ← fl, two_mul]
    simp only [e]
    rw [LowBits.expect_prod_pi fun x y => H (2 * dig (signed (Negacyclic.flip g' 6 ((shiftE g' 6).symm x)) y) + c ((shiftE g' 6).symm x)) ^ p]
    refine (prod_le_prod₀ (fun x _ => expect_nonneg fun y _ => pow_nonneg (H0 _) _) fun x _ =>
      (expect_signed _ fun y => H (2 * dig y + c ((shiftE g' 6).symm x)) ^ p).trans_le (h₂ _)).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin]
  · let h : Fin 256 := ⟨g.val % 256, Nat.mod_lt _ (by norm_num)⟩; let h' : Fin 256 := ⟨g'.val % 256, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨v, hv⟩ := colours (h' - h) (sub_ne_zero.2 fun e => same (congrArg Fin.val e).symm)
    have := read_two (m := μ) (shiftE g' 6) (shiftE g 6) (fun i => i.modNat.val.testBit v) (fun k => by
        simp only [shiftE_apply, modNat_pair]
        rw [hv, show k.modNat - h' + (h' - h) = k.modNat - h from sub_add_sub_cancel ..])
      (fun k x y => H (dig (signed (Negacyclic.flip g' 6 k) x) - dig (signed (Negacyclic.flip g 6 k) y) + c k) ^ p) (fun k y => by
        simp only [← pow_mul, mul_comm p 2, sub_eq_add_neg, add_assoc]
        exact (expect_signed _ fun x => H (dig x + (-dig (signed (Negacyclic.flip g 6 k) y) + c k)) ^ (2 * p)).trans_le (h₁ _))
      (fun k y => by
        have e (x) : dig (signed (Negacyclic.flip g' 6 k) y) - dig (signed (Negacyclic.flip g 6 k) x) + c k =
            dig (signed (!Negacyclic.flip g 6 k) x) + (dig (signed (Negacyclic.flip g' 6 k) y) + c k) := by rw [← dig_not]; ring
        simp only [← pow_mul, mul_comm p 2, e]
        exact (expect_signed _ fun x => H (dig x + (dig (signed (Negacyclic.flip g' 6 k) y) + c k)) ^ (2 * p)).trans_le (h₁ _))
      fun _ _ _ => pow_nonneg (H0 _) _
    rwa [Fintype.card_fin] at this

/-- The first two columns. -/
def columns : Mat →+ Vec 6 Fq × Vec 6 Fq := .mk' (fun A => (column A 0, column A 1)) fun _ _ => rfl
theorem columns_onto (w : Vec 6 Fq × Vec 6 Fq) : ∃ A, columns A = w :=
  ⟨fun a j k => ![w.1, w.2, 0, 0, 0] j (finProdFinEquiv (a, k)),
    Prod.ext (funext fun x => congrArg w.1 (pair_div_mod x)) (funext fun x => congrArg w.2 (pair_div_mod x))⟩

theorem moment : Moment := fun H p μ H0 _ h₁ h₂ n n' ne => by
  let g₀ : ZMod 512 := n.val; let g₀' : ZMod 512 := n'.val; let g₁ : ZMod 512 := (n.val / 512 : ℕ); let g₁' : ZMod 512 := (n'.val / 512 : ℕ)
  let Φ (w : Vec 6 Fq × Vec 6 Fq) : ℝ :=
    ∏ i, H (dig (rot g₀' w.1 i) + dig (rot g₁' w.2 i) - (dig (rot g₀ w.1 i) + dig (rot g₁ w.2 i))) ^ p
  have e (A : Mat) : (∏ i, H (step A n' i - step A n i)) ^ p = Φ (columns A) := by
    rw [← prod_pow]; simp only [step_eq]; rfl
  simp only [e]
  rw [LowBits.expect_onto columns columns_onto Φ, ← univ_product_univ, expect_product]
  by_cases second : g₁ = g₁'
  · have first : g₀ ≠ g₀' := fun e₀ => ne (Fin.ext (by
      have a := (ZMod.natCast_eq_natCast_iff' ..).1 e₀; have b := (ZMod.natCast_eq_natCast_iff' ..).1 second
      have := n.2; have := n'.2; omega))
    rw [expect_comm]
    refine expect_le univ_nonempty fun v _ => le_trans (le_of_eq ?_)
      (one_column H0 h₁ h₂ first fun i => dig (rot g₁' v i) - dig (rot g₁ v i))
    exact expect_congr rfl fun u _ => prod_congr rfl fun i _ => by rw [add_sub_add_comm]
  · refine expect_le univ_nonempty fun u _ => le_trans (le_of_eq ?_)
      (one_column H0 h₁ h₂ second fun i => dig (rot g₀' u i) - dig (rot g₀ u i))
    exact expect_congr rfl fun v _ => prod_congr rfl fun i _ => by rw [add_sub_add_comm, add_comm]
end MoulinMajority.Live.Hints
