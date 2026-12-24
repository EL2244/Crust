import Packed.Main
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Witnesses and controls for truth and privacy

*Distance is attained.* Over the field with 5 elements, at the columns 1, 2 and 3, the words
`X - 1` and `0`, of degree below 2, differ on exactly `3 + 1 - 2 = 2` columns. The bound for words that
are zero at the secret points is attained as well (`subcodeAttained`), and at the transform's sizes of proofs/nunatak-ot.md it is
`16,039` (`subcodeAtCrate`).

*Privacy needs at most `P` columns.* Over the field with 2 elements, with one secret point, one
column and rows of degree below `1 + 0` (so `P = 0`), showing the one column shows the secret: the
rows with secret 0 that show 0 there number 1, and those with secret 1 number 0. Over the field
with 5 elements, with the secret point 0, columns 1 and 2 and rows of degree below `1 + 1` (so
`P = 1`), showing both columns shows the secret as well: the values 1 and 2 come from one row with
secret 0 and from none with secret 1.

*Hiding row by row is not privacy of the opened sum.* With one secret point 0 (`K = 1`), `P = 2`,
one shown column `p` and the cheater's row `V = X^2 + z₂ X` (secret 0), a mask `A + Z f` with one free
row `f` of degree below 2 under `Z = X^3 + z₂ X^2 + z₁ X`, which vanishes at the secret point (and, for
`X^3 - X`, at 1 and -1), lets the opened sum and the shown values of `U` and `f` fix the honest secret
`U(0)`, over any field, although `U`, `A` and `f` are each shown at fewer columns than they have
coefficients (`oneFreeRowShows`). With the mask of proofs/nunatak-ot.md at the same shape, `A + X (R₁ + X R₂)`, two
honest rows with secrets 0 and 1 give the same view (`twoFreeRowsHide`).

*The mask pair needs `x` outside `GF(2)`.* For such an `x` in `GF(2^17)` the powers `1, x, …, x^16` are
independent over `GF(2)` (`powersIndependent`); with `x = 1` a sum `∑ x^i b_i` of bits is a bit
(`oneGivesBits`).

*The tests are read over an extension.* The columns, the secret points and `Z` lift along a map of
fields (`liftPacking`), and such a map leads from `GF(2^17)` to its extension of degree 9
(`realExtension`).

*The bit test needs a mask of its own.* A uniform mask word, as the proximity test uses, makes the
shown word zero at the secret point as often when the secret is a bit as when it is not
(`wordMaskEmptiesBitTest`).

*The check needs both flags.* At the sizes of the example in that file a false claimed word can agree with the committed
symbols on every column (`ownCheck`), and under weights that cancel the errors the true proximity row
flags no column either (`weightsCancel`).
-/

namespace Packed.Witness

open Packed Polynomial Finset

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The columns 1, 2 and 3 over the field with 5 elements. -/
def cols3 : Columns (ZMod 5) 3 where
  pt := fun i => ((i.val + 1 : ℕ) : ZMod 5)
  pt_inj := by decide

theorem distanceAttained : (diff cols3 (X - 1) 0).card = 3 + 1 - 2 := by
  have h : diff cols3 (X - 1) 0 = univ.filter fun i : Fin 3 => cols3.pt i - 1 ≠ 0 := by
    simp [diff]
  rw [h]
  decide

/-- One secret point 0 and one column 1 over the field with 2 elements. -/
def tiny : Packing (ZMod 2) 1 1 0 where
  pt := fun _ => 1
  pt_inj := by decide
  sec := fun _ => 0
  sec_inj := by decide
  apart := by decide

theorem rowOf_one (c : Fin 1 → ZMod 2) (z : ZMod 2) : (rowOf c).eval z = c 0 := by
  simp [rowOf]

theorem tooManyColumnsShow :
    (univ.filter fun c : Fin (1 + 0) → ZMod 2 =>
        tiny.secrets c = (fun _ => 0) ∧ tiny.shown {0} c = fun _ => 0).card = 1 ∧
      (univ.filter fun c : Fin (1 + 0) → ZMod 2 =>
        tiny.secrets c = (fun _ => 1) ∧ tiny.shown {0} c = fun _ => 0).card = 0 := by
  have hs : ∀ c : Fin 1 → ZMod 2, tiny.secrets c = fun _ => c 0 := fun c => by
    funext i
    simp [Packing.secrets, rowOf_one]
  have hw : ∀ c : Fin 1 → ZMod 2, tiny.shown {0} c = fun _ => c 0 := fun c => by
    funext j
    fin_cases j
    simp [Packing.shown, Columns.values, rowOf_one]
  simp only [hs, hw]
  decide

/-- The secret point 0 and the columns 1 and 2 over the field with 5 elements. -/
def small : Packing (ZMod 5) 1 2 1 where
  pt := fun j => ((j.val + 1 : ℕ) : ZMod 5)
  pt_inj := by decide
  sec := fun _ => 0
  sec_inj := by decide
  apart := by decide

theorem rowOf_two (c : Fin 2 → ZMod 5) (z : ZMod 5) : (rowOf c).eval z = c 0 + c 1 * z := by
  simp [rowOf, Fin.sum_univ_two]

theorem twoColumnsShow :
    (univ.filter fun c : Fin (1 + 1) → ZMod 5 =>
        small.secrets c = (fun _ => 0) ∧ small.shown univ c = ![1, 2]).card = 1 ∧
      (univ.filter fun c : Fin (1 + 1) → ZMod 5 =>
        small.secrets c = (fun _ => 1) ∧ small.shown univ c = ![1, 2]).card = 0 := by
  have hs : ∀ c : Fin 2 → ZMod 5, small.secrets c = fun _ => c 0 := fun c => by
    funext i
    simp [Packing.secrets, rowOf_two, small]
  have hw : ∀ c : Fin 2 → ZMod 5, small.shown univ c = ![c 0 + c 1, c 0 + c 1 * 2] := fun c => by
    funext j
    fin_cases j <;> simp [Packing.shown, Columns.values, rowOf_two, small]; norm_num
  simp only [hs, hw]
  decide

/-- The field with `2^17` elements holds `K` secret points and `M` columns, all distinct, when
`K + M ≤ 2^17`. -/
theorem packingOfCard (K M P : ℕ) (h : K + M ≤ 2 ^ 17) :
    Nonempty (Packing (GaloisField 2 17) K M P) := by
  have : Fintype (GaloisField 2 17) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 17) = 2 ^ 17 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 17 (by norm_num)
  have : Nonempty ((Fin K ⊕ Fin M) ↪ GaloisField 2 17) :=
    Function.Embedding.nonempty_of_card_le (by rw [hc]; simpa using h)
  obtain ⟨e⟩ := this
  refine ⟨⟨⟨fun j => e (.inr j), ?_⟩, fun i => e (.inl i), ?_, ?_⟩⟩
  · intro a b h
    exact Sum.inr_injective (e.injective h)
  · intro a b h
    exact Sum.inl_injective (e.injective h)
  · intro i j h
    exact Sum.inl_ne_inr (e.injective h)

/-- The premises can be met at the field and sizes of the example in proofs/nunatak-ot.md: 10,311 secret points and 25,000 columns,
all distinct, in the field with `2^17` elements, with `P = 1,108`. -/
theorem realPacking : Nonempty (Packing (GaloisField 2 17) 10311 25000 1108) :=
  packingOfCard 10311 25000 1108 (by norm_num)

/-- The control on what the check compares: at the sizes of the example in proofs/nunatak-ot.md a cheater may commit symbols that
leave the zero row on exactly `D = 2,164` columns, so that no other row of degree below `11,419` lies
within `D` columns of them; a false claimed word of degree below `22,837` that is wrong at every
secret point then agrees with these symbols on every column, and passes its own check for every set
of columns. Only the proximity test can catch it, by flagging the columns where the symbols leave
their decoded row (`TrueFlags`); this is why `FlaggedTruth` counts those columns beside the flags of the
claim's own check. -/
theorem ownCheck (F : Type) [Field F] [DecidableEq F] (Pk : Packing F 10311 25000 1108) :
    ∃ (g : F[X]) (w : Fin 25000 → F), g.degree < (22837 : ℕ) ∧ (∀ k, g.eval (Pk.sec k) ≠ 0) ∧
      (univ.filter fun i => w i ≠ 0).card = 2164 ∧
      (∀ r : F[X], r.degree < (11419 : ℕ) →
        (univ.filter fun i => r.eval (Pk.pt i) ≠ w i).card ≤ 2164 → r = 0) ∧
      ∀ J : Finset (Fin 25000), ∀ i ∈ J, g.eval (Pk.pt i) = w i := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25000))) (n := 22836) (by simp)
  let g : F[X] := ∏ i ∈ S, (X - C (Pk.pt i))
  have hdeg : g.degree = (22836 : ℕ) := by
    simp only [g]
    rw [degree_prod]
    simp [degree_X_sub_C, hS]
  have hw : (univ.filter fun i => g.eval (Pk.pt i) ≠ 0) = Sᶜ := by
    ext i
    simp only [g, eval_prod, eval_sub, eval_X, eval_C, mem_filter, mem_univ, true_and, mem_compl,
      prod_ne_zero_iff]
    constructor
    · intro h hi; exact h i hi (sub_self _)
    · intro h j hj e; exact h (by rw [Pk.pt_inj (sub_eq_zero.mp e)]; exact hj)
  have hcard : (univ.filter fun i => g.eval (Pk.pt i) ≠ 0).card = 2164 := by
    rw [hw, card_compl, hS]; simp
  refine ⟨g, fun i => g.eval (Pk.pt i), ?_, ?_, hcard, ?_, fun _ _ _ => rfl⟩
  · rw [hdeg]; exact_mod_cast (by norm_num : 22836 < 22837)
  · intro k
    simp only [g, eval_prod, eval_sub, eval_X, eval_C, prod_ne_zero_iff]
    intro j _ e
    exact Pk.apart k j (sub_eq_zero.mp e)
  · intro r hr hnear
    by_contra hne
    have hd := Main.distance F 25000 Pk.toColumns 11419 r 0 hr
      (by rw [degree_zero]; exact WithBot.bot_lt_coe _) hne
    have hsub : diff Pk.toColumns r 0 ⊆ (univ.filter fun i => r.eval (Pk.pt i) ≠ g.eval (Pk.pt i)) ∪
        (univ.filter fun i => g.eval (Pk.pt i) ≠ 0) := by
      intro i hi
      simp only [diff, mem_filter, mem_univ, true_and, eval_zero] at hi
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases e : r.eval (Pk.pt i) = g.eval (Pk.pt i)
      · right; rw [← e]; exact hi
      · left; exact e
    have := (card_le_card hsub).trans (card_union_le _ _)
    beta_reduce at hnear
    omega

/-- **Weights can cancel the errors.** At the sizes of the example in proofs/nunatak-ot.md a cheater commits two rows whose symbols
are `w` and `-w`, for the symbols `w` of `ownCheck`, and the mask row 0 with no error. Both rows decode to
the zero row, with `D = 2,164` bad columns. Under the weights `(1, 1)` the true proximity row flags no
column, and a false claim about the first row, wrong at every secret point, passes its own check on
every column. So the bad columns that `FlaggedTruth` counts are not always flagged, and `TrueFlags`
needs its exception. -/
theorem weightsCancel (F : Type) [Field F] [DecidableEq F] (Pk : Packing F 10311 25000 1108) :
    ∃ (δ : Decoded F 25000 2) (g : F[X]), δ.toColumns = Pk.toColumns ∧
      δ.maskRow = 0 ∧ δ.maskSym = 0 ∧ δ.sym 1 = -δ.sym 0 ∧ (∀ i, δ.row i = 0) ∧
      (∀ i, ∀ r : F[X], r.degree < (11419 : ℕ) →
        (univ.filter fun j => r.eval (Pk.pt j) ≠ δ.sym i j).card ≤ 2164 → r = 0) ∧
      δ.bad.card = 2164 ∧ δ.flags ![1, 1] = ∅ ∧
      g.degree < (22837 : ℕ) ∧ (∀ k, g.eval (Pk.sec k) ≠ 0) ∧ ∀ j, g.eval (Pk.pt j) = δ.sym 0 j := by
  obtain ⟨g, w, hd, hs, hc, hdec, hall⟩ := ownCheck F Pk
  refine ⟨⟨Pk.toColumns, ![w, -w], fun _ => 0, 0, 0⟩, g, rfl, rfl, rfl, rfl, fun _ => rfl,
    ?_, ?_, ?_, hd, hs, fun j => hall {j} j (mem_singleton_self j)⟩
  · intro i r hr hnear
    fin_cases i
    · exact hdec r hr hnear
    · have := hdec (-r) (by rwa [degree_neg]) (by simpa [neg_eq_iff_eq_neg] using hnear)
      exact neg_eq_zero.1 this
  · have hb : Decoded.bad (⟨Pk.toColumns, ![w, -w], fun _ => 0, 0, 0⟩ : Decoded F 25000 2)
        = univ.filter fun j => w j ≠ 0 := by
      ext j
      simp [Decoded.bad, Fin.exists_fin_two]
    rw [hb, hc]
  · ext j
    simp [Decoded.flags]

/-- **The distance of the words that are zero at the secret points is attained.** For
`d = K + m + 1` with `m ≤ M`, some nonzero word of degree below `d` that is zero at the secret points is
nonzero on exactly `M + 1 - d + K` columns. -/
theorem subcodeAttained (F : Type) [Field F] [DecidableEq F] (K M P m : ℕ) (hm : m ≤ M)
    (Pk : Packing F K M P) :
    ∃ g : F[X], g.degree < (K + m + 1 : ℕ) ∧ g ≠ 0 ∧ (∀ k, g.eval (Pk.sec k) = 0) ∧
      (diff Pk.toColumns g 0).card + (K + m + 1) = M + 1 + K := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin M))) (n := m) (by simpa using hm)
  let q : F[X] := ∏ i ∈ S, (X - C (Pk.pt i))
  have hq : q.degree = (m : ℕ) := by
    simp only [q]
    rw [degree_prod]
    simp [degree_X_sub_C, hS]
  have hz : Pk.zero.degree = (K : ℕ) := by
    rw [degree_eq_natDegree Pk.zero_monic.ne_zero, Pk.zero_natDegree]
  have hd : (Pk.zero * q).degree = (K + m : ℕ) := by
    rw [degree_mul, hq, hz]
    norm_cast
  refine ⟨Pk.zero * q, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact_mod_cast (by omega : K + m < K + m + 1)
  · intro h
    rw [h, degree_zero] at hd
    exact WithBot.bot_ne_coe hd
  · intro k
    rw [eval_mul, Pk.zero_eval_sec, zero_mul]
  · have : diff Pk.toColumns (Pk.zero * q) 0 = Sᶜ := by
      ext i
      simp only [diff, mem_filter, mem_univ, true_and, eval_zero, eval_mul, mul_ne_zero_iff,
        mem_compl]
      simp only [q, eval_prod, eval_sub, eval_X, eval_C, prod_ne_zero_iff]
      constructor
      · intro h hi
        exact h.2 i hi (sub_self _)
      · intro h
        exact ⟨Pk.zero_eval_pt i, fun j hj e => h (by rw [Pk.pt_inj (sub_eq_zero.mp e)]; exact hj)⟩
    rw [this, card_compl, hS, Fintype.card_fin]
    omega

open Classical in
/-- **At the transform's sizes of proofs/nunatak-ot.md that distance is `16,039`.** The field with `2^17` elements holds
7,845 secret points and 24,576 columns, and a nonzero word of degree below `2(K + P) - 1 = 16,383`
that is zero at the secret points and nonzero on exactly `16,039` columns. -/
theorem subcodeAtCrate : ∃ (Pk : Packing (GaloisField 2 17) 7845 24576 (219 + 128))
    (g : (GaloisField 2 17)[X]), g.degree < (2 * (7845 + (219 + 128)) - 1 : ℕ) ∧ g ≠ 0 ∧
      (∀ k, g.eval (Pk.sec k) = 0) ∧ (diff Pk.toColumns g 0).card = 16039 := by
  obtain ⟨Pk⟩ := packingOfCard 7845 24576 (219 + 128) (by norm_num)
  obtain ⟨g, hd, hne, hs, hc⟩ := subcodeAttained _ 7845 24576 (219 + 128) 8537 (by norm_num) Pk
  exact ⟨Pk, g, hd, hne, hs, by omega⟩

/-- **The powers in the mask pair are independent.** For `x` in `GF(2^17)` outside `GF(2)`, the powers
`1, x, …, x^16` are independent over `GF(2)`: the degree of `x` divides the prime 17 and is not 1. -/
theorem powersIndependent (x : GaloisField 2 17) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    LinearIndependent (ZMod 2) fun i : Fin 17 => x ^ (i : ℕ) := by
  have hx : x ∉ (algebraMap (ZMod 2) (GaloisField 2 17)).range := by
    rintro ⟨a, rfl⟩
    fin_cases a
    · exact h0 (map_zero _)
    · exact h1 (map_one _)
  have hint : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral x
  have hdvd : (minpoly (ZMod 2) x).natDegree ∣ 17 := by
    have := minpoly.degree_dvd hint
    rwa [GaloisField.finrank 2 (by norm_num)] at this
  have hne : (minpoly (ZMod 2) x).natDegree ≠ 1 := fun h => hx (minpoly.natDegree_eq_one_iff.mp h)
  have h17 : (minpoly (ZMod 2) x).natDegree = 17 :=
    ((Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hdvd).resolve_left hne
  have := linearIndependent_pow (K := ZMod 2) x
  rwa [h17] at this

/-- **The control: `x = 1` gives bits alone.** With `x = 1`, a sum `∑ x^i b_i` over 17 bits is 0 or 1, so
the secrets of `R₀` would mask one bit of each secret of `O` and no more. -/
theorem oneGivesBits (b : Fin 17 → GaloisField 2 17) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∑ i : Fin 17, (1 : GaloisField 2 17) ^ (i : ℕ) * b i = 0 ∨
      ∑ i : Fin 17, (1 : GaloisField 2 17) ^ (i : ℕ) * b i = 1 := by
  simp only [one_pow, one_mul]
  have hsq : (∑ i : Fin 17, b i) ^ 2 = ∑ i : Fin 17, b i := by
    rw [sum_pow_char 2]
    exact sum_congr rfl fun i _ => by rcases hb i with h | h <;> simp [h]
  have : (∑ i : Fin 17, b i) * (∑ i : Fin 17, b i - 1) = 0 := by linear_combination hsq
  exact (mul_eq_zero.1 this).imp id sub_eq_zero.1

/-- **A packing lifts along a map of fields.** The images of the columns and of the secret points are
again all distinct, `Z` maps to `Z`, and a row keeps its degree while its values map to the values of
its image. So the claims on the tests of step 8 apply over the field of the weights. -/
theorem liftPacking {F E : Type} [Field F] [Field E] (f : F →+* E) {K M P : ℕ}
    (Pk : Packing F K M P) :
    ∃ Pk' : Packing E K M P, (∀ j, Pk'.pt j = f (Pk.pt j)) ∧ (∀ k, Pk'.sec k = f (Pk.sec k)) ∧
      Pk'.zero = Pk.zero.map f ∧
      ∀ r : F[X], (r.map f).degree = r.degree ∧
        (∀ j, (r.map f).eval (Pk'.pt j) = f (r.eval (Pk.pt j))) ∧
        ∀ k, (r.map f).eval (Pk'.sec k) = f (r.eval (Pk.sec k)) := by
  refine ⟨⟨⟨fun j => f (Pk.pt j), fun _ _ h => Pk.pt_inj (f.injective h)⟩, fun k => f (Pk.sec k),
    fun _ _ h => Pk.sec_inj (f.injective h), fun i j h => Pk.apart i j (f.injective h)⟩,
    fun _ => rfl, fun _ => rfl, ?_, fun r => ⟨degree_map r f, fun j => ?_, fun k => ?_⟩⟩
  · simp [Packing.zero, Polynomial.map_prod]
  · exact eval_map_apply f _
  · exact eval_map_apply f _

/-- There is a map of fields from `GF(2^17)` to `GF(2^153)`, its extension of degree 9. -/
theorem realExtension : Nonempty (GaloisField 2 17 →+* GaloisField 2 (17 * 9)) := by
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 17)
    (L := GaloisField 2 (17 * 9)) (by
      rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]
      exact Dvd.intro 9 rfl)
  exact ⟨f.toRingHom⟩

/-- Rows of degree below 2 are `u₀ + u₁ X`. -/
theorem rowOf_pair {F : Type} [Field F] (u : Fin 2 → F) : rowOf u = C (u 0) + C (u 1) * X := by
  simp [rowOf, Fin.sum_univ_two]

/-- Rows of degree below 3 are `u₀ + u₁ X + u₂ X^2`. -/
theorem rowOf_three {F : Type} [Field F] (u : Fin 3 → F) :
    rowOf u = C (u 0) + C (u 1) * X + C (u 2) * X ^ 2 := by
  simp [rowOf, Fin.sum_univ_three]

/-- What a cheater sees of one product under the one-free-row mask, with `K = 1`, `P = 2` and one
shown column `p`: the honest row `U = u₀ + u₁ X + u₂ X^2` has the secret `U(0) = u₀`;
`Z = X^3 + z₂ X^2 + z₁ X` has degree `K + P = 3` and vanishes at the secret point (`X^3 - X` also at 1
and -1); the cheater's row is `V = X^2 + z₂ X`, a row with secret 0; the mask is `A + Z f` with a row
`A` and a free row `f` of degree below `K + P - 1 = 2`, so that the mask has degree below
`2(K + P) - 1 = 5`. The view is the opened sum `O = U V + A + Z f` and the values of `U`, `A` and `f` at
`p`. -/
noncomputable def oneRowView {F : Type} [Field F] (z₁ z₂ p : F) (u a : Fin 3 → F) (f : Fin 2 → F) :
    F[X] × F × F × F :=
  (rowOf u * (X ^ 2 + C z₂ * X) + (rowOf a + (X ^ 3 + C z₂ * X ^ 2 + C z₁ * X) * rowOf f),
    (rowOf u).eval p, (rowOf a).eval p, (rowOf f).eval p)

/-- **The one-free-row mask shows the secret.** Over any field, two honest choices that give the same
view have the same secret. Each row is shown at fewer columns than it has coefficients: `U` and `A`
at one of three, `f` at one of two. But the opened sum's coefficients of `X^4` and `X^3` are
`u₂ + f₁` and `u₁ + f₀ + z₂ (u₂ + f₁)`, and with the shown `f(p) = f₀ + p f₁` and
`U(p) = u₀ + p u₁ + p^2 u₂` they give `u₀`. -/
theorem oneFreeRowShows {F : Type} [Field F] (z₁ z₂ p : F) (u a u' a' : Fin 3 → F)
    (f f' : Fin 2 → F) (h : oneRowView z₁ z₂ p u a f = oneRowView z₁ z₂ p u' a' f') :
    u 0 = u' 0 := by
  simp only [oneRowView, Prod.mk.injEq] at h
  obtain ⟨hO, hU, -, hf⟩ := h
  have hn : ∀ (u a : Fin 3 → F) (f : Fin 2 → F),
      rowOf u * (X ^ 2 + C z₂ * X) + (rowOf a + (X ^ 3 + C z₂ * X ^ 2 + C z₁ * X) * rowOf f)
        = C (a 0) + C (a 1 + u 0 * z₂ + z₁ * f 0) * X
          + C (a 2 + u 0 + u 1 * z₂ + z₂ * f 0 + z₁ * f 1) * X ^ 2
          + C (u 1 + u 2 * z₂ + f 0 + z₂ * f 1) * X ^ 3 + C (u 2 + f 1) * X ^ 4 := by
    intro u a f
    rw [rowOf_three, rowOf_three, rowOf_pair]
    simp only [map_add, map_mul]
    ring
  rw [hn, hn] at hO
  have h4 : u 2 + f 1 = u' 2 + f' 1 := by
    have := congrArg (fun q => q.coeff 4) hO
    simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] at this
    norm_num at this
    exact this
  have h3 : u 1 + u 2 * z₂ + f 0 + z₂ * f 1 = u' 1 + u' 2 * z₂ + f' 0 + z₂ * f' 1 := by
    have := congrArg (fun q => q.coeff 3) hO
    simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] at this
    norm_num at this
    exact this
  rw [rowOf_three, rowOf_three] at hU
  rw [rowOf_pair, rowOf_pair] at hf
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow] at hU hf
  linear_combination hU - p * h3 + (p * z₂ - p ^ 2) * h4 + p * hf

/-- What a cheater sees under the mask of proofs/nunatak-ot.md at the same shape: `Z = X` vanishes at the secret point
alone, `X^(P-1) = X`, and the mask is `A + X (R₁ + X R₂)`; the cheater's row is `V = X^2` (the case
`z₂ = 0`, as for `X^3 - X`); the view is the opened sum and the values of `U`, `A`, `R₁` and `R₂` at
column 1. -/
noncomputable def twoRowView {F : Type} [Field F] (u a r₁ r₂ : Fin 3 → F) :
    F[X] × F × F × F × F :=
  (rowOf u * X ^ 2 + (rowOf a + X * (rowOf r₁ + X * rowOf r₂)), (rowOf u).eval 1,
    (rowOf a).eval 1, (rowOf r₁).eval 1, (rowOf r₂).eval 1)

/-- **The control: the mask of proofs/nunatak-ot.md does not show it.** Over any field, the honest row `0` (secret 0)
with zero masks and the honest row `1 - X` (secret 1) with `R₂ = X - 1` give the same view. -/
theorem twoFreeRowsHide {F : Type} [Field F] : ∃ u a r₁ r₂ u' a' r₁' r₂' : Fin 3 → F, u 0 = 0 ∧
    u' 0 = 1 ∧ twoRowView u a r₁ r₂ = twoRowView u' a' r₁' r₂' := by
  refine ⟨0, 0, 0, 0, ![1, -1, 0], 0, 0, ![-1, 1, 0], rfl, rfl, ?_⟩
  simp only [twoRowView, rowOf_three]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp only [Pi.zero_apply, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_neg, map_one]
    ring
  all_goals simp

/-- **The proximity test's mask would empty the bit test.** Take the field with 5 elements, the secret
point 0, `K = P = 1` and one row with the weight 1. The bit test's row `T` is 0 for the constant row 1,
whose secret is a bit, and 1 for the constant row 3, whose secret is not. A mask word `ρ` of the row
code, of degree below `K + P = 2` as in the proximity test, makes the shown word `T + ρ` zero at the
secret point for 5 of the 25 masks in both cases. A mask word of the product code, of degree below
`2(K + P) - 1 = 3`, does so for 25 of the 125 masks in both cases. Under either mask the bit test would
check nothing. `BitMask` keeps the value at the secret point instead. -/
theorem wordMaskEmptiesBitTest :
    bitTestRow ![(C 1 : (ZMod 5)[X])] ![1] = 0 ∧ bitTestRow ![(C 3 : (ZMod 5)[X])] ![1] = 1 ∧
      (univ.filter fun c : Fin 2 → ZMod 5 => (0 + rowOf c).eval 0 = 0).card = 5 ∧
      (univ.filter fun c : Fin 2 → ZMod 5 => (1 + rowOf c).eval 0 = 0).card = 5 ∧
      (univ.filter fun c : Fin 3 → ZMod 5 => (0 + rowOf c).eval 0 = 0).card = 25 ∧
      (univ.filter fun c : Fin 3 → ZMod 5 => (1 + rowOf c).eval 0 = 0).card = 25 := by
  have h2 : ∀ c : Fin 2 → ZMod 5, (rowOf c).eval 0 = c 0 := fun c => by
    rw [rowOf_pair]
    simp
  have h3 : ∀ c : Fin 3 → ZMod 5, (rowOf c).eval 0 = c 0 := fun c => by
    rw [rowOf_three]
    simp
  refine ⟨by simp [bitTestRow], ?_, ?_⟩
  · have h : (3 : ZMod 5) ^ 2 - 3 = 1 := by decide
    simp only [bitTestRow, Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul]
    rw [← C_pow, ← C_sub, h, map_one]
  · simp only [eval_add, h2, h3, eval_one, zero_add]
    decide

end Packed.Witness
