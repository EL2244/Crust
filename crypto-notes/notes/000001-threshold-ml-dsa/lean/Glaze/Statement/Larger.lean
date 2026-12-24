import RimeWider.Statement

/-! # Glaze with more signers: the rests of a larger set

Glaze's key is a sum of *pieces* `s_U`, one for each set `U` of `T - 1` of the `N` parties, held by the parties outside
`U`. A signer set `S` may have any size `T'` from `T` to `N`. Party `i` of `S` answers with its share
`Σ_{U ∌ i} s_U / |S \ U|`, and runs the test on its *rest*: the share less a public function of the estimates. Let `U*`
be a set of `T - 1` parties that holds the corrupt ones, and `H = S \ U*`. The lemma: the rests of `H` sum to the
hidden piece `s_{U*}` plus a value `o_S` that reads only the other pieces and the estimates, and a member of `U*` holds
each of the other pieces.

**Model.** Pieces, shares and rests lie in any module over a field `K` in which the numbers `1, …, N - T + 1` are not
zero. The rationals and the reals give the rests that the test reads. The integers modulo `q`, or modulo the prime
`1,048,583` of the cheaper responses, give the shares inside a masked response. What a rest subtracts is any function
`cut i e` of the party and of the list `e` of estimates, so the weighted sums over a party's groups and no subtraction at
all (the shares themselves) are cases. The estimates are a free argument. That they are noisy sums of pieces, and what
they show of `s_{U*}`, is `RimeWider.GroupPosterior`, which names no signer set. Its pieces are integers, and they enter here
through their images in `K`; no claim ties the rational rest that the test reads to the share modulo `q` of the same key.
A rounding of the whole rest after the subtraction, the key check of each size and the theorem for all sizes are outside
this file. -/
noncomputable section
namespace Glaze
open Finset RimeWider

variable {N T : ℕ} {M E : Type} [AddCommGroup M]

/-- The even split among the signers of `S`: each signer outside `U` takes `s_U / |S \ U|`. -/
def evenPart (K : Type) [Field K] [Module K M] (S : Finset (Fin N)) : PieceSet N T → M → Fin N → M :=
  fun U x _ => ((S \ U.1).card : K)⁻¹ • x

/-- `o_S`, from the pieces other than that of `C` and the estimates `e`: each other piece `s_U` with the weight
`|H \ U| / |S \ U|` for `H = S \ C`, less what the rests of `H` subtract. -/
def offset (K : Type) [Field K] [Module K M] (S : Finset (Fin N)) (C : PieceSet N T) (cut : Fin N → E → M)
    (other : {U : PieceSet N T // U ≠ C} → M) (e : E) : M :=
  ∑ U : {U : PieceSet N T // U ≠ C}, ((((S \ C.1) \ U.1.1).card : K) / ((S \ U.1.1).card : K)) • other U -
    ∑ i ∈ S \ C.1, cut i e

/-- **Rests of a larger set.** Let `S` have at least `T ≥ 1` signers, and let `C` be the set `U*` of `T - 1` parties.
1. The even split is a split: the parts of each piece over its holders in `S` sum to the piece.
2. The rests of `H = S \ C` sum to the piece of `C` plus `offset`, which reads the other pieces and the estimates alone.
3. A member of `C` holds each other piece.
4. `H` has from `|S| - T + 1` to `N - T + 1` members, and at most `T - 1` signers are cheaters. -/
def LargerRests : Prop := ∀ (N T : ℕ) (K M E : Type) [Field K] [AddCommGroup M] [Module K M] (S : Finset (Fin N))
  (C : PieceSet N T) (cut : Fin N → E → M), 1 ≤ T → T ≤ S.card → (∀ d : ℕ, 1 ≤ d → d ≤ N - T + 1 → (d : K) ≠ 0) →
  Splits S (evenPart (T := T) (M := M) K S) ∧
  (∀ (s : PieceSet N T → M) (e : E),
    ∑ i ∈ S \ C.1, rest (evenPart K S) cut s e i = s C + offset K S C cut (fun U => s U.1) e) ∧
  (∀ U : PieceSet N T, U ≠ C → ∃ c ∈ C.1, c ∉ U.1) ∧
  S.card - T + 1 ≤ (S \ C.1).card ∧ (S \ C.1).card ≤ N - T + 1 ∧ (S ∩ C.1).card ≤ T - 1

end Glaze
