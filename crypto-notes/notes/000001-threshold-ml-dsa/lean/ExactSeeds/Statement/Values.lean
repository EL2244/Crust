import LowerBounds.Exact.Statement
/-! # The standard's tests on seeds: values, slots and the tests after the message

The signer runs the tests of FIPS 204 in secret. Both norm tests have one shape. The range of a coefficient is laid on a
circle by joining its ends at a *cut*, and `a` is the signed distance from the cut. With the shift `e`, a coefficient of
`c s₂` or `c s₁`, the test fails exactly if `|a + e| ≤ 196`, or at the lone point below. A value far from the cut passes for every shift. The few near
values are sorted ahead into secret slots, and a slot tests `a + e` modulo the prime `p = 1021`, on a *zone* of exactly `p`
distances. After both tests the low part opens under a mask, the *gate*, and the hints are counted in public, with the
mask opened where a hint is in doubt.

This file holds these tests on values, and the claims that they are the standard's tests. -/
noncomputable section
namespace ExactSeeds
open Classical Finset Common
open scoped BigOperators

/-- `G = 2 γ₂`. -/
abbrev G : ℤ := 523776
/-- The integers modulo `p = 1021`. -/
abbrev Fp := ZMod 1021
/-- A challenge, or any polynomial that a false reply puts in its place. -/
abbrev Chal := Fin 256 → ℤ

/-! ## One coefficient -/

/-- `x = (q - 1)/2 - 16 w`, read in `[-1, q - 2]`. The *lone point* `x = q - 1` is read as `-1`. -/
def both (w : Fq) : ℤ :=
  let x : ℤ := ((4190208 : Fq) - 16 * w).val
  if x = q - 1 then -1 else x
/-- The high bits that the circuit gives: the standard's, but 15 at the lone point, where the standard has 0. -/
def top (w : Fq) : ZMod 16 := both w
/-- `κ = γ₂ - LowBits(w)`, but `-1` at the lone point. -/
def kappa (w : Fq) : ℤ := both w / 16
/-- The distance of the low part from the cut: `κ` or `κ - G`. -/
def distW (w : Fq) : ℤ := if kappa w < G / 2 then kappa w else kappa w - G
/-- The distance of a coefficient of the nonce from the cut: `y + γ₁` or `y - γ₁`. -/
def distY (y : ℤ) : ℤ := if y ≤ 0 then y + 524288 else y - 524288
/-- A value is far from the cut, or near it: in the zone (`live`), at the lone point, or at one of the three lowest
distances (`edge`). -/
inductive Kind | far | live | lone | edge
  deriving DecidableEq, Inhabited
instance : Fintype Kind := ⟨{.far, .live, .lone, .edge}, fun x => by cases x <;> simp⟩
/-- Near distances of the low part lie in `[-512, 511]`, and the zone is `[-509, 511]`. -/
def kindW (w : Fq) : Kind :=
  if both w = -1 then .lone else if -509 ≤ distW w ∧ distW w ≤ 511 then .live
  else if -512 ≤ distW w ∧ distW w ≤ -510 then .edge else .far
/-- Near distances of the nonce lie in `[-511, 512]`, and the zone is `[-508, 512]`. -/
def kindY (y : ℤ) : Kind :=
  if -508 ≤ distY y ∧ distY y ≤ 512 then .live else if -511 ≤ distY y ∧ distY y ≤ -509 then .edge else .far
/-- What a place can leak under the shift `e`: its kind, and `a + e` modulo `p` if it is live. -/
def leakAt (k : Kind) (a e : ℤ) : Kind × Fp := (k, if k = .live then ((a + e : ℤ) : Fp) else 0)
/-- The table that a slot reads: `(x + 196) mod p < 393`. -/
def Table (x : Fp) : Prop := (x + 196).val < 393
/-- The slot of this place gets the mark 1: it holds the lone point, or it is live and the table refuses its value. -/
def Refused (x : Kind × Fp) : Prop := x.1 = .lone ∨ (x.1 = .live ∧ Table x.2)

/-! ## Parts and slots -/

/-- The nonce from its *kept* part, the first three polynomials, and its *fresh* part, the other two. -/
def join (k : Vec 3 ℤ) (f : Vec 2 ℤ) : Vec 5 ℤ := fun i =>
  if h : i.val < 768 then k ⟨i, h⟩ else f ⟨i - 768, by have := i.2; omega⟩
def keptOf {α : Type} (y : Vec 5 α) : Vec 3 α := fun i => y ⟨i, by have := i.2; omega⟩
def freshOf {α : Type} (y : Vec 5 α) : Vec 2 α := fun i => y ⟨768 + i, by have := i.2; omega⟩
/-- The uniform distribution on `n` polynomials with coefficients in `[-γ₁ + 1, γ₁]`. -/
abbrev nonce (n : ℕ) : PMF (Vec n ℤ) := boxInt n (-524287) 1048575
/-- The *leak* of a part of `n` polynomials: the kind of each place, and `a + e` modulo `p` at each live one. -/
abbrev Leak (n : ℕ) := Vec n (Kind × Fp)
def leakW (w : Vec 6 Fq) (e : Vec 6 ℤ) : Leak 6 := fun k => leakAt (kindW (w k)) (distW (w k)) (e k)
def leakY {n : ℕ} (y e : Vec n ℤ) : Leak n := fun i => leakAt (kindY (y i)) (distY (y i)) (e i)
/-- The near places. -/
def near {n : ℕ} (l : Leak n) : Finset (Fin (n * 256)) := {i | (l i).1 ≠ .far}
/-- The sorting of a part into slots. The part *overflows* if its set of near places breaks a cap of the sorting, and
more near places than slots always do. Beyond this `Over` may be any predicate. -/
structure SortingOn (ι : Type) where
  (slots : ℕ) (pos : 0 < slots) (Over : Finset ι → Prop) (full : ∀ S, slots < #S → Over S)
/-- The sorting of a part of `n` polynomials. -/
abbrev Sorting (n : ℕ) := SortingOn (Fin (n * 256))
/-- All marks of a part are 0: it does not overflow, and no place is refused. -/
def Sorting.Clear {n : ℕ} (σ : Sorting n) (l : Leak n) : Prop := ¬ σ.Over (near l) ∧ ∀ i, ¬ Refused (l i)
/-- The chance that a part overflows if each place is near with chance `r`, independently. -/
def Sorting.rate {n : ℕ} (σ : Sorting n) (r : ℝ) : ℝ :=
  ∑ S : Finset (Fin (n * 256)) with σ.Over S, r ^ #S * (1 - r) ^ (n * 256 - #S)
/-- The sortings of the three parts: the low part `w`, the kept part and the fresh part. -/
structure Slots where (low : Sorting 6) (kept : Sorting 3) (fresh : Sorting 2)
/-- All marks of the two parts of the nonce are 0. -/
def Slots.ClearY (σ : Slots) (l : Leak 5) : Prop := σ.kept.Clear (keptOf l) ∧ σ.fresh.Clear (freshOf l)
/-- Some part overflows. -/
def Slots.Over (σ : Slots) (lw : Leak 6) (ly : Leak 5) : Prop :=
  σ.low.Over (near lw) ∨ σ.kept.Over (near (keptOf ly)) ∨ σ.fresh.Over (near (freshOf ly))
/-- `δ`: the sum over the parts of the chance of an overflow when all places pass. Then 631 of the 523,383 or 1,048,183
passing values of a place are near. -/
def Slots.delta (σ : Slots) : ℝ :=
  σ.low.rate (631 / 523383) + σ.kept.rate (631 / 1048183) + σ.fresh.rate (631 / 1048183)
/-- A sorting by a tree. Each pair `(size, cap)` of `nodes` caps the near places in each aligned block of that size, and
each pair `(length, cap)` of `starts` caps them among the first places. `J` caps the whole. -/
def tree (n J : ℕ) (pos : 0 < J) (nodes starts : List (ℕ × ℕ)) : Sorting n where
  slots := J
  pos := pos
  Over S := J < #S ∨ (∃ x ∈ nodes, ∃ u, x.2 < #{i ∈ S | i.val / x.1 = u}) ∨ ∃ x ∈ starts, x.2 < #{i ∈ S | i.val < x.1}
  full _ h := .inl h
/-- The design's slots: 26, 17 and 15, with the caps of its trees. -/
def design : Slots where
  low := tree 6 26 (by decide) [(8, 8), (16, 9), (32, 11), (64, 12), (256, 17)]
    [(256, 17), (512, 20), (768, 23), (1024, 25), (1280, 26)]
  kept := tree 3 17 (by decide) [(8, 7), (16, 8), (32, 10), (64, 11), (256, 14)] [(256, 14), (512, 17)]
  fresh := tree 2 15 (by decide) [(8, 7), (16, 8), (32, 9), (128, 12)] [(128, 12), (256, 14), (384, 15)]

/-! ## The count of hints -/

/-- A passing value `u = κ + e` takes a hint, for `e' = c t₀` at its place. -/
def Hints (w1 : ZMod 16) (e' u : ℤ) : Prop := u < e' ∨ G + e' + (if w1 = 0 then 1 else 0) ≤ u
/-- The least and the greatest `u` under the opened value `V = u + m'`, for masks `m'` in `[0, R]`. -/
def lowEnd (R V : ℤ) : ℤ := max (V - R) 197
def highEnd (V : ℤ) : ℤ := min V (G - 197)
section Count
variable (R : ℤ) (w1 : Vec 6 (ZMod 16)) (e' V : Vec 6 ℤ)
/-- The places at which both ends hint. -/
def sure : Finset (Fin (6 * 256)) := {k | Hints (w1 k) (e' k) (lowEnd R (V k)) ∧ Hints (w1 k) (e' k) (highEnd (V k))}
/-- The places at which one end hints. -/
def doubt : Finset (Fin (6 * 256)) := {k | Xor (Hints (w1 k) (e' k) (lowEnd R (V k))) (Hints (w1 k) (e' k) (highEnd (V k)))}
/-- The party closes at the count: a value out of range, or more than 55 sure places. -/
def Shut : Prop := (∃ k, ¬ (197 ≤ V k ∧ V k ≤ G - 197 + R)) ∨ 55 < #(sure R w1 e' V)
/-- The count is decided with no further opening. -/
def Decided : Prop := #(sure R w1 e' V) + #(doubt R w1 e' V) ≤ 55
/-- The masks open on the places in doubt. -/
def Banded : Prop := ¬ Shut R w1 e' V ∧ ¬ Decided R w1 e' V
/-- The test on the opened masks `m`, which it reads on the places in doubt only. The specification also drops the attempt at a mask above `V`, which no true reply holds. -/
def BandPasses (m : Vec 6 ℤ) : Prop := (∀ k ∈ doubt R w1 e' V, 0 ≤ m k ∧ m k ≤ R) ∧
  #(sure R w1 e' V) + #{k ∈ doubt R w1 e' V | Hints (w1 k) (e' k) (V k - m k)} ≤ 55
/-- The count lets the response open. -/
def Releases (m : Vec 6 ℤ) : Prop := ¬ Shut R w1 e' V ∧ (Decided R w1 e' V ∨ BandPasses R w1 e' V m)
end Count

/-! ## One attempt with no lie -/

section Attempt
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- One pass of the loop of FIPS 204's signer on the nonce `y`. -/
def pass (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 ℤ) : Prog Q R (Option Sig) := do
  let w := A.app (modq y)
  let (ct, c) ← challengeOf hash mu (highBits w)
  let z := modq y + scale c (modq s.1)
  let r := w - scale c (modq s.2)
  let ct0 := scale c (modq (low (image A s)))
  let h := makeHint (-ct0) (r + ct0)
  pure (if size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ size (centred ct0) < 261888 ∧
    weight h ≤ 55 then some ⟨ct, z, h⟩ else none)
/-- The coordinator's signature on the response `z`: a hint where `HighBits(A z - c t₁ 2^d)` differs from `w₁`. -/
def assemble (A : Mat) (t : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) (ct : Bytes) (c : Chal) (z : Vec 5 Fq) : Sig :=
  ⟨ct, z, fun k => highBits (A.app z - scale c (scaleUp (high t))) k ≠ w1 k⟩
/-- The steps after the message on true replies, for the nonce `y` and a gate `m` with values in `[0, B]`: the high bits,
the marks of the low part, the marks of the nonce, the low part under the gate, the count and the response. -/
def honest (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 ℤ) (m : Vec 6 ℤ) : Prog Q R (Option Sig) := do
  let w := A.app (modq y)
  let w1 : Vec 6 (ZMod 16) := fun k => top (w k)
  let (ct, c) ← challengeOf hash mu w1
  let V : Vec 6 ℤ := fun k => kappa (w k) + scale c s.2 k + m k
  pure (if σ.low.Clear (leakW w (scale c s.2)) ∧ σ.ClearY (leakY y (scale c s.1)) ∧
      Releases B w1 (scale c (low (image A s))) V m then
    some (assemble A (image A s) w1 ct c (modq y + scale c (modq s.1))) else none)
end Attempt

/-! ## The claims -/

/-- The slot's test on the low part is the standard's. A value that passes has the standard's high bits, and
`u = κ + e` is `γ₂ - LowBits(w - e)`. -/
def LowTest : Prop := ∀ (w : Fq) (e : ℤ), |e| ≤ 196 →
  (Refused (leakAt (kindW w) (distW w) e) ↔ ¬ |(decompose (w - e)).2| < 261888 - 196) ∧
  (¬ Refused (leakAt (kindW w) (distW w) e) → top w = useHint false w ∧ top w = useHint false (w - e) ∧
    kappa w + e = 261888 - (decompose (w - e)).2 ∧ 197 ≤ kappa w + e ∧ kappa w + e ≤ G - 197)
/-- The slot's test on the nonce is the standard's test on `z`. -/
def NonceTest : Prop := ∀ y e : ℤ, -524287 ≤ y → y ≤ 524288 → |e| ≤ 196 →
  (Refused (leakAt (kindY y) (distY y) e) ↔ ¬ |y + e| < 524288 - 196)
/-- The rule for hints is the standard's MakeHint on a value `r = w - e` that passes. The bound on `c t₀` is `49 · 4096 = 200704`. -/
def HintRule : Prop := ∀ (r : Fq) (e' : ℤ), |(decompose r).2| < 261888 - 196 → |e'| ≤ 200704 →
  (Hints (useHint false r) e' (261888 - (decompose r).2) ↔ useHint false (r + e') ≠ useHint false r)
/-- On true values the count lets the response open exactly if at most 55 places hint. -/
def CountRule : Prop := ∀ (R : ℤ) (w1 : Vec 6 (ZMod 16)) (e' u m : Vec 6 ℤ), (∀ k, 197 ≤ u k ∧ u k ≤ G - 197) →
  (∀ k, 0 ≤ m k ∧ m k ≤ R) → (∀ k, |e' k| ≤ 200704) →
  (Releases R w1 e' (u + m) m ↔ #{k | Hints (w1 k) (e' k) (u k)} ≤ 55)
/-- The zone has exactly `p` values in each cell of the low part and in the range of the nonce, one in each class modulo
`p`. So a shifted live distance is uniform modulo `p`, whatever the shift. -/
def Zone : Prop :=
  (∀ (α : ZMod 16) (x : Fp), ∃! w : Fq, top w = α ∧ kindW w = .live ∧ (distW w : Fp) = x) ∧
  ∀ x : Fp, ∃! y : ℤ, -524287 ≤ y ∧ y ≤ 524288 ∧ kindY y = .live ∧ (distY y : Fp) = x
/-- For each shift and cell, all far values and 631 near ones pass. -/
def Passing : Prop := ∀ e : ℤ, |e| ≤ 196 →
  (∀ α : ZMod 16, #{w : Fq | top w = α ∧ kindW w = .far} = 523776 - 1024 ∧
    #{w : Fq | top w = α ∧ kindW w ≠ .far ∧ ¬ Refused (leakAt (kindW w) (distW w) e)} = 631) ∧
  #{y ∈ Icc (-524287 : ℤ) 524288 | kindY y = .far} = 1048576 - 1024 ∧
    #{y ∈ Icc (-524287 : ℤ) 524288 | kindY y ≠ .far ∧ ¬ Refused (leakAt (kindY y) (distY y) e)} = 631
/-- One pass of the stock signer is a uniform draw of the nonce, and then `pass`. -/
def Split : Prop := ∀ {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (s : Pair) (mu : Bytes),
  Stock.attempt hash 55 A s mu = sample (nonce 5) >>= pass hash A s mu
/-- **Exactness.** For every hash, matrix, short key, nonce, sorting and gate: if no part overflows, the steps after the
message give the signature or the refusal of the standard's pass on this nonce. If a part overflows, nothing is released.
The claim speaks of `honest`, and `Further.Tie` shows that the online game releases the same. -/
def Exact : Prop := ∀ (H : Bytes → Out) (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 ℤ) (m : Vec 6 ℤ),
  size s.1 ≤ 4 → size s.2 ≤ 4 → (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) → (∀ k, 0 ≤ m k ∧ m k ≤ B) →
  honest (LowerBounds.Exact.fixedHash H) σ B A s mu y m =
    if σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) then pure none else pass (LowerBounds.Exact.fixedHash H) A s mu y
/-- At the design's slots and caps, `δ` is at most two thirds of `2^-70`. -/
def DesignDelta : Prop := 0 ≤ design.delta ∧ design.delta ≤ 2 / 3 / 2 ^ 70
end ExactSeeds
