import Glaze.Lasting.Statement.Columns

/-!
# One lane of the late check

A coin is made from slots: `ns` *sources*, whose squares open, `nm` *masks*, whose squares stay hidden, and plain slots. Each
opened value has a formula in slots and squares. One weighted sum of all formulas is a claim on squares, and a lane turns
it into a linear claim with the help of `ns + nm` spare squares. This file holds Lemma Q2 on the lasting pool, modulo any
prime `p` with a number `ν` that is no square. Section 7 of proofs/glaze-lasting-pool.md takes the prime `P` of 44 bits and `ν = 7`.

The formula of a source's opening is its square. The formulas of the other openings hold squares of masks only, as in the
program of proofs/glaze-small-pool.md, where squares of sources are public. The hash that gives the weights is read as a uniform draw.

Not in Lean: that the formulas, the errors and `δ` are fixed before this draw, the factor for the number of (classical) hash
calls, that the differences hide the slots, and that the linear claims are tested (Lemmas 3, Q3 and Q4 of proofs/glaze-lasting-pool.md).
-/

noncomputable section

namespace Glaze.Lasting

open Finset
open scoped Classical

/-- The slots whose squares are read: sources, then masks. -/
abbrev Sq (ns nm : ℕ) : Type := Fin ns ⊕ Fin nm

/-- The public factors of the `no` masked openings (the last opening among them), on a coin with `np` plain slots. -/
structure Coin (p ns nm np no : ℕ) where
  /-- factors of the squares of masks -/
  quad : Fin no → Fin nm → ZMod p
  /-- factors of sources and masks -/
  lin : Fin no → Sq ns nm → ZMod p
  /-- factors of plain slots -/
  plain : Fin no → Fin np → ZMod p
  const : Fin no → ZMod p

/-- What the hash gives a lane: a residue for each masked opening, and a nonzero residue for each source. -/
abbrev Draw (p ns no : ℕ) : Type := (Fin no → ZMod p) × (Fin ns → (ZMod p)ˣ)

/-- The square root below `p/2`, or 0 if there is none. It is unique for a prime `p`, and all
parties compute it from public values. -/
def root {p : ℕ} (x : ZMod p) : ZMod p := if h : ∃ y : ZMod p, y ^ 2 = x ∧ 2 * y.val < p then h.choose else 0

/-- The weight of the spare slot with the number `i`: `ν` on the first `⌊nm/2⌋`, and 1 on the others. -/
def spareWeight {p : ℕ} (ν : ZMod p) (nm i : ℕ) : ZMod p := if i < nm / 2 then ν else 1

namespace Coin

variable {p ns nm np no : ℕ} [Fact p.Prime] (κ : Coin p ns nm np no) (ν : ZMod p) (ρ : Draw p ns no)

/-- The terms of a masked opening that hold no square. -/
def rest (o : Fin no) (a : Sq ns nm → ZMod p) (b : Fin np → ZMod p) : ZMod p :=
  ∑ s, κ.lin o s * a s + ∑ x, κ.plain o x * b x + κ.const o

/-- The true value of each opening, on the slots `a` and `b`. -/
def truth (a : Sq ns nm → ZMod p) (b : Fin np → ZMod p) : Fin ns ⊕ Fin no → ZMod p
  | .inl i => a (.inl i) ^ 2
  | .inr o => ∑ m, κ.quad o m * a (.inr m) ^ 2 + κ.rest o a b

/-- The residues are multiplied by `ν` if more than `⌊nm/2⌋` factors on masks are no squares. -/
def scale : ZMod p := if nm / 2 < (univ.filter fun m => ¬ IsSquare (∑ o, ρ.1 o * κ.quad o m)).card then ν else 1

/-- The factor `g` of the square of a mask, after the scaling. -/
def onMask (m : Fin nm) : ZMod p := ∑ o, κ.scale ν ρ * ρ.1 o * κ.quad o m

/-- The masks whose factor is no square. -/
def odd : Finset (Fin nm) := univ.filter fun m => ¬ IsSquare (κ.onMask ν ρ m)

/-- The number `pl s` of the spare slot of `s`. The masks whose factor is no square take the first slots, and the first
sources fill up to `⌊nm/2⌋`. All others take the later slots in order, sources first. -/
def place : Sq ns nm → ℕ :=
  let fill := nm / 2 - (κ.odd ν ρ).card
  fun
  | .inl i => if i.val < fill then (κ.odd ν ρ).card + i else nm / 2 + (i - fill)
  | .inr m => if m ∈ κ.odd ν ρ then ((κ.odd ν ρ).filter (· < m)).card
      else nm / 2 + (ns - fill) + ((κ.odd ν ρ)ᶜ.filter (· < m)).card

/-- The weight `w (pl s)`. -/
def w (s : Sq ns nm) : ZMod p := spareWeight ν nm (κ.place ν ρ s)

/-- The weight `ψ` of each opening. -/
def ψ : Fin ns ⊕ Fin no → ZMod p
  | .inl i => κ.w ν ρ (.inl i) * (ρ.2 i : ZMod p) ^ 2
  | .inr o => κ.scale ν ρ * ρ.1 o

/-- The factor `g s` of the square of slot `s` in the weighted sum of all formulas. -/
def g : Sq ns nm → ZMod p
  | .inl i => κ.ψ ν ρ (.inl i)
  | .inr m => ∑ o, κ.ψ ν ρ (.inr o) * κ.quad o m

/-- The factor `sc s`. -/
def sc : Sq ns nm → ZMod p
  | .inl i => ρ.2 i
  | .inr m => root (κ.g ν ρ (.inr m) / κ.w ν ρ (.inr m))

/-- `Lf`: the weighted sum of the opened values `t`, less the terms of the weighted formulas that hold no square. -/
def Lf (t : Fin ns ⊕ Fin no → ZMod p) (a : Sq ns nm → ZMod p) (b : Fin np → ZMod p) : ZMod p :=
  ∑ j, κ.ψ ν ρ j * t j - ∑ o, κ.ψ ν ρ (.inr o) * κ.rest o a b

end Coin

/-- **Lemma Q2.** Let `ν` be no square and `⌊nm/2⌋ ≤ ns`.
(a) The map `pl` is one to one into the `ns + nm` spare slots, and `w (pl s) · (sc s)² = g s`.
(b) Let `sp` be the spare slots, `u` the plain slot of the lane, `t` and `ss` the opened values, and let each difference
`df s = sc s · a s - sp (pl s)` be true. Then the left side of the lane's equation less the right is the weighted sum of the
errors less the error of the spare sum.
(c) For fixed errors `e ≠ 0` and a fixed `δ`, the weighted sum of the errors meets `δ` with chance at most `2/(p - 1)`. -/
def LaneClaim : Prop :=
  ∀ (p ns nm np no : ℕ) [Fact p.Prime] (κ : Coin p ns nm np no) (ν : ZMod p), ¬ IsSquare ν → nm / 2 ≤ ns →
    (∀ ρ, Function.Injective (κ.place ν ρ) ∧ (∀ s, κ.place ν ρ s < ns + nm) ∧
      ∀ s, κ.w ν ρ s * κ.sc ν ρ s ^ 2 = κ.g ν ρ s) ∧
    (∀ ρ (a : Sq ns nm → ZMod p) (b : Fin np → ZMod p) (sp : ℕ → ZMod p) (u ss : ZMod p) (t : Fin ns ⊕ Fin no → ZMod p),
      let df := fun s => κ.sc ν ρ s * a s - sp (κ.place ν ρ s)
      let ssTrue := ∑ i ∈ range (ns + nm), spareWeight ν nm i * sp i ^ 2 - u
      (κ.Lf ν ρ t a b - 2 * ∑ s, κ.w ν ρ s * df s * sp (κ.place ν ρ s) - u) - (∑ s, κ.w ν ρ s * df s ^ 2 + ss) =
        ∑ j, κ.ψ ν ρ j * (t j - κ.truth a b j) - (ss - ssTrue)) ∧
    ∀ (e : Fin ns ⊕ Fin no → ZMod p) (δ : ZMod p), e ≠ 0 →
      chance (fun ρ : Draw p ns no => ∑ j, κ.ψ ν ρ j * e j = δ) ≤ 2 / ((p : ℝ) - 1)

/-- **Several lanes.** With independent draws, fixed errors `e ≠ 0` meet fixed values in all `L` lanes with chance at most
`(2/(p - 1))^L`. At the prime `P` the number 7 is no square, and five lanes give under `2^-214.5`. -/
def LanesClaim : Prop :=
  (∀ (p ns nm np no L : ℕ) [Fact p.Prime] (κ : Coin p ns nm np no) (ν : ZMod p), ¬ IsSquare ν →
    ∀ (e : Fin ns ⊕ Fin no → ZMod p) (δ : Fin L → ZMod p), e ≠ 0 →
      chance (fun ρ : Fin L → Draw p ns no => ∀ l, ∑ j, κ.ψ ν (ρ l) j * e j = δ l) ≤ (2 / ((p : ℝ) - 1)) ^ L) ∧
  (240 * 2 ^ 13 * 8380417 + 1 : ℕ).Prime ∧ ¬ IsSquare (7 : ZMod (240 * 2 ^ 13 * 8380417 + 1)) ∧
  (2 / ((240 * 2 ^ 13 * 8380417 + 1 : ℝ) - 1)) ^ 5 < 2 ^ (-214.5 : ℝ)

end Glaze.Lasting

end
