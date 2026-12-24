import MoulinCores.Statement.Vault
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Serac: the engine's rule for the lift, on values

`Profile.Ok` asks that the lift of a block lies in a range, and leaves the rule and the coins open. This file gives the rule and the coins of
the batch on seeds (proofs/cores.md, section 3). Dealers enter residues with their bits, adders sum the indices along a chain, and the top
digits with the carry against `J` give `w₁`. The claims are Lemma 3 there for blocks (`InRange`) and the part of Proposition 4 of proofs/seed-engine.md on new
blocks (`NewBlock`).

All maps are on true values. Shares, masks, rows, the gates inside an adder and the check are no part of these claims. -/
noncomputable section
namespace MoulinCores
open Common Finset Function Classical Matrix

/-! ## One dealer -/
/-- The 23 bits `B` of a dealer. -/
abbrev Word := Fin (2 ^ 23)
/-- `γ(B)`. A *true tie* says that this is the dealer's residue. -/
def tie (B : Word) : ℕ := B.val - B.val / 2 ^ 10
/-- The bits that an honest dealer enters for its residue. -/
def larger (ξ : Fq) : Word := ⟨min (ξ.val + ξ.val / 1023) (2 ^ 23 - 1), by omega⟩
/-- `a`: bits 10 to 13 of `B` less bits 0 to 3. -/
def upper (B : Word) : ZMod 16 := (B.val / 2 ^ 10 : ℕ) - B.val
/-- The index, with `b` digits below the top. -/
def index (b : ℕ) (B : Word) : ℕ := 2 ^ b * (upper B).val + B.val / 2 ^ (23 - b)
/-- **Bits.** `larger ξ` is the larger of the words that fit `ξ`, each word fits a number under `q`, and `a = -ξ` modulo 16. -/
def Encodes : Prop :=
  (∀ ξ : Fq, tie (larger ξ) = ξ.val ∧ ∀ B, tie B = ξ.val → B ≤ larger ξ) ∧ ∀ B, tie B < q ∧ upper B = -(tie B : ZMod 16)

/-! ## Chains and carries -/
/-- One addition. A term names an earlier word and a factor. A negative factor complements the word, and a factor of size 2 then shifts it. -/
def addUp {R : Type} [Ring R] (words : List R) (terms : List (ℕ × ℤ)) : R := (terms.map fun t => t.2 * words.getD t.1 0 + (min t.2 0 : ℤ)).sum
/-- The carry out of groups of digits, lowest group first, when `m`, `j` and the carry `c` are added. Each group has a carry bit and a
propagate bit. With two groups this is `g₂ + p₂ g₁`. -/
def carryOut : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, c => c
  | n :: rest, m, j, c => let s := m % 2 ^ n + j % 2 ^ n
    carryOut rest (m / 2 ^ n) (j / 2 ^ n) ((if 2 ^ n ≤ s then 1 else 0) + (if s + 1 = 2 ^ n then 1 else 0) * c)
/-- A bit `t` opens under the mask `ϱ` as `ϑ`. With `v` as the lifted mask, this is the wire `ϑ + (1 - 2ϑ) v`. -/
def unmask (t ϱ : Bool) (v : ℤ) : ℤ := let ϑ : ℤ := (xor t ϱ).toNat; ϑ + (1 - 2 * ϑ) * v

/-- The public data of the engine for blocks. The words 0 to `dealers - 1` are the dealers' indices, each inner addition gives the next word,
and each line is one more addition. A place has a group of dealt values and a line. -/
structure Engine where
  (f b dealers lines groups : ℕ)
  inner : List (List (ℕ × ℤ))
  last : Fin lines → List (ℕ × ℤ)
  seat : Place ↪ Fin groups × Fin lines
  /-- The sizes of the groups of middle digits, lowest first. -/
  cuts : List ℕ

namespace Engine
variable (e : Engine)
/-- The output of the chain for a line. -/
def line {R : Type} [Ring R] (x : Fin e.dealers → R) (l : Fin e.lines) : R :=
  addUp (e.inner.foldl (fun w a => w ++ [addUp w a]) (List.ofFn x)) (e.last l)
/-- `n_c`, minus the output on words of zeros. -/
def lost (l : Fin e.lines) : ℤ := -e.line 0 l
/-- The matrix `E` that the chain forms. -/
def matrix : Matrix (Fin e.lines) (Fin e.dealers) ℤ := fun l p => e.line (Pi.single p 1) l + e.lost l
/-- `E` modulo `q`. -/
def modQ : Matrix (Fin e.lines) (Fin e.dealers) Fq := e.matrix.map (↑)
/-- `P` and `N₋`. -/
def plus (l : Fin e.lines) : ℤ := ∑ p, max (e.matrix l p) 0
def minus (l : Fin e.lines) : ℤ := ∑ p, max (-e.matrix l p) 0
/-- `κ'⁺` and `κ'⁻` of Lemma 3, or zero where the value is negative. -/
def above (l : Fin e.lines) : ℕ := ⌈(e.plus l * 2 ^ (23 - e.b) + e.minus l + (e.lost l - 1) * q / 2 ^ e.b : ℚ)⌉.toNat
def below (l : Fin e.lines) : ℕ := (⌈(e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)⌉ + 16).toNat
/-- The columns `c` avoid the set `bad` and form an invertible matrix modulo `q`. -/
def Spans (bad : Finset (Fin e.dealers)) (c : Fin e.lines → Fin e.dealers) : Prop := (∀ l, c l ∉ bad) ∧ IsUnit (e.modQ.submatrix id c).det
/-- The premises, for cells of `r` bits and a reply of `r₂` bits. -/
structure Ok (r r₂ : ℕ) : Prop where
  sizes : 4 ≤ r₂ ∧ r₂ ≤ r ∧ r ≤ 13 ∧ r₂ ≤ e.b + 4 ∧ e.b ≤ 23 ∧ e.cuts.sum = r₂ - 4
  /-- `E` keeps its rank after any `f` columns are removed. -/
  rank : ∀ bad, #bad ≤ e.f → ∃ c, e.Spans bad c
  short : ∀ l, e.below l ≤ q ∧ e.above l ≤ q

/-! ## The top and the lift at one place -/
variable (r r₂ : ℕ) (B : Fin e.dealers → Word) (l : Fin e.lines) (J : ℕ)
/-- The output of the adders modulo `2^(b + 4)`. -/
def total : ℕ := (e.line (fun p => (index e.b (B p) : ZMod (2 ^ (e.b + 4)))) l).val
/-- `w₁ - U' - υ`: the top four digits, the carry of the middle digits against the reply `J/2^(r - r₂)`, and the public part `⌊J/2^(r - 4)⌋`. -/
def arc : ZMod 16 := let I := e.total B l
  (I / 2 ^ e.b + carryOut e.cuts (I % 2 ^ e.b / 2 ^ (e.b + 4 - r₂)) (J / 2 ^ (r - r₂)) 0 + J / 2 ^ (r - 4) : ℕ)
/-- The lift of `x` that has this arc: the integer `x + q t` with `-8 < t ≤ 8` that is `-arc` modulo 16. -/
def liftOf (x : Fq) : ℤ := x.val + q * (-e.arc r r₂ B l J - x.val).valMinAbs
/-- The residue `ξ' = E ξ` under true ties. -/
def residue : Fq := (e.modQ *ᵥ fun p => (tie (B p) : Fq)) l

/-! ## New blocks -/
/-- The coins of a block: the bits of all dealers. -/
abbrev Words := Fin e.groups → Fin e.dealers → Word
/-- What the adversary names: in each group at most `f` columns, with any bits. -/
structure Dealt where (bad : Fin e.groups → Finset (Fin e.dealers)) (few : ∀ g, #(bad g) ≤ e.f) (bits : e.Words)
instance : Inhabited e.Dealt := ⟨⟨fun _ => ∅, fun _ => Nat.zero_le _, 0⟩⟩
variable {e}
/-- The bits of all dealers, if the others hold the residues `ξ`. -/
def Dealt.enter (v : e.Dealt) (ξ : Fin e.groups → Fin e.dealers → Fq) : e.Words := fun g p => if p ∈ v.bad g then v.bits g p else larger (ξ g p)
variable (e)
/-- The residues of a block. -/
def residues (ω : e.Words) : Vec 6 Fq := fun i => e.residue (ω (e.seat i).1) (e.seat i).2
/-- The batch: the other dealers hold uniform residues. -/
def block (v : e.Dealt) : PMF (Vec 6 Fq × e.Words) := (fun ξ => (e.residues (v.enter ξ), v.enter ξ)) <$> unif _
/-- Columns outside `bad`, in order: a column is taken if it is no combination of those taken before. Elimination makes this test, in about
`dealers · lines²` steps modulo `q` for the whole list. -/
def pick (bad : Finset (Fin e.dealers)) : List (Fin e.dealers) := (List.finRange _).foldl
  (fun c d => if d ∉ bad ∧ e.modQᵀ d ∉ Submodule.span Fq (e.modQᵀ '' {x | x ∈ c}) then c ++ [d] else c) []
/-- Values on the picked columns that `E` maps to `y`, by the inverse of these columns. -/
def solve (bad : Finset (Fin e.dealers)) (y : Fin e.lines → Fq) : Fin e.dealers → Fq :=
  if h : (e.pick bad).length = e.lines then
    let c (l : Fin e.lines) := (e.pick bad).get (l.cast h.symm); extend c ((e.modQ.submatrix id c)⁻¹ *ᵥ y) 0
  else 0
/-- The coins, given the residues: draw uniform values, and move them on some columns until `E` gives the residues. A line that no place reads
gets a uniform target. -/
def coins (v : e.Dealt) (ξ' : Vec 6 Fq) : PMF e.Words := do
  let target := extend e.seat ξ' (← unif (Fin e.groups × Fin e.lines → Fq)); let z ← unif (Fin e.groups → Fin e.dealers → Fq)
  pure (v.enter fun g => z g + e.solve (v.bad g) fun l => target (g, l) - e.residue (v.enter z g) l)
/-- The engine serves the profile: it stands as many corrupt dealers as the profile has corrupt parties, the columns of a group can go to distinct
parties, and the places of a group lie in one block. -/
def Serves (p : Profile) : Prop := p.f ≤ e.f ∧ e.dealers ≤ p.N ∧ ∀ i j, (e.seat i).1 = (e.seat j).1 → p.slot i = p.slot j
/-- What the places read of the blocks in their slots: the residue, and the bits of the group. -/
def seen (p : Profile) (x : p.Slot → Vec 6 Fq × e.Words) (i : Place) : Fq × (Fin e.dealers → Word) := ((x (p.slot i)).1 i, (x (p.slot i)).2 (e.seat i).1)
/-- A profile with the engine's ranges, coins and rule. It models the batch only if the engine serves it. A pair of residue and coins that no
batch gives takes the plain lift. -/
def onto (p : Profile) : Profile := { p with
  Named := e.Dealt, Coins := e.Words, named := inferInstance, coined := ⟨0⟩, coins := e.coins
  below := fun i => e.below (e.seat i).2, above := fun i => e.above (e.seat i).2
  lift := fun _ _ J ξ' ω i => let x := ξ' i + 16 * p.moved J i
    if ξ' i = e.residues ω i then e.liftOf p.r p.r₂ (ω (e.seat i).1) (e.seat i).2 (J i) x else x.val }
end Engine

/-- **The ring form gives the arc of the digits.** The lower three top bits open under lifted masks modulo 16, 8 and 4, the fourth is read modulo 2,
and the carry opens under a lifted mask modulo 16. -/
def RingTop : Prop := ∀ (e : Engine) (r r₂ : ℕ) (B : Fin e.dealers → Word) (l : Fin e.lines) (J : ℕ) (ϱ : Fin 4 → Bool) (v : Fin 4 → ℤ) (last : ℤ),
  let I := e.total B l; let top := I / 2 ^ e.b; let carry := carryOut e.cuts (I % 2 ^ e.b / 2 ^ (e.b + 4 - r₂)) (J / 2 ^ (r - r₂)) 0
  (∀ i : Fin 3, 2 ^ (4 - i.val) ∣ v i.castSucc - (ϱ i.castSucc).toNat) → 16 ∣ v 3 - (ϱ 3).toNat → 2 ∣ last - (top.testBit 3).toNat →
  ((∑ i : Fin 3, 2 ^ i.val * unmask (top.testBit i) (ϱ i.castSucc) (v i.castSucc) + 8 * last + unmask (carry = 1) (ϱ 3) (v 3) +
    (J / 2 ^ (r - 4) : ℕ) : ℤ) : ZMod 16) = e.arc r r₂ B l J
/-- **Lemma 3 on cores.** For all bits with true ties and each `J` on its grid, the lift lies in the range of its line. That it is a lift, and that
`U' + υ` less the lift is the value `w₁` of the digits, holds by the definition of `liftOf`. -/
def InRange : Prop := ∀ (e : Engine) (r r₂ : ℕ) (B : Fin e.dealers → Word) (l : Fin e.lines) (J : ℕ), e.Ok r r₂ → J < 2 ^ r → 2 ^ (r - r₂) ∣ J →
  let x := e.residue B l + 16 * ((q - 1) / 2 ^ r * J : ℕ); let n := e.liftOf r r₂ B l J x
  (n : Fq) = x ∧ -(e.below l : ℤ) ≤ n ∧ n < q + e.above l ∧ ∀ U : ZMod 16, U - n = U + e.arc r r₂ B l J
/-- **New blocks.** Whatever `f` dealers of each group enter, the batch gives uniform residues, and coins as the written program draws them from
the residues. This is the step `block` of `Vault.answer`. -/
def NewBlock : Prop := ∀ (e : Engine) (r r₂ : ℕ) (v : e.Dealt), e.Ok r r₂ →
  e.block v = do let ξ' ← unif (Vec 6 Fq); pure (ξ', ← e.coins v ξ')
/-- **An engine that serves a profile fits the ideal step.** The profile stays in bounds with the engine's rule, and on each pair that a batch gives
the rule is the engine's. Dealers can be given to distinct parties, and under each such choice the adversary can name the columns of its own
parties with any bits. One block for each slot, drawn apart as in the vault, gives the places what one batch gives them. -/
def EngineFits : Prop := ∀ (e : Engine) (p : Profile), e.Ok p.r p.r₂ → e.Serves p → (p.Ok → (e.onto p).Ok) ∧
  (∀ v v' J ξ' i, ∀ ω ∈ (e.coins v ξ').support,
    (e.onto p).lift v v' J ξ' ω i = e.liftOf p.r p.r₂ (ω (e.seat i).1) (e.seat i).2 (J i) (ξ' i + 16 * p.moved J i)) ∧
  Nonempty (Fin e.dealers ↪ p.Party) ∧
  (∀ (dealer : Fin e.groups → Fin e.dealers ↪ p.Party) (C : Finset p.Party) (bits : e.Words), #C ≤ p.f →
    ∃ v : e.Dealt, v.bits = bits ∧ ∀ g d, d ∈ v.bad g ↔ dealer g d ∈ C) ∧
  ∀ v : e.Dealt, (each p.slots fun _ => e.block v).map (e.seen p) = (e.block v).map fun x => e.seen p fun _ => x

end MoulinCores
