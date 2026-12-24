import Pingo.Masks.Statement.Game
import Pingo.Relation.Statement.Entries

/-! # Pingo: whole masks, their lengths, and the kept bit

A mask is known to its owner `i`: it sums one piece for each set of `f` signers without `i`. This file says how a mask splits
into kept pieces and the rest, how rarely a masked entry misses its length, and what one kept bit does for the mask of a
score. That mask has as its bits the parities `β` of counts `s = ∑ b_U`, and a proof carries the halves `⌊s/2⌋` as entries.

**Model.** For the length, all streams are uniform, as in a run with honest signers on new names, and the shift is the
worst one in its range, so it may read anything. It is the entry less its public centre. The halves travel under the
centre 0 and reach `C(T - 1, f)/2`, so the range here is wider than in Game 5. The bound serves the chance that step 8
sends nothing or that one `κ` misses its length, and the proof of security does not read it. For the bits, each place (an attempt, an active signer and a
bit of its mask) has its owner and one kept set without the owner. `Kept`, `Parity` and `Half` hold for each set without
the owner. That some such set is hidden from the coalition is `Seeds.HiddenCount`. -/
noncomputable section
namespace Pingo.Masks
open Common Finset Function Classical
open scoped ENNReal
variable {T f : ℕ}

/-- The mask of `i` of step `2^k`, from position `o` of the streams of the sets without `i`. -/
def mask (i : Fin T) (k : ℕ) (st : Sets T f → Stream) (o : ℕ) : ℤ := value (without i fun U => read k (st U) o)

/-- **A mask is bounded** by `17 W` for each set without the owner, whatever the streams are. -/
def MaskRange : Prop := ∀ (T f : ℕ) (i : Fin T) (k : ℕ) (st : Sets T f → Stream) (o : ℕ),
  |mask i k st o| ≤ (T - 1).choose f * (17 * 2 ^ k - 1)

/-- **Kept pieces.** A value known to `i` is the piece of a set without `i`, or of two such sets, plus a value that does not
read them. -/
def Kept : Prop := ∀ (T f : ℕ) (i : Fin T) (r : Sets T f → ℤ) (U U' : Sets T f), i ∉ U.1 → i ∉ U'.1 →
  value (without i r) = r U + value (without i (update r U 0)) ∧
  (U ≠ U' → value (without i r) = r U + r U' + value (without i (update (update r U 0) U' 0)))

/-- **The sent value is a call of Game 5.** Let each set `V` have its own stream `g V` for one mask. Let a layout name the pieces of
the sets that are hidden from the coalition `C`, and nothing in the streams of the other sets. Then the shift plus the mask
is the answer to a call on one or two kept pieces, plus a value that reads the other named pieces and the bits that the
program holds. -/
def Sent : Prop := ∀ (T f : ℕ) (G X : Type) (L : ℕ) (P : Layout G X L) (C : Finset (Fin T)) (i : Fin T) (g : Sets T f → G)
  (name : (V : Sets T f) → Hidden C V → X) (m o : ℕ) (st : G → Stream) (D : ℤ) (U U' : Sets T f) (hU : Hidden C U)
  (hU' : Hidden C U'), Injective g → (∀ V h, P.stream (name V h) = g V ∧ P.size (name V h) = m ∧ P.pos (name V h) = o) →
  (∀ V, ¬ Hidden C V → ∀ x, P.stream x ≠ g V) → i ∉ U.1 → i ∉ U'.1 →
  let r V := if h : Hidden C V then P.piece st (name V h) else read (m + 43) (P.blank st (g V)) o
  (∀ V V' h h', name V h = name V' h' → V = V') ∧
  D + mask i (m + 43) (fun V => st (g V)) o = P.answer st ⟨name U hU, none, D⟩ + value (without i (update r U 0)) ∧
  (U ≠ U' → D + mask i (m + 43) (fun V => st (g V)) o =
    P.answer st ⟨name U hU, some (name U' hU'), D⟩ + value (without i (update (update r U 0) U' 0)))

/-- **A masked entry rarely misses its length.** With `n₀` sets without the owner, shifts up to `A` and the length `k + e + 1`,
the chance is at most `2 exp(-3 (2^e - A/W)²/(49 n₀))`. -/
def Overflow : Prop := ∀ (T f : ℕ) (i : Fin T) (L k o e : ℕ) (A : ℤ), o + width k ≤ L → A ≤ 2 ^ (k + e) →
  (streams (Sets T f) L).toOuterMeasure {st | ∃ D, |D| ≤ A ∧ ¬ Relation.Fits (k + e + 1) (D + mask i k st o)} ≤
    .ofReal (2 * Real.exp (-3 * (2 ^ e - A / 2 ^ k) ^ 2 / (49 * (T - 1).choose f)))

/-- **Per proof the chance is `2^-51` or less**, on each row. There are at most 311 entries, as in step 8 (or the 128
coefficients of one `κ` in step 3), of any sizes. Each shift is at most `2^(m + 13)`, which holds for the halves, and each entry
reads its mask from the streams under some name in `A`, at any position. -/
def OverflowProof : Prop := ∀ r ∈ Coin.rows, (r.T - 1).choose r.f / 2 ≤ 2 ^ 13 ∧
  ∀ (i : Fin r.T) (ι A : Type) [Fintype ι] [Fintype A] (L : ℕ) (name : ι → A) (m o : ι → ℕ),
    Fintype.card ι ≤ 311 → (∀ j, o j + width (m j + 43) ≤ L) →
    (streams (A × Sets r.T r.f) L).toOuterMeasure {st | ∃ j D, |D| ≤ 2 ^ (m j + 13) ∧
      ¬ Relation.Fits (m j + r.extra) (D + mask i (m j + 43) (fun U => st (name j, U)) (o j))} ≤ 2⁻¹ ^ 51

/-- **The kept bits make the parities uniform.** Given all bits but one kept bit at each place, the parities at all places
are uniform and independent. -/
def Parity : Prop := ∀ (T f : ℕ) (ι : Type) [Fintype ι] (owner : ι → Fin T) (kept : ι → Sets T f),
  (∀ l, owner l ∉ (kept l).1) →
  (fun b => (fun l => update (b l) (kept l) false, fun l => decide (Coin.maskBit (owner l) (b l) = 1))) <$>
      unif (ι → Sets T f → Bool) =
    do pure ((fun b l => update (b l) (kept l) false) (← unif (ι → Sets T f → Bool)), ← unif (ι → Bool))

/-- **The half lies within 0 or 1 of a known centre**, the half of the count of the bits that are handed out. It is a
function of that count and the parity. So in Game 5 a half is an entry of size 0 with the shift 0 or 1. -/
def Half : Prop := ∀ (T f : ℕ) (i : Fin T) (U : Sets T f) (b : Sets T f → Bool), i ∉ U.1 →
  Coin.bitSum i b / 2 = Coin.bitSum i (update b U false) / 2 +
    if Coin.maskBit i (update b U false) = 1 ∧ Coin.maskBit i b = 0 then 1 else 0

end Pingo.Masks
