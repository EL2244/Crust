import Ml87.Glaze.SmallPool.Statement.Program
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares: Lemmas S1, S2 and S3 (a), counts and controls

The claims hold for chains of 4 to 23 bits, the range that a party tests, where proofs/glaze-small-pool.md takes all lengths from 4 on. Lemma S3 (b) is `Gives` of `Statement/Session`. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Function
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Var)

/-! ## Values -/
/-- `K ln 2 + ε_J`, or `far + ε_J`, where `z i` is the bit of source `i`. -/
def coin (r : Request) (z : ℕ → Bool) : Fp := let K := ((List.range r.n).takeWhile z).length
  (if K < r.n then K * ln2 else r.far) + comb r.w (∑ e ∈ range (6 + r.w.toNat), if z (r.n + e) then 2 ^ e else 0)
section
variable (v : Atoms Fp) (r : Request) (x : Shape) (z : ℕ → Bool)
/-- The products that the program reads are exact. The signs are those of `z`. The openings are true. -/
def Atoms.Exact : Prop := ∀ a b, Reads r.n r.w x a b → v.xx a b = v.x a * v.x b
def Atoms.Signs : Prop := ∀ i < sources r.n r.w, v.sign i = if z i then 1 else -1
def Atoms.Opened : Prop := ∀ s < depth r.n x, v.opens r x s = (List.range (gates r.n r.w x (s + 1)).length).map (v.t s)
end
/-- **Lemma S1**, for each value of far. -/
def Values : Prop := ∀ (r : Request) (x : Shape) (v : Atoms Fp) z, 4 ≤ r.n → r.n ≤ 23 → ¬ (x.c ∧ x.t) → v.Exact r x → v.Signs r z → v.Opened r x → v.E r x = coin r z

/-! ## Layouts -/
/-- The matrix `B` of a list of pairs, and the sum of row `i` of `B²` over `m` ciphertexts. -/
def entries (l : List (ℕ × ℕ)) (i j : ℕ) : ℕ := l.count (i, j) + l.count (j, i)
def rowSum (l : List (ℕ × ℕ)) (m i : ℕ) : ℕ := ∑ j ∈ range m, ∑ k ∈ range m, entries l i j * entries l j k
/-- **Lemma S2, L1.** The caps on counts are among the tests. No pair stands twice in either order, and each row of `B²` sums to at most 23. -/
def Caps : Prop := ∀ (r : Request) (x : Shape), (x.pairs r).Nodup ∧ (∀ p ∈ x.pairs r, p.1 ≤ p.2 ∧ p.2 < x.cts r) ∧ ∀ i, rowSum (x.pairs r) (x.cts r) i ≤ 23
/-- **L2.** All values lie in distinct slots of the ciphertexts. -/
def Distinct : Prop := ∀ (r : Request) (x : Shape), x.Accepted r → (∀ k < r.A, ∀ a, Has r.n r.w x a → x.place r k a < 16384 * x.cts r) ∧
  ∀ k < r.A, ∀ k' < r.A, ∀ a b, Has r.n r.w x a → Has r.n r.w x b → x.spot r k a = x.spot r k' b → k = k' ∧ a = b
/-- **L4.** Each product that the program may read, and each square of a source, is the slot of a pair that holds its two factors. -/
def Products : Prop := ∀ (r : Request) (x : Shape) G, x.Accepted r → ∀ k < r.A, ∀ a b, (Reads r.n r.w x a b ∨ ∃ i < sources r.n r.w, a = source i ∧ b = a) →
  (x.product r k a b).1.val < (x.pairs r).length ∧ ∀ val, ((onSquares r x).layout True G).exact val (.inr (x.product r k a b)) = val (x.spot r k a) * val (x.spot r k b)
/-- The cells of coin `k` that are sources, products under Cross, or masks with a number under `m` and their squares. -/
def Before (r : Request) (x : Shape) (k m : ℕ) (v : Var) : Prop := (∃ i < sources r.n r.w, v = .inl (x.spot r k (source i))) ∨ (∃ j < m, v = .inl (x.spot r k (mask j))) ∨
  ∃ a b, Reads r.n r.w x a b ∧ (∀ j, a = mask j → j < m) ∧ v = .inr (x.product r k a b)
/-- **What formulas read (L3, L4).** Beside its mask, an opening reads cells of its coin from before its round, and `E` reads cells of its coin. None of these opened at once, and none is a plain value. -/
def Reading : Prop := ∀ (r : Request) (x : Shape), x.Accepted r → ∀ cells h, ∀ k < r.A, let c := x.atoms r cells h k
  (∀ s < depth r.n x, ∀ j, ∀ f ∈ (c.opens r x s)[j]?, ∀ v, (f + c.x (mask (served r.n r.w x s + j))).1 v ≠ 0 → Before r x k (served r.n r.w x s) v) ∧
  (∀ v, (c.E r x).1 v ≠ 0 → Before r x k (masks r.n r.w x) v) ∧
  ∀ v, Before r x k (masks r.n r.w x) v → (∀ y, (onSquares r x).shown y → v ≠ .inr y) ∧ ∀ k' < r.A, v ≠ .inl (x.spot r k' plain) ∧ v ≠ .inr (x.product r k' plain plain)
/-- **Lemma S3 (a), item 2 (L5), for square masks.** An opening reads its mask with the factor -1. No opening of the same or an earlier round reads the square of this mask, and no other opening of these rounds reads the mask. -/
def OneMask : Prop := ∀ (r : Request) (x : Shape), x.Accepted r → ∀ cells h, ∀ k < r.A, ∀ s < depth r.n x, ∀ j < (gates r.n r.w x (s + 1)).length, let m := mask (served r.n r.w x s + j)
  Has r.n r.w x m ∧ ∀ k' < r.A, ∀ s' ≤ s, ∀ j', ∀ f ∈ ((x.atoms r cells h k').opens r x s')[j']?,
    f.1 (.inl (x.spot r k m)) = (if (k', s', j') = (k, s, j) then -1 else 0) ∧ f.1 (.inr (x.product r k m m)) = 0
/-- **The same for the masks of links.** A link reads its plain value with the factor -1, and no other link reads it. By `Reading` no opening and no coin reads it or its square. -/
def LinkMask : Prop := ∀ (r : Request) (x : Shape), x.Accepted r → ∀ cells h lam, ∀ k < r.A, ∀ k', ∀ f ∈ ((onSquares r x).links cells h lam)[k']?,
  f.1 (.inl (x.spot r k plain)) = (if k' = k then -1 else 0) ∧ f.1 (.inr (x.product r k plain plain)) = 0

/-! ## Counts -/
/-- The binary digits 1 in the numbers under `l`. -/
def ones (l : ℕ) : ℕ := ∑ i ∈ range l, #{d ∈ range 5 | i.testBit d}
def flags (c l h t : Bool) : Shape := ⟨c, l, h, t, 0, 0, 0⟩
/-- **Section 2.** The masks of a coin are those of the specification. With no flag a coin fills `2 n + 29` slots and opens `n + 22` values with its link, or `2 n + 21` and `n + 15`. The flags for Cross take 10 or 8
from both. The tree adds 2 to 14 from 8 to 22 bits, and at 14 bits it leaves 260 coins of 284 in a ciphertext, in whole quartets. -/
def Counts : Prop := (∀ n ∈ Icc 4 23, ∀ w c l h t : Bool, ¬ (c ∧ t) → masks n w (flags c l h t) =
    (if t then ones (half n) + ones (n - half n) else n - 2 - 2 * c.toNat) + 1 + (4 - 3 * l.toNat) + (if w then 11 - 5 * h.toNat else 4 - 3 * h.toNat) + 7) ∧
  (∀ n ∈ Icc 4 23, ∀ w : Bool, let x := flags false false false false; let y := flags true true true false
    slots n w x = 2 * n + (if w then 29 else 21) ∧ masks n w x + 1 = n + (if w then 22 else 15) ∧ masks n w y + (if w then 10 else 8) = masks n w x) ∧
  (∀ n ∈ Icc 8 22, ∀ w : Bool, masks n w (flags false false false true) - masks n w (flags false false false false) ∈ Icc 2 14) ∧
  slots 14 true (flags false false false true) = 63 ∧ 16384 / 63 / 4 * 4 = 260 ∧ 16384 / slots 14 true (flags false false false false) / 4 * 4 = 284
/-- **Rounds on ML-DSA-87**: the rounds `R + 12` of a pool on squares and with the tree, and 18 on row 203 with the flags for Cross. The claim fixes `R`, and
the 12 further rounds are taken from section 2 of proofs/glaze-small-pool.md. -/
def RoundCounts : Prop := ∀ y ∈ [(201, 17, 16), (202, 18, 16), (203, 19, 16), (221, 18, 16), (205, 18, 16)], ∃ L ∈ lines, L.number = y.1 ∧
  depth L.chain (flags false false false false) + 12 = y.2.1 ∧ depth L.chain (flags false false false true) + 12 = y.2.2 ∧
  (y.1 = 203 → depth L.chain (flags true true true false) + 12 = 18)
/-- **Room.** On each line pools of up to 49,152 coins are accepted with no flag, and of up to 32,768 with the tree. An accepted pool has fewer than `2¹⁷`
coins. At the chain and comb of row 203 the least layout holds the pool of five blocks, and the pools of 255 and 2,730 blocks have 14 and 141 ciphertexts and 19
and 171 pairs, on two named shapes with the three flags for Cross. -/
def Room : Prop := (∀ L ∈ lines, ∀ G (x : Shape), x.Accepted ⟨L.chain, G, L.far, L.comb ≠ 64⟩ → 4 * G < 2 ^ 17) ∧
  (∀ L ∈ lines, ∀ G (t : Bool), 0 < G → 4 * G ≤ (if t then 32768 else 49152) → (flags false false false t).Accepted ⟨L.chain, G, L.far, L.comb ≠ 64⟩) ∧
  (∃ L ∈ lines, L.number = 203 ∧ L.chain = 14 ∧ L.comb = 128 ∧ [5, 255, 2730].map (fun b => (b * L.K + 3) / 4) = [23, 1148, 12285]) ∧
  (∀ far t, let x := flags false false false t; let r : Request := ⟨14, 23, far, true⟩; x.Accepted r ∧ x.cts r = 1 ∧ x.pairs r = [(0, 0)]) ∧
  ∀ far, ∀ y ∈ [(1148, 1, 0, 0, 14, 19), (12285, 3, 3, 6, 141, 171)], let x : Shape := ⟨true, true, true, false, y.2.1, y.2.2.1, y.2.2.2.1⟩; let r : Request := ⟨14, y.1, far, true⟩
    x.Accepted r ∧ (x.cts r, (x.pairs r).length) = y.2.2.2.2
/-- The shapes among which the program of the specification takes the first of least cost. -/
def candidates (r : Request) (t : Bool) : List Shape :=
  ((if t then [false] else [false, true]) ×ˢ [false, true] ×ˢ [false, true] ×ˢ List.range 45 ×ˢ List.range 59).filterMap fun (c, l, h, g₄, g₃) =>
    let x : Shape := ⟨c, l, h, t, g₄, g₃, 0⟩; let used := x.u₄ r + (x.u₃ r - 16384 * g₃)
    let y := { x with g₂ := (x.u₂ r - (16384 * g₃ - x.u₃ r) - 2 * (16384 * g₄ - used) + 16383) / 16384 }
    if used ≤ 16384 * g₄ ∧ y.cts r ≤ 176 ∧ (y.pairs r).length ≤ 192 then some y else none
/-- **The choice.** Each of them passes the tests. By `Named` of `Statement/Secure` its task is then served. -/
def Chosen : Prop := ∀ (r : Request) t, 0 < r.G → 4 ≤ r.n → r.n ≤ 23 → ∀ x ∈ candidates r t, x.Accepted r

/-! ## Witnesses and controls -/
/-- **Witness.** The premises of Lemma S1 are met for each request, shape and bit string. -/
def ValuesMet : Prop := ∀ (r : Request) (x : Shape) z, ∃ v : Atoms Fp, v.Exact r x ∧ v.Signs r z ∧ v.Opened r x
/-- **Controls.** At the chain and comb of row 203, Lemma S1 fails without true openings, and without exact products. -/
def ValuesNeed : Prop := ∀ far, let r : Request := ⟨14, 1, far, true⟩; let x := flags false false false false
  (∃ v : Atoms Fp, ∃ z, v.Exact r x ∧ v.Signs r z ∧ v.E r x ≠ coin r z) ∧ ∃ v : Atoms Fp, ∃ z, v.Signs r z ∧ v.Opened r x ∧ v.E r x ≠ coin r z
/-- **Control.** Times on `lo` and `G` with `G` in place of `G^[2]` is false at `lo = 1` and `G = ln 2`, for each mask and the true opening. This is an identity in the field, and it runs no program. -/
def FalseForm : Prop := ∀ m : Fp, let t := 1 + ln2 - m; 2⁻¹ * (t ^ 2 + 2 * t * m + m * m - (1 + ln2)) ≠ 1 * ln2
/-- **The rows of `B²`** in groups of one to four. **Control.** A sixth cross gives 25, over the cap 24 of the engine's specification. The engine's bound in Lean asks for a norm of at most 5 only, which this meets. -/
def Groups : Prop := let rows (z : ℕ) (l : List (ℕ × ℕ)) := (List.range z).map (rowSum ((List.range z).map (fun i => (i, i)) ++ l) z)
  rows 1 [] = [4] ∧ rows 2 (crosses 2) = [9, 9] ∧ rows 3 (crosses 3) = [16, 16, 16] ∧ rows 4 (crosses 4) = [23, 23, 18, 18] ∧ rows 4 twos = [25, 25, 25, 25]
/-- **Control.** With the test on units dropped, a unit of four with no group of four lies outside the one ciphertext. -/
def UnitsNeed : Prop := ∀ far, let x := flags false false true false; let r : Request := ⟨14, 1, far, true⟩
  x.cts r = 1 ∧ x.pairs r = [(0, 0)] ∧ Has r.n r.w x (source 18) ∧ 16384 ≤ x.place r 0 (source 18)
/-- Two coins on true values that show the same openings. -/
def Alike (r : Request) (x : Shape) (v v' : Atoms Fp) (z z' : ℕ → Bool) : Prop :=
  (v.Exact r x ∧ v.Signs r z ∧ v.Opened r x) ∧ (v'.Exact r x ∧ v'.Signs r z' ∧ v'.Opened r x) ∧ v.t = v'.t
/-- **Control.** With no Cross on the chain, if the square of mask 0 opens too, the view fixes the sum of the first two bits, but for four values of the mask. By `Gives` the coins of a pool keep the law of the row on its view. -/
def SquareShows : Prop := ∀ (r : Request) (x : Shape) v v' z z', 4 ≤ r.n → r.n ≤ 23 → ¬ x.c → Alike r x v v' z z' → v.xx (mask 0) (mask 0) = v'.xx (mask 0) (mask 0) →
  2 * v.x (mask 0) ∉ ({1, -1, 2, -2} : Set Fp) → (z 0).toNat + (z 1).toNat = (z' 0).toNat + (z' 1).toNat
/-- **Control.** With no Cross on the chain and no tree, if masks 0 and 1 are one value, the view fixes the difference of the sums of the first two bits of both halves. -/
def TwiceShows : Prop := ∀ (r : Request) (x : Shape) v v' z z', 4 ≤ r.n → r.n ≤ 23 → ¬ x.c → ¬ x.t → Alike r x v v' z z' → v.x (mask 0) = v.x (mask 1) → v'.x (mask 0) = v'.x (mask 1) →
  let h := half r.n; (z 0).toNat + (z 1).toNat + ((z' h).toNat + (z' (h + 1)).toNat) = (z' 0).toNat + (z' 1).toNat + ((z h).toNat + (z (h + 1)).toNat)

end Glaze.Game.Joined.OnEngine.Squares
