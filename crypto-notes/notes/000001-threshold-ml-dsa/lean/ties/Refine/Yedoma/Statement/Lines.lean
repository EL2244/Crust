import Refine.Yedoma.Statement.Adders
import Refine.Yedoma.Statement.Codes
import ExactSeeds.Statement.Circuits
/-! # The circuits on lines

Algorithms 1 to 3 of specs/yedoma.md: the chain of a code, the folds, the nonce, the rounding, digits modulo p, masks and the
bits of the key. Each word of a line is a list of vectors of bits, its digits. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.ExactSeeds.Lines (Bit bit num agree fold foldQ NonceFits Mid firstSteps firstStepsOne payNumber)
open Common (Fq q)

/-- A number by its digits, with its greatest value. -/
structure Word (W : Type) where (digits : List (Member W)) (top : ℕ)
/-- Columns a to b of some numbers. -/
def columns {W : Type} (words : List (Word W)) (a b : ℕ) : List (List (Member W)) :=
  (List.range' a (b - a)).map fun i => words.filterMap (·.digits[i]?)

namespace Gates
variable {σ W S : Type} (G : Gates σ W S)
/-- Line i takes the digit of line i - e among size lines. -/
def moved (size e : ℕ) : Member W → Does σ (Member W)
  | .Is w => if e % size = 0 then pure (.Is w) else do
      let n ← G.lanesOf w
      let k := n / size * (e % size)
      .Is <$> G.concat [(w, n - k, k), (w, 0, n - k)]
  | a => pure a
/-- The same for a number, with each digit complemented if minus is set. -/
def turned (x : Word W) (size e : ℕ) (minus : Bool) : Does σ (Word W) := do
  let digits ← x.digits.mapM fun a => do
    let a ← G.moved size e a
    if minus then G.no a else pure a
  pure ⟨digits, if minus then 2 ^ digits.length - 1 else x.top⟩
/-- The sum over the integers. -/
def total (words : List (Word W)) : Does σ (Word W) := do
  let top := (words.map (·.top)).sum
  need (top < 2 ^ 40)
  pure ⟨(← G.add (columns words 0 top.size) top.size .Joined).1, top⟩
/-- The operands of the last addition of the chain. -/
def operands (k : Code) (words : List (List W)) : Does σ (List (Word W)) := do
  need (words.length = k.words)
  let all : List (Word W) := words.map fun x => ⟨x.map .Is, 2 ^ words.headI.length - 1⟩
  match k with
  | .leaders _ => pure all
  | .circulant c => do
    let u ← entry all 1
    let u ← c.third.elim (pure u) fun r => do G.total [u, ← G.turned (← entry all 2) c.size r false]
    let u ← c.factors.dropLast.foldlM (init := u) fun u e => do G.total [u, ← G.turned u c.size e.1 e.2]
    let e ← entry c.factors (c.factors.length - 1)
    let a ← G.turned u c.size c.shift false
    pure [← entry all 0, a, ← G.turned u c.size (c.shift + e.1) e.2]
/-- The total of the operands and of further words, each with its greatest value. -/
def line (k : Code) (words : List (List W)) (further : List (List W × ℕ)) : Does σ (Word W) := do
  G.total ((← G.operands k words) ++ further.map fun x => ⟨x.1.map .Is, x.2⟩)
/-- Digit i of the complement of Q. -/
def complement (above : List (Member W)) (i : ℕ) : Does σ (Member W) := above[i]?.elim (pure .One) G.no
/-- The low keep digits of T - q Q + 8191 for Q = T / 2^23. -/
def foldLong (t : Word W) (keep : ℕ) : Does σ (List (Member W)) := do
  let above := t.digits.drop 23
  need (23 ≤ t.digits.length ∧ t.top / 2 ^ 23 ≤ 126)
  let all ← (List.range keep).mapM fun i => do
    let other ← if i < 13 then G.complement above i else pure (above.getD (i - 13) .Zero)
    pure [← entry t.digits i, other]
  Prod.fst <$> G.add all keep .Joined
/-- The low keep digits of T - p Q + 3 for Q = T / 2^10, from the columns of L + Q + 2 Q + 3. -/
def foldShort (t : Word W) (keep : ℕ) : Does σ (List (Member W)) := do
  let above := t.digits.drop 10
  need (10 ≤ t.digits.length ∧ t.top / 2 ^ 10 ≤ 19)
  Prod.fst <$> G.add ((List.range 10).map fun i => [t.digits[i]!, above.getD i .Zero] ++
    (if 0 < i then [above.getD (i - 1) .Zero] else []) ++ if i < 2 then [.One] else []) keep .Joined
/-- One ripple for leaders. It gives 21 digits of the result, and digits 20 to 22 of the sum of the upper columns. -/
def ripple (f : ℕ) (all : List (Word W)) : Does σ (List (Member W) × List (Member W)) := do
  let cut := if f < 3 then 18 else 17
  let (upper, spilled) ← G.add (columns all cut 23) (23 - cut) .Spilled
  need (upper.length = 23 - cut ∧ spilled.length = f ∧ (f + 1) * (2 ^ cut + 8191) + 8192 + f ≤ 2 ^ 20)
  let others ← spilled.mapM G.no
  let rest := columns all 0 cut ++ (upper.take (21 - cut)).map ([·])
  let rest := (rest.modify 0 (· ++ others)).modify 13 (· ++ spilled ++ [.One])
  pure ((← G.add rest 21 .Whole).1, upper.drop (20 - cut))
/-- The 21 digits of U, and R₂₀ to R₂₂. -/
def folded (k : Code) (words : List (List W)) : Does σ (List (Member W) × List (Member W)) :=
  match k with
  | .leaders f => do G.ripple f (← G.operands k words)
  | .circulant _ => do
    let t ← G.line k words []
    pure (← G.foldLong t 21, (t.digits.drop 20).take 3)
/-- Opens the digit above an opened one. -/
def above (low : W) (opened : S) (high : W) : Does σ S := do
  let carry ← G.xor low (← G.and low opened)
  G.open (← G.xor high carry) 0
/-- The lanes of the lines. -/
def linesOf (words : List (List W)) : Does σ ℕ := do G.lanesOf (← entry (← entry words 0) 0)
/-- The nonce circuit: the low 20 digits and the three opened ones. -/
def nonce (k : Code) (words : List (List W)) : Does σ (List W × List S) := do
  let n ← G.linesOf words
  let (sum, upper) ← G.folded k words
  let digits ← G.wires sum n
  let upper ← G.wires upper n
  let first ← G.open (← entry digits 20) 0
  let second ← G.above (← entry upper 0) first (← entry upper 1)
  let third ← G.above (← entry upper 1) second (← entry upper 2)
  pure (digits.take 20, [first, second, third])
/-- The flag and the payload (digits 0 to 8 and the side) of kept places, from their 20 digits. -/
def flag (digits : List W) : Does σ (W × List W) := do
  let side ← entry digits 19
  let same ← G.equal (((digits.drop 9).take 11).map .Is)
  pure (← G.wire (← G.lanesOf (← entry digits 0)) same, digits.take 9 ++ [side])
/-- What the rounding reads of the upper digits: eq, σ, H₀ and t₀. -/
def upper (t : Word W) : Does σ (Member W × Member W × Member W × Member W) := do
  let above := t.digits.drop 23
  let k := max 2 above.length
  need (k ≤ 6)
  let low := (← G.add ((List.range k).map fun i => [t.digits[13 + i]!, above.getD i .Zero]) (k + 1) .Joined).1
  let u := (t.digits.take 23).drop (13 + k)
  let (carry, first, last, sigma) := (← entry low k, u[0]!, u[9 - k]!, low[k - 1]!)
  let same ← G.equal u.tail
  let full ← G.mul same (← G.mul last first)
  let t0 ← G.mul full carry
  let d ← G.place [(if t.top / 2 ^ 23 + 1 < 2 ^ k then .Zero else first, carry)] [.One, carry, last, first]
  let left ← G.sum [.One, last, first]
  let right ← G.sum [.One, first, carry]
  let fits ← G.place [(left, right), (sigma, d)] []
  let both ← G.mul same (← G.equal (low.take k).tail)
  pure (← G.mul both fits, sigma, low[0]!, t0)
/-- Step 2: the 14 digits l and β. -/
def lower (t : Word W) (plus : Bool) (t0 : Member W) : Does σ (List (Member W) × Member W) := do
  let above := t.digits.drop 23
  let all ← (List.range 13).mapM fun i => do pure [t.digits[i]!, ← if plus then pure .Zero else G.complement above i]
  let carry ← G.no (← if plus then entry above 0 else pure t0)
  let low := (← G.add (all.modify 0 (· ++ [carry])) 14 .Joined).1
  pure (low, ← G.sum [← entry low 13, if plus then carry else .One])
/-- Step 4, on l and on the flag, j and the side. It gives w₁, the flag and the payload. -/
def borrows (low : List W) (near j side : W) : Does σ (List W × W × List W) := do
  let (factors, w1) ← (low.take 4).foldlM (init := ((near, j), [])) fun (factors, w1) l => do
    let digit ← G.keepTop [factors] (some l)
    let borrow ← G.xor digit l
    pure ((borrow, ← G.not l), w1 ++ [digit])
  pure (w1, near, low.drop 4 ++ [← G.keep [factors] none, side])
/-- The rounding. -/
def rounding (k : Code) (words : List (List W)) : Does σ (List W × W × List W) := do
  let n ← G.linesOf words
  let t ← G.line k words []
  let plus := decide (k = .leaders 1)
  need (23 ≤ t.digits.length)
  let (eq, sigma, h0, t0) ← if plus then do pure (← G.equal ((t.digits.take 23).drop 14), t.digits[22]!, t.digits[13]!, .Zero) else G.upper t
  let (low, beta) ← G.lower t plus t0
  let differ ← G.sum [h0, beta]
  let agree ← G.no differ
  let g ← G.place [(h0, beta), (sigma, differ), (t0, agree)] [.One, h0]
  let j ← G.mul sigma differ
  let near ← G.mul eq g
  let side ← G.sum [sigma, j]
  let low ← G.wires (low.take 13) n
  let near ← G.wire n near
  let j ← G.wire n j
  G.borrows low near j (← G.wire n side)
/-- The digit circuit: digits 0 to 5 of the fold, and its opened top four. -/
def digit (k : Code) (words : List (List W)) (further : List (List W × ℕ)) : Does σ (List W × List S) := do
  let n ← G.linesOf words
  let all ← G.wires (← G.foldShort (← G.line k words further) 10) n
  need (all.length = 10)
  pure (all.take 6, ← (all.drop 6).mapM (G.open · 0))
/-- The 11 digits of n, from the payload of slots on the lanes of the lines. -/
def mask (k : Code) (words : List (List W)) (payload : List W) : Does σ (List W) := do
  let n ← G.linesOf words
  let side ← G.not (← entry payload 10)
  let borrow ← G.not (← entry payload 9)
  G.wires (← G.foldShort (← G.line k words [(payload.take 9 ++ [side], 1023), ([borrow], 1)]) 11) n
/-- The 20 low digits of the fold, for key generation. -/
def keyBits (k : Code) (words : List (List W)) : Does σ (List W) := do
  let n ← G.linesOf words
  G.wires (← G.foldLong (← G.line k words []) 20) n
end Gates

/-! ## Claims -/
/-- **The code follows these steps**, for each code of the table, on words of at most 32 digits. -/
def LinesFollow : Prop := ∀ (C σ W S : Type) (I : gates.Gates C W S) (G : Gates σ W S) R, Tracks I G R → ∀ c s, R c s →
  (∀ digits : Slice W, Follows (lines.flag I c digits) (G.flag digits.val s) (fun x y => x.1 = y.1 ∧ x.2.val = y.2) R) ∧
  ∀ code k, IsCode code k → k.Known → ∀ words : Slice (alloc.vec.Vec W), (∀ x ∈ words.val, x.val.length ≤ 32) →
    let all := columnsOf words.val
    (∀ J, Follows (lines.nonce I J c code words) (G.nonce k all s) (fun x y => x.digits.val = y.1 ∧ x.top.val = y.2) R) ∧
    Follows (lines.rounding I c code words) (G.rounding k all s) (fun x y => x.w1.val = y.1 ∧ x.flag = y.2.1 ∧ x.payload.val = y.2.2) R ∧
    (∀ further : Slice (alloc.vec.Vec W × U32), further.val.length ≤ 32 → Follows (lines.digit I c code words further)
      (G.digit k all (further.val.map fun x => (x.1.val, x.2.val)) s) (fun x y => x.digits.val = y.1 ∧ x.top.val = y.2) R) ∧
    (∀ payload : Slice W, Follows (lines.mask I c code words payload) (G.mask k all payload.val s) Lists R) ∧
    Follows (lines.key_bits I c code words) (G.keyBits k all s) Lists R

namespace Reading
variable {σ W S : Type} (V : Reading σ W S)
/-- The bits of some vectors, or of public vectors, in lane l. -/
def row (x : List W) (l i : ℕ) : Bit := x[i]?.elim 0 (V.val · l)
def shownRow (x : List S) (l i : ℕ) : Bit := x[i]?.elim 0 (V.shown · l)
/-- There are this many vectors, or public vectors, each with n lanes. -/
def All (u : V.World) (n size : ℕ) (x : List W) : Prop := x.length = size ∧ ∀ w ∈ x, V.Has u w n
def AllShown (u : V.World) (n size : ℕ) (x : List S) : Prop := x.length = size ∧ ∀ p ∈ x, V.Shows u p n
/-- The words of the code k have width digits on n lanes. -/
def Words (u : V.World) (k : Code) (n width : ℕ) (words : List (List W)) : Prop :=
  k.Known ∧ k.lines ∣ n ∧ words.length = k.words ∧ ∀ x ∈ words, V.All u n width x
/-- The line in lane l: the row of the code on the numbers that were entered, plus the offset. It is not negative. -/
def line (k : Code) (n width : ℕ) (words : List (List W)) (l : ℕ) : ℕ :=
  (k.row n (fun w i => (num width (V.row (words.getD w []) i) : ℤ)) l + k.offset width).toNat
end Reading

/-- The first two steps of the rounding of the model, in the form for the code k. -/
def mid (k : Code) (T : ℕ) : Mid :=
  if k = .leaders 1 then firstStepsOne (bit T) else firstSteps (max 2 ((k.top 23).size - 23)) (bit T)

/-- **The circuits return, and give the forms of the model** on each lane, at a price of at most 1,600 (n + 1,024) each. -/
def LinesHold : Prop := ∀ (σ W S : Type) (G : Gates σ W S) (V : Reading σ W S), Clear G V → ∀ u n,
  (∀ digits, V.All u n 20 digits → V.Gives (40 * (n + 1024)) u (G.flag digits) fun r u' =>
    V.Has u' r.1 n ∧ r.2 = digits.take 9 ++ digits.drop 19 ∧ V.Each u' n fun l => V.val r.1 l = agree (V.row digits l) 9 19) ∧
  (∀ k words, V.Words u k n 23 words → let T := V.line k n 23 words
    V.Gives (1200 * (n + 1024)) u (G.nonce k words) (fun r u' => V.All u' n 20 r.1 ∧ V.AllShown u' n 3 r.2 ∧
      V.Each u' n fun l => NonceFits k.gap (T l) (num 3 (V.shownRow r.2 l)) (V.row r.1 l)) ∧
    (V.Tops u n → V.Gives (1400 * (n + 1024)) u (G.rounding k words) (fun r u' => V.All u' n 4 r.1 ∧ V.Has u' r.2.1 n ∧ V.All u' n 11 r.2.2 ∧
      V.Each u' n fun l => let x := mid k (T l)
        (∀ i < 4, V.row r.1 l i = x.w1 x.z i) ∧ V.val r.2.1 l = x.flag ∧ (∀ i < 11, V.row r.2.2 l i = x.pay x.z i) ∧
        ∀ w : Fq, (if k = .leaders 1 then ∃ r < q, num 23 (V.row (words.getD 1 []) l) = r + 8191 ∧ (T l : Fq) - 8191 = 4190208 - 16 * w
          else (T l : Fq) = 4190208 - 16 * w) → x.Fits x.z w) (·.1)) ∧
    V.Gives (1200 * (n + 1024)) u (G.keyBits k words) fun r u' => V.All u' n 20 r ∧
      V.Each u' n fun l => T l / 2 ^ 23 ≤ 126 ∧ ∀ i < 20, V.row r l i = foldQ (bit (T l)) i) ∧
  ∀ k words, V.Words u k n 10 words → let T := V.line k n 10 words
    (∀ further : List W, further.length ≤ 10 → (∀ w ∈ further, V.Has u w n) →
      V.Gives (1300 * (n + 1024)) u (G.digit k words (if further = [] then [] else [(further, 2 ^ further.length - 1)])) fun r u' =>
        V.All u' n 6 r.1 ∧ V.AllShown u' n 4 r.2 ∧ V.Each u' n fun l => let t := T l + num further.length (V.row further l)
          t / 2 ^ 10 ≤ 19 ∧ (∀ i < 6, V.row r.1 l i = bit (fold 10 3 t) i) ∧ ∀ i < 4, V.shownRow r.2 l i = bit (fold 10 3 t) (6 + i)) ∧
    ∀ payload, V.All u n 11 payload → V.Gives (1600 * (n + 1024)) u (G.mask k words payload) fun r u' => V.All u' n 11 r ∧
      V.Each u' n fun l => let x := V.row payload l
        let t := T l + payNumber x + (1 + x 9).val
        t / 2 ^ 10 ≤ 19 ∧ ∀ i < 11, V.row r l i = bit (fold 10 3 t) i

/-- **A line is the row of its residues plus the offset**, modulo any m. -/
def LinesTie : Prop := ∀ (σ W S : Type) (V : Reading σ W S) k n width words l (m : ℕ), k.Known → k.lines ∣ n → l < n →
  (V.line k n width words l : ZMod m) = k.row n (fun w i => (num width (V.row (words.getD w []) i) : ZMod m)) l + k.offset width

end Refine.Yedoma
