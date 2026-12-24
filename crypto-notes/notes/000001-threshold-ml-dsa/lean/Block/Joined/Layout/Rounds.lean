import Block.Joined.Layout.Values
import MoulinUnaided.Layout.Outputs
/-! # The round and place of each opening, the tests, the public signs, and the layout of each task -/
open Moulin.Proof
noncomputable section
namespace Block.Joined.Layout
open Classical Finset Function MoulinUnaided.Box Shared.Games
open Moulin.Engine (OnePolynomial)
open MoulinBlock.Engine (Form Cell Heard Layout Rounds Results)
open MoulinTracked.Lines (p18)
export MoulinUnaided.Layout (listed unlisted spotAt spotNo bitsOf tritNo keyIx tieIx tzIx gateIx)
variable (P : Placing) (V : View)

/-- The round in which a comparison starts, and its place among the comparisons. -/
def Cmp.at : Cmp → ℕ × List ℕ
  | .th i j => (5, [i, j]) | .good (.try i c) => (5, [i, 13 + c]) | .good (.key c) => (5, [c])
  | .cap x s => (12, [2 * x + s])
/-- The place of a number. -/
def NumId.no : NumId → List ℕ
  | .U i j => [i, j] | .cand (.try i c) => [i, 12 + c] | .cand (.key c) => [c]
/-- The round of the tie to mask `i` of a row, or 0 if it has none, and its place there. -/
def RowId.at (k : Kind) : RowId → ℕ → ℕ × List ℕ
  | .tag, i => (if k = .keygen then 7 else 4, [if k = .keygen then 0 else if k = .reshare then 4 else 2, i])
  | .key b, i => if i < 3 then (0, []) else if i < 6 then (4, [if k = .reshare then 3 else 1, b, i]) else (5, [0, b, i])
  | .tie g, i => if i < 1280 then (if k = .keygen then 6 else 4, [if k = .keygen then 0 else 2, g, i]) else (0, [])
  | .bits, i => (17, [1, i])
  | .tz x, i => (6, [1, x.1, x.2, i])
  | .gate t, i => if i < 2816 then (6, [0, t, i]) else if i < 3072 then (7, [0, t, i])
      else if i < 3200 then (4, [5, t, i]) else (11, [0, t])
  | .cell t, i => (11, [1, t, i])
  | .cover t g, _ => if g.val < 3 then (0, []) else (4, [6, t, g])
  | _, _ => (0, [])
/-- The place of a comparison's step in round `n`. -/
def roundItem (k : Kind) (n : ℕ) : ℕ :=
  if k = .keygen then (if n = 5 ∨ n = 7 then 2 else if n = 6 then 3 else 0) else if n = 5 then 2 else if n ≤ 7 then 1 else 0
/-- The round in which the tie opens, or 0. -/
def Mask.round (k : Kind) : Mask → ℕ
  | .key _ u _ => if u.val = 0 then 0 else 4
  | .mask r i => (r.at k i).1
  | .blind (.round c r ..) => c.at.1 + r
  | .blind (.join _ _ T) => if Joins {3, 4, 5, 6} {0, 1, 2} T then 6 else 5
  | .blind (.gram _) => 7
  | .left (.gm ..) | .right (.gm ..) => 6
  | .sg .. => 5
  | _ => 4
/-- The round of each opening. -/
def Lab.round (k : Kind) : Lab → ℕ
  | .tie m => m.round k | .good _ => 10 | .o _ => 11 | .Y _ => 4 | .Δ _ => 17 | .cube _ => 5
/-- The place of an opening in its round, as Table 6 of specs/moulin-unaided-engine.md and Table 2 of specs/moulin-block.md order them. -/
def Lab.place (k : Kind) : Lab → List ℕ
  | .tie (.key r u l) => let c := P.spot (.mask (.key r u 0)); [if k.Deals then 1 else 0, c.1, c.2, l]
  | .tie (.mask r i) => (r.at k i).2
  | .tie (.blind (.pair n i)) => (if k = .keygen then 5 else 7) :: n.no ++ [i.val]
  | .tie (.blind (.round c r j s)) => roundItem k (c.at.1 + r) :: c.at.2 ++ [j.val, s.val]
  | .tie (.blind (.join i c T)) => (joinOf T).elim [] fun j =>
      [if j.1 = {3, 4, 5, 6} then 2 else 3, i, c, if j.1 = {1, 2} then 1 else 0, bitsOf (T ∩ j.1), bitsOf (T ∩ j.2)]
  | .tie (.blind (.gram i)) => [1, i]
  | .tie (.left (.gm b i)) => [2, b, i, 0] | .tie (.right (.gm b i)) => [2, b, i, 1]
  | .tie (.tw i) => [2, tritNo i] | .cube i => [0, tritNo i]
  | .tie (.left (.line l)) => [4, l, 0] | .tie (.right (.line l)) => [4, l, 1]
  | .tie (.sg v) => [1, v]
  | .tie (.copy γ σ x) => let c := P.spot (.mask (.copy γ σ x)); [3, c.1, c.2]
  | .good (.try i c) => [i, c] | .good (.key c) => [c]
  | .o x => [x] | .Y l => [0, l]
  | .Δ (.inl x) => [0, 3 * x.1 + x.2] | .Δ (.inr (.inl l)) => [0, 2946 + l] | .Δ (.inr (.inr x)) => [0, 2949 + 3 * x.1 + x.2]
/-- The session opens this value. A void attempt opens nothing in the last round. -/
def View.Shows : Lab → Prop
  | .tie m => m.Uses V.k ∧ m.round V.k ≠ 0 ∧ ∀ t i, m = .mask (.gate t) i ∧ i.val = 3200 ∨ (∃ j, m = .mask (.cell t) j) →
      (V.taken t).isSome
  | .good c => c.Uses V.k
  | .o _ | .Δ _ | .cube _ => V.k = .keygen
  | .Y _ => V.k.Deals
/-- The openings of round `n`, in order. -/
def View.order (n : ℕ) : List Lab :=
  (univ.filter fun x => V.Shows x ∧ x.round V.k = n).toList.mergeSort fun x y => x.place P V.k ≤ y.place P V.k
/-- The view after the reply `v` to the openings `l`. -/
def View.hear (l : List Lab) (v : List Moulin.Fp) : View := { V with sh := fun x => if x ∈ l then v.getD (l.idxOf x) 0 else V.sh x }

/-- The test on opened squares. -/
def View.Squares : Prop := ∀ s, s.Uses V.k → IsSquare (V.sq s) ∧ V.sq s ≠ 0
/-- The test on opened cubes. -/
def View.Cubes : Prop := V.k = .keygen → ∀ i, (∃ a, a ^ 3 = V.sh (.cube i)) ∧ V.sh (.cube i) ≠ 0
/-- The test on the bits of candidates. -/
def View.Goods : Prop := (∀ c, c.Uses V.k → V.sh (.good c) = 0 ∨ V.sh (.good c) = 1) ∧ (V.k = .keygen → 2 ≤ V.goods.length)
/-- The shared outputs: keys, masks and products of rows. -/
inductive Out
  | key (r : RowId) (l : Fin 3) | mask (r : RowId) (i : Fin r.size) | prod (r : RowId) (l : Fin 3) (i : Fin r.size)
  | mt (x : Fin 982 × Fin 3)
deriving Fintype
/-- The formula of each shared output. -/
def View.held : Out → Lin
  | .key r l => alpha r l
  | .mask r i => if r = .tag then 0 else cell (.mask r i)
  | .prod r l i => if r = .tag then 0 else V.rowProd r l i
  | .mt x => plain (.inl (.inr (.inr x)))
/-- The names of all public values: those that were opened, and the public signs by line and point. -/
abbrev Told := Lab ⊕ p18.Line × Fin 97
/-- The outputs: the public values, where a sign is 1 or 0, and the shared outputs. -/
def View.outs : Results := ⟨listed (Sum.elim V.sh (fun x => (V.pub x.1 x.2).toNat) : Told → Moulin.Fp), listed (P.form V.k ∘ V.held)⟩
/-- The opened values in a list of public values. -/
def opened (told : List Moulin.Fp) (x : Lab) : Moulin.Fp := unlisted told (.inl x : Told)
/-- The public signs in it. -/
def coinOf (told : List Moulin.Fp) : p18.Public := fun l k => unlisted told (.inr (l, k) : Told) = 1

/-- The direction, byte and bit of toss 1 that hold the public sign of line `l` at its point `k`. The line has the direction `a`
and the offsets `b` and `c`, as in `MoulinTracked.Lines.Profile.point`. -/
def signAt (l : p18.Line) (k : Fin 97) : Fin 18 × Fin 468025 × Fin 8 :=
  let m := if l < p18.skip.1 then l.val else l + p18.skip.2
  let a := m / 193 ^ 2; let b := m % 193 ^ 2 / 193; let c := m % 193 ^ 2 % 193
  (.ofNat _ a, .ofNat _ (25 * (193 * k + b) + c / 8), .ofNat _ c)
/-- The public signs in the streams `y`. A sign is `-1` if its bit is set. -/
def signsOf (y : MoulinBlock.Engine.Signs) : p18.Public := fun l k => let x := signAt l k; !(y x.1 x.2.1).val.testBit x.2.2
/-- The line and the point that read bit `j` of byte `i` in direction `a`, if there are such. -/
def lineAt (a : Fin 18) (i : Fin 468025) (j : Fin 8) : Option (p18.Line × Fin 97) :=
  let b := i.val / 25 % 193; let c := 8 * (i.val % 25) + j; let m := 193 ^ 2 * a + 193 * b + c
  if c < 193 ∧ (m < p18.skip.1 ∨ p18.skip.1 + p18.skip.2 ≤ m) then
    some (.ofNat 670400 (if m < p18.skip.1 then m else m - p18.skip.2), .ofNat 97 (i / 25 / 193))
  else none
/-- The streams `y` with the public signs `k` written into the bits that lines read. -/
def overwrite (k : p18.Public) (y : MoulinBlock.Engine.Signs) : MoulinBlock.Engine.Signs := fun a i =>
  ⟨Nat.ofBits fun j : Fin 8 => (lineAt a i j).elim ((y a i).val.testBit j) fun x => !k x.1 x.2, Nat.ofBits_lt_two_pow _⟩

variable {G : Moulin.Engine.Setup}
/-- The last round of openings. -/
def Kind.last : Kind → ℕ | .keygen => 17 | .block => 11 | .reshare => 5
/-- The rounds of openings with their tests. -/
def steps (dst : Option ℕ) : (f n : ℕ) → View → Rounds G (Option Results)
  | 0, _, V => .done (some (V.outs P))
  | f + 1, n, V => let l := V.order P n
    .step false (n = 4 && dst.isSome) (l.map (P.form V.k ∘ V.told)) fun h => let V' := V.hear l h.v
      if (n = 4 → ∀ ρ ∈ dst, OnePolynomial ρ (fun l => V'.sh (.Y l)) h.y) ∧ (n = 10 → V'.Goods) ∧ (n = 5 → V'.Cubes) then steps dst f (n + 1) V'
      else .done none
/-- The layout of a task, for the parameter row `r`. -/
def Placing.layout (k : Kind) (r : Moulin.Proof.Row) (dst : Option ℕ) : Layout G where
  block := k matches .block
  cts := P.cts
  pairs := P.pairs
  base p := P.spot (k.base (p.map spotAt id))
  shown p c := ∃ s, s.Uses k ∧ P.at k (.sign s) = (p, c)
  run cells g y := let V : View := ⟨k, r, fun s => uncurry cells (P.at k (.sign s)), fun l p => g l (spotNo p), signsOf y, 0⟩
    if V.Squares then steps P dst (k.last - 3) 4 V else .done none
/-- The kind of an engine's task. -/
def kindOf (t : MoulinBlock.Engine.Task G) : Kind := match t.kind with | .make _ => .keygen | .batch .. => .block | .hand .. => .reshare
end Block.Joined.Layout
