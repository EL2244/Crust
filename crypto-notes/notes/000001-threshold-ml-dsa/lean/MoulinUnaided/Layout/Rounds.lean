import MoulinUnaided.Layout.Values
/-! # The round and place of each opening, the tests, and the layout of each task -/
open Moulin.Engine Moulin.Proof
noncomputable section
namespace MoulinUnaided.Layout
open Classical Finset Function MoulinUnaided.Box Shared.Games
open Moulin.Engine (Form Cell Heard Layout OnePolynomial)
variable (P : Placing) (V : View)

/-- The round in which a comparison starts, and its place among the comparisons. -/
def Cmp.at : Cmp → ℕ × List ℕ
  | .th i j => (5, [Tn.no i, j]) | .good (.try i c) => (5, [Tn.no i, 13 + c]) | .good (.key c) => (5, [c])
  | .cap x s => (12, [2 * x + s])
/-- The place of a number. -/
def NumId.no : NumId → List ℕ
  | .U i j => [Tn.no i, j] | .cand (.try i c) => [Tn.no i, 12 + c] | .cand (.key c) => [c]
/-- The round of the tie to mask `i` of a row, or 0 if it has none, and its place there. -/
def RowId.at (k : Kind) : RowId → ℕ → ℕ × List ℕ
  | .tag, i => (if k = .keygen then 7 else 4, [if k = .keygen then 0 else if k = .reshare then 4 else 2, i])
  | .key b, i => if i < 3 then (0, []) else if i < 6 then (4, [if k = .reshare then 3 else 1, b, i]) else (5, [0, b, i])
  | .tie g, i => if i < 1280 then (if k = .keygen then 6 else 4, [if k = .keygen then 0 else 2, g, i]) else (0, [])
  | .bits, i => (17, [1, i])
  | .tz x, i => (6, [1, x.1, x.2, i])
  | .gate t, i => if i < 2816 then (6, [0, Tn.no t, i]) else if i < 3072 then (7, [0, Tn.no t, i])
      else if i < 3200 then (4, [5, Tn.no t, i]) else (11, [0, Tn.no t])
  | .cell t, i => (11, [1, Tn.no t, i])
  | .cover t g, _ => if g.val < 3 then (0, []) else (4, [6, Tn.no t, g])
  | _, _ => (0, [])
/-- The place of a comparison's step in round `n`. -/
def roundItem (k : Kind) (n : ℕ) : ℕ :=
  if k = .keygen then (if n = 5 ∨ n = 7 then 2 else if n = 6 then 3 else 0) else if n = 5 then 2 else if n ≤ 7 then 1 else 0
/-- The set `T` as a number. -/
def bitsOf (T : Finset (Fin 7)) : ℕ := ∑ j ∈ T, 2 ^ j.val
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
/-- The number of a trit. -/
def tritNo (i : Trit) : ℕ := i.1.elim (·.val) (1280 + ·.val) + 2816 * i.2
/-- The place of an opening in its round, as Table 6 of specs/moulin-unaided-engine.md orders them. -/
def Lab.place (k : Kind) : Lab → List ℕ
  | .tie (.key r u l) => let c := P.spot (.mask (.key r u 0)); [if k.Deals then 1 else 0, c.1, c.2, l]
  | .tie (.mask r i) => (r.at k i).2
  | .tie (.blind (.pair n i)) => (if k = .keygen then 5 else 7) :: n.no ++ [i.val]
  | .tie (.blind (.round c r j s)) => roundItem k (c.at.1 + r) :: c.at.2 ++ [j.val, s.val]
  | .tie (.blind (.join i c T)) => (joinOf T).elim [] fun j =>
      [if j.1 = {3, 4, 5, 6} then 2 else 3, Tn.no i, c, if j.1 = {1, 2} then 1 else 0, bitsOf (T ∩ j.1), bitsOf (T ∩ j.2)]
  | .tie (.blind (.gram i)) => [1, i]
  | .tie (.left (.gm b i)) => [2, b, i, 0] | .tie (.right (.gm b i)) => [2, b, i, 1]
  | .tie (.tw i) => [2, tritNo i] | .cube i => [0, tritNo i]
  | .tie (.left (.lc b g)) => [4, b, g, 0] | .tie (.right (.lc b g)) => [4, b, g, 1]
  | .tie (.sg b g) => [1, b, g]
  | .tie (.copy σ x) => let c := P.spot (.mask (.copy σ x)); [3, c.1, c.2]
  | .good (.try i c) => [Tn.no i, c] | .good (.key c) => [c]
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
/-- A family as a list, in one fixed numbering. -/
def listed {ι α : Type} [Fintype ι] (f : ι → α) : List α := List.ofFn (f ∘ (Fintype.equivFin ι).symm)
/-- The outputs: the values opened from round 4 on and the shared outputs. -/
def View.outs : Results := ⟨listed V.sh, listed (P.form V.k ∘ V.held)⟩

variable {G : Moulin.Engine.Setup}
/-- The last round of openings. -/
def Kind.last : Kind → ℕ | .keygen => 17 | .batch _ => 11 | .reshare => 5
/-- The rounds of openings with their tests. -/
def steps (dst : Option ℕ) : (f n : ℕ) → View → Rounds G (Option Results)
  | 0, _, V => .done (some (V.outs P))
  | f + 1, n, V => let l := V.order P n
    .step false (n = 4 && dst.isSome) (l.map (P.form V.k ∘ V.told)) fun h => let V' := V.hear l h.v
      if (n = 4 → ∀ ρ ∈ dst, OnePolynomial ρ (fun l => V'.sh (.Y l)) h.y) ∧ (n = 10 → V'.Goods) ∧ (n = 5 → V'.Cubes) then steps dst f (n + 1) V'
      else .done none
/-- The places of the key vector, its MAC key and its tags, in order. -/
def spotAt (i : Fin 5895) : Box.Spot :=
  if h : i.val < 2946 then .inl (⟨i / 3, by omega⟩, .ofNat 3 i) else if i.val < 2949 then .inr (.inl (.ofNat 3 i))
  else .inr (.inr (⟨(i - 2949) / 3, by omega⟩, .ofNat 3 i))
/-- The number of such a place. -/
def spotNo : Box.Spot → Fin 5895
  | .inl x => ⟨3 * x.1 + x.2, by omega⟩ | .inr (.inl l) => ⟨2946 + l, by omega⟩ | .inr (.inr x) => ⟨2949 + 3 * x.1 + x.2, by omega⟩
/-- The layout of a task, for the parameter row `r`. -/
def Placing.layout (k : Kind) (r : Moulin.Proof.Row) (dst : Option ℕ) : Layout G where
  cts := P.cts
  pairs := P.pairs
  base p := P.spot (k.base (p.map spotAt id))
  shown p c := ∃ s, s.Uses k ∧ P.at k (.sign s) = (p, c)
  run cells g := let V : View := ⟨k, r, fun s => uncurry cells (P.at k (.sign s)), fun l p => g l (spotNo p), 0⟩
    if V.Squares then steps P dst (k.last - 3) 4 V else .done none
/-- The kind of an engine's task. -/
def kindOf (t : Moulin.Engine.Task G) : Kind := match t.kind with
  | .make _ => .keygen | .batch _ _ _ K => .batch (K / 4) | .hand .. => .reshare
/-- The committee of the share that the run writes or signs under. -/
def homeOf (t : Moulin.Engine.Task G) : ℕ := match t.kind with
  | .make ρ | .hand _ _ _ ρ => ρ | .batch _ home .. => home
/-- A layout for each task, with the row of the key's committee. The join with the scheme picks the row by the number of
signers. -/
def layoutOf (place : Kind → Placing) (cls : ℕ → Moulin.Proof.Class) (t : Moulin.Engine.Task G) : Layout G :=
  (place (kindOf t)).layout (kindOf t) (cls (homeOf t)).row t.to
end MoulinUnaided.Layout
