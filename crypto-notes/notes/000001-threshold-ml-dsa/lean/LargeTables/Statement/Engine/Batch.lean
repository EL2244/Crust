import LargeTables.Statement.Engine.Program

/-! # The engine for large groups: one batch at one party

What a party computes from its drafts, its slices and its view: points, the terms that it sends, the rows, and the claim of the check
(sections 2 and 3 of proofs/seed-engine-large.md). All holders send at each place, so weights run over all holders. A message modulo 2^m is sent times
2^(n - m), which holds the same digits. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped TensorProduct

namespace Setting
variable (G : Setting)
/-- An element of each check ring. -/
abbrev Ver := (ρ : G.Rg) → G.Λ ρ
/-- The coins of one call of the hash: for each ring α, α' and ζ. -/
abbrev Coins := (ρ : G.Rg) → ((G.A → G.Λ ρ) × (G.B → G.Λ ρ)) × G.Λ ρ
/-- The public replies: the notes, a level, the list of the test of form with Open, and Blind. -/
inductive Pub
  | notes (n : G.H → G.Mac) | level (e : (ρ : G.Rg) → Fin 14 → G.Λ ρ)
  | opened (points : G.H → G.Ver) (y : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) | blind (e : G.Ver)
/-- The public replies so far, each with its coins. -/
abbrev Seen := List (G.Pub × G.Coins)
/-- A claim ∑_s T⟨X^(s)(a_s), Y(a_s)⟩ = ∑_s Z_s(a_s), on the points of one party. -/
structure Claim (ρ : G.Rg) where (X : G.σ → ℕ → (G.kind ρ).Wide) (Y : ℕ → (G.kind ρ).Wide) (Z : G.σ → G.Λ ρ)
/-- A product in a row, tr(θ (x y)(a_s)), as θ, s and the points of x and y. -/
abbrev Summand (ρ : G.Rg) := G.P ρ × G.σ × G.P ρ × G.P ρ

variable {G} {ρ : G.Rg}
/-- The weight L_{j,s}. -/
def weight (ρ : G.Rg) (j : G.H) (s : G.σ) : G.P ρ := (G.kind ρ).pts.weight ((G.kind ρ).slots.a s) univ j
/-- α_a α'_b, or α_a alone. -/
def Coins.weigh (c : G.Coins) (a : G.A × Option G.B) : G.Λ ρ := (c ρ).1.1 a.1 * (a.2.map (c ρ).1.2).getD 1
/-- The coins of reply i, counted from the notes, which are reply 0. -/
def Seen.coins (v : G.Seen) (i : ℕ) : G.Coins := (v[i]?.map (·.2)).getD 0
/-- The value at z of the list of degree d with the points y at the holders that are shown. -/
def listAt (ρ : G.Rg) (d : ℕ) (y : G.H → G.Ver) (z : G.P ρ) : G.Λ ρ := ∑ l ∈ G.shown d, (G.kind ρ).pts.weight z (G.shown d) l • y l ρ
/-- The two factors of a term. -/
def Term.factors (y : G.Pts) : G.Term ρ → G.P ρ × G.P ρ
  | .prod a b => (a.at (y ρ <| .prog ·), b.at (y ρ <| .prog ·))
  | .lifted l c => (c • y ρ (.iota l), y ρ (.seed l) - y ρ (.root l))
/-- The point of a form. -/
def Form.at (φ : G.Form ρ) (y : G.Pts) : G.P ρ := (φ.map fun t => (t.factors y).1 * (t.factors y).2).sum

namespace Program
variable (P : G.Program)
/-- The number of levels. -/
def height : ℕ := P.rings.sup fun ρ => (P.blocks ρ).length
/-- The shape of a wire. -/
def held : G.Held ρ → (G.kind ρ).Shape
  | .prog x => P.shape ρ x | .seed _ | .root _ | .iota _ => G.laned ρ | .blind _ => G.plain ρ | .last _ => ⟨{G.base}, 0⟩ | _ => ⟨univ, 0⟩
/-- The round in which a wire takes its slice, or zero if it takes none. -/
def slice : G.Held ρ → ℕ
  | .prog x => match P.role ρ x with | .drawn | .chosen _ => 1 | .kept r => r | _ => 0
  | .seed l => if (P.lift ρ l).isSome then 1 else 0
  | .root l | .iota l => P.liftRound l
  | .level i n _ => if ρ ∈ P.rings ∧ ∃ m : Fin 14, m.val < 2 * (P.blocks ρ).getD i 0 - 2 ∧ (G.nodeAt m).1 = n then 1 else 0
  | _ => if ρ ∈ P.rings then 1 else 0
/-- 2^(n - m) for a lift modulo 2^m. -/
def gap (l : G.Lift ρ) : G.V ρ := 2 ^ ((G.down ρ l).n - ((P.lift ρ l).map (·.m)).getD 0)
/-- **The points of j:** draft plus slice, the slice alone for the two wires that a lift returns, and the points of given wires. -/
def points (j : G.H) (d : G.Drafts) (given : (ρ : G.Rg) → G.Wire ρ → G.P ρ) (slices : G.Pts) : G.Pts := fun ρ => fun
  | .prog x => match P.role ρ x with
    | .idle => 0
    | .stored _ | .carried .. => given ρ x
    | .known y => ∑ s, (G.kind ρ).slots.basis s ((G.kind ρ).pts.x j) * y s
    | .parity ρ' l h => h ▸ (G.down ρ' l).red (d.1 ρ' (.seed l) + slices ρ' (.seed l) + slices ρ' (.root l))
    | _ => d.1 ρ (.prog x) + slices ρ (.prog x)
  | .root l => slices ρ (.root l)
  | .iota l => slices ρ (.iota l)
  | x => d.1 ρ x + slices ρ x

/-! ## The places of round r -/
section Places
variable (j : G.H) (d : G.Drafts) (y : G.Pts) (r : ℕ)
/-- By elements: the form less the draft of its cover. -/
def veiled (ρ : G.Rg) (t : G.Cover ρ) : G.P ρ := ((P.cover ρ t).map fun c => if c.1 = r then Form.at c.2 y - d.2.1 ρ (.prog t) else 0).getD 0
/-- By values: the weighted terms less the weighted draft of the mask, before the pads. -/
def valued (ρ : G.Rg) (v : G.Value ρ) : Option (G.V ρ) := (P.value ρ v).bind fun u => match u.how with
  | .values l => if P.round u.wire = r then some ((l.map fun t => t.1 * (G.kind ρ).out (weight ρ j t.2.1.1 * Form.at [t.2.2] y) t.2.1.2).sum -
      (G.kind ρ).out (weight ρ j u.pos.1 * d.1 ρ (.prog u.wire)) u.pos.2) else none
  | .elements _ => none
/-- A lift: the form plus the draft of its cover, and the square less the draft of a zero cover. -/
def lifted (ρ : G.Rg) (l : G.Lift ρ) : G.P G.bit × G.P ρ := ((P.lift ρ l).map fun u => if u.round = r then
  ((u.form.map fun φ => Form.at φ y + d.2.2 ρ l).getD 0, P.gap l • (y ρ (.seed l) ^ 2 + y ρ (.seed l) - d.2.1 ρ (.square l))) else 0).getD 0
end Places

/-! ## The check -/
/-- The row over bits of a lift. -/
def bitsRow (y : G.Pts) (l : G.Lift ρ) (a : G.Pos G.bit) : List (G.Summand G.bit) := let θ := (G.kind G.bit).lane a.2
  ((P.lift ρ l).map fun u => match u.form with
    | some φ => (θ, a.1, (G.down ρ l).red (y ρ (.seed l) + y ρ (.root l)), 1) :: φ.map fun t => (θ, a.1, t.factors y)
    | none => [(θ, a.1, (G.down ρ l).red (y ρ (.root l)), 1)]).getD []
/-- The products of a row. -/
def row (y : G.Pts) : G.Row ρ → List (G.Summand ρ)
  | .value v => ((P.value ρ v).map fun u => (-(G.kind ρ).lane u.pos.2, u.pos.1, y ρ (.prog u.wire), 1) ::
      (P.reads u.how).map fun t => (t.1 • (G.kind ρ).lane t.2.1.2, t.2.1.1, t.2.2.factors y)).getD []
  | .guard x i => if P.slice x = 0 ∨ (P.held x).guards i = 0 then [] else (P.held x).used.toList.map fun s => ((P.held x).guards i s, s, y ρ x, 1)
  | .square l a => if P.liftRound l = 0 then [] else
      [(P.gap l • (G.kind ρ).lane a.2, a.1, y ρ (.root l) - y ρ (.seed l), y ρ (.root l) + y ρ (.seed l) + 1)]
  | .inverse l a => if P.liftRound l = 0 then [] else
      [(P.gap l • (G.kind ρ).lane a.2, a.1, y ρ (.iota l), 1 + 2 * y ρ (.root l)), (P.gap l • (G.kind ρ).lane a.2, a.1, 1, 1)]
  | .bits _ l h a => (h ▸ P.bitsRow y l : G.Pos ρ → List (G.Summand ρ)) a
  | .further e => (P.further ρ e).map fun t => (t.1 • (G.kind ρ).lane t.2.1.2, t.2.1.1, t.2.2.factors y)
/-- The value of a row, on the values w of all wires by slot. -/
def rowValue (w : G.σ → G.Pts) (z : G.Row ρ) : G.V ρ :=
  ∑ s, ((P.row (w s) z).map fun t => if t.2.1 = s then (G.kind ρ).tr (t.1 * t.2.2.1 * t.2.2.2) else 0).sum
/-- The first claim, for the coins c of the notes. An entry sums the weighted left factors of its products. -/
def first (ρ : G.Rg) (y : G.Pts) (c : G.Coins) : G.Claim ρ where
  X s n := (∑ z, ((P.row y z).zipIdx.map fun t => if P.entry ρ z t.2 = n ∧ t.1.2.1 = s then
      (c.weigh (P.pair ρ z) * P.scale ρ z) ⊗ₜ (t.1.1 * t.1.2.2.1) else 0).sum) + if n = P.atX ρ then (G.kind ρ).join (y ρ <| .x₀ ·) else 0
  Y n := (((P.lead ρ n).bind fun z => (P.row y z.1)[z.2]?).map fun t => (G.kind ρ).right t.2.2.2).getD 0 +
    if n = P.atY ρ then (G.kind ρ).join (y ρ <| .y₀ ·) else 0
  Z := 0
/-- The mask of node m + 1 at level i, counted from 0. -/
def mask (ρ : G.Rg) (y : G.Pts) (i : ℕ) (m : Fin 14) : G.Λ ρ :=
  if h : i < G.top then (G.kind ρ).glue (y ρ <| .level ⟨i, h⟩ (G.nodeAt m).1 ·) else 0
/-- The claim after i levels. A mask joins Z in its slot, and a reply in slot 1. -/
def folded (ρ : G.Rg) (y : G.Pts) (v : G.Seen) : ℕ → G.Claim ρ
  | 0 => P.first ρ y (v.coins 0)
  | i + 1 =>
    let c := folded ρ y v i; let k := G.kind ρ; let b := (P.blocks ρ).getD i 0; let B := ((P.blocks ρ).drop (i + 1)).prod; let ζ := (v.coins (i + 1) ρ).2
    let e : Fin 14 → G.Λ ρ := match v[i + 1]? with | some (.level e, _) => e ρ | _ => 0
    ⟨fun s => k.fold b B (c.X s) ζ, k.fold b B c.Y ζ, fun s => lag k.node (2 * b - 1) 0 ζ * c.Z s + ∑ m : Fin 14 with m.val < 2 * b - 2,
      (lag k.node (2 * b - 1) (m + 1) ζ - if m.val + 1 < b then lag k.node (2 * b - 1) 0 ζ else 0) *
        ((if (G.nodeAt m).2 = s then mask ρ y i m else 0) + if s = G.base then e m else 0)⟩
/-- The claim after the last level. -/
def final (ρ : G.Rg) (y : G.Pts) (v : G.Seen) : G.Claim ρ := P.folded ρ y v (P.blocks ρ).length
section Terms
variable (j : G.H) (y : G.Pts) (v : G.Seen)
/-- The terms of level i, before the pads. -/
def levelTerm (i : ℕ) (ρ : G.Rg) (m : Fin 14) : Option (G.Λ ρ) :=
  let c := P.folded ρ y v i; let k := G.kind ρ; let b := (P.blocks ρ).getD i 0; let B := ((P.blocks ρ).drop (i + 1)).prod
  if ρ ∈ P.rings ∧ m.val < 2 * b - 2 then some (∑ s, k.T (k.right (weight ρ j s) *
    ∑ n ∈ range B, k.fold b B (c.X s) (k.node (m + 1)) n * k.fold b B c.Y (k.node (m + 1)) n) - weight ρ j (G.nodeAt m).2 • mask ρ y i m) else none
/-- The wire enters the test of form, as it is or raised to the degree f'. -/
def Tested (x : G.Held ρ × Bool) : Prop := P.slice x.1 ≠ 0 ∧ (∀ t, x.1 ≠ .form t) ∧ (x.2 → (P.held x.1).deg G.f < G.f')
/-- The point of y = b_y + ∑ α α' x. -/
def formPoint (c : G.Coins) : G.Ver := fun ρ => if ρ ∈ P.rings then (G.kind ρ).glue (y ρ <| .form ·) + ∑ x with P.Tested x,
  ((if x.2 then (G.kind ρ).pts.x j ^ (G.f' - (P.held x.1).deg G.f) else 1) * y ρ x.1) • (c.weigh (P.formPair ρ x) * P.formScale ρ x) else 0
/-- Open: Y less the draft of its zero cover. -/
def openTerm (d : G.Drafts) (ρ : G.Rg) : (G.kind ρ).Wide :=
  if ρ ∈ P.rings then (P.final ρ y v).Y 0 - (G.kind ρ).join (d.2.1 ρ <| .opened ·) else 0
/-- The point of μ_*. -/
def lastPoint : G.Ver := fun ρ => if ρ ∈ P.rings then (G.kind ρ).glue (y ρ <| .last ·) else 0
/-- Blind, before the pads, on the reply o to Open. -/
def blindTerm (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) (ρ : G.Rg) : G.Λ ρ := let k := G.kind ρ; let c := P.final ρ y v
  k.T (k.join (y ρ <| .blind ·) * ∑ s, k.right (weight ρ j s) * (o ρ s * c.X s 0 - k.eps * c.Z s ⊗ₜ 1)) - weight ρ j G.base • P.lastPoint y ρ
end Terms
end Program
end Setting
end LargeTables
