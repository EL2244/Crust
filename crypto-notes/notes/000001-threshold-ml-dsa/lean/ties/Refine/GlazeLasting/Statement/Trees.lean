import Rust.GlazeLastingTrees.Funs
import Refine.GlazeLasting.Statement.Code
import Refine.GlazeLasting.Statement.Sponges
/-! # Trees, and columns on punctured seeds (section 3 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (read)
open Glaze (Words64 Flow digest cshake)
open GlazeJoined (zeros)

namespace Trees
/-! ## Trees -/

/-- name(c, l, i). -/
def title (c l i : ℕ) : ℕ := c + 2 ^ 8 * l + 2 ^ 16 * i
/-- The prefixes of the four streams on a list of trees. -/
structure Names where (node mark pad check : Bytes)
def names (sid : Bytes) (grower holder use : ℕ) : Names := let tf := [sid, le 1 grower ++ le 1 holder ++ le 1 use]
  ⟨prefixOf "glaze-lasting/node" tf, prefixOf "glaze-lasting/mark" tf, prefixOf "glaze-lasting/level-pad" tf, prefixOf "glaze-lasting/tree-check" tf⟩
def sessionLabel (store sid : Bytes) (prover verifier : ℕ) : Bytes := prefixOf "glaze-lasting/session-leaf" [store, sid, le 1 prover ++ le 1 verifier]
def setupLabel (sid : Bytes) (prover verifier : ℕ) : Bytes := prefixOf "glaze-lasting/setup-leaf" [sid, le 1 prover ++ le 1 verifier]

section
variable (N : Names) (c : ℕ)
/-- Node i of level l + 1 of tree c, from its parent. -/
def child (l i : ℕ) (parent : Bytes) : Bytes := read (turbo N.node (title c l (i / 2)) parent) (32 * (i % 2)) 32
/-- Node i of level l below a root. -/
def node (root : Bytes) : ℕ → ℕ → Bytes
  | 0, _ => root
  | l + 1, i => child N c l i (node root l (i / 2))
/-- The same at a holder of a tree of depth b. It lacks the node on the way to its digit, and its path gives the node beside it. -/
def known (b digit : ℕ) (path : Bytes) : ℕ → ℕ → Bytes
  | 0, _ => zeros 32
  | l + 1, i => let on := digit / 2 ^ (b - (l + 1))
    if i = on then zeros 32 else if i = on ^^^ 1 then (path.drop (32 * l)).take 32 else child N c l i (known b digit path l (i / 2))
end

/-- Word j of a stream. Each block of 136 bytes holds eight words of 132 bits. -/
def word (f : Flow) (j : ℕ) : ℕ :=
  number (read f (136 * (j / 8) + 16 * (j % 8)) 16) + 2 ^ 128 * (number (read f (136 * (j / 8) + 128) 8) / 2 ^ (4 * (j % 8)) % 16)
/-- The residue at place p of leaf x of column c: word p + 1, or the spare if that is not below Q. -/
def residue (label : Bytes) (b c x : ℕ) (leaf : Bytes) (p : ℕ) : ZQ :=
  let f := turbo label (title c b x) leaf; if word f (p + 1) < Q then word f (p + 1) else word f 0

/-! ## Columns -/

/-- What lasts at a prover and at a verifier, and the places of one label at a prover. -/
structure Prover where
  names : Names
  depth : ℕ
  roots : Bytes
  tags : List Cols
structure Verifier where
  names : Names
  depth : ℕ
  digits : List ℕ
  paths : Bytes
  keys : List Cols
structure Fresh where (values tags : List Cols)

/-- The sums over all leaves, for a label and a count of places. -/
structure Fns where
  drawn : Prover → Bytes → ℕ → Fresh
  keyed : Verifier → Bytes → ℕ → List Cols
def text : Fns where
  drawn P label n :=
    let r (c : Fin 31) x := residue label P.depth c x (node P.names c ((P.roots.drop (32 * c)).take 32) P.depth x)
    ⟨(List.range n).map fun p c => ∑ x ∈ range (2 ^ P.depth), r c x p, (List.range n).map fun p c => ∑ x ∈ range (2 ^ P.depth), x * r c x p⟩
  keyed V label n := (List.range n).map fun p c => let Δ := V.digits[c.val]!
    ∑ x ∈ (range (2 ^ V.depth)).erase Δ, ((Δ : ZQ) - x) * residue label V.depth c x (known V.names c V.depth Δ (V.paths.drop (32 * V.depth * c)) V.depth x) p

/-- Rows take the places from first on, and each sends its 31 differences. -/
def Fresh.putRows (F : Fresh) (first : ℕ) (R : List Cols) : Fresh × List ZQ :=
  (⟨F.values.take first ++ R ++ F.values.drop (first + R.length), F.tags⟩,
    (List.range R.length).flatMap fun r => List.ofFn (R[r]! - F.values[first + r]!))
/-- A cover with the sum t takes a place, and sends its differences at the columns 22 to 30. -/
def Fresh.putCover (F : Fresh) (place : ℕ) (t : ZQ) : Fresh × List ZQ := let M := Code.complete (List.ofFn F.values[place]!) t
  (⟨F.values.set place M, F.tags⟩, (List.ofFn (M - F.values[place]!)).drop 22)
def Verifier.digit (V : Verifier) : Cols := fun c => V.digits[c.val]!
/-- A key gains digit times difference. -/
def Verifier.takeRows (V : Verifier) (K : List Cols) (first : ℕ) (d : List ZQ) : List Cols := K.mapIdx fun p k =>
  if first ≤ p ∧ p < first + d.length / 31 then k + V.digit * fun c : Fin 31 => d[31 * (p - first) + c.val]! else k
def Verifier.takeCover (V : Verifier) (K : List Cols) (place : ℕ) (d : List ZQ) : List Cols :=
  K.set place (K[place]! + V.digit * fun c : Fin 31 => if c.val < 22 then (0 : ZQ) else d[c.val - 22]!)
/-- digit R - key. -/
def Verifier.expected (V : Verifier) (R K : Cols) : Cols := V.digit * R - K
/-- H_sums. -/
def sums (context : Bytes) (prover verifier : ℕ) (t : List Cols) : Bytes :=
  digest cshake "glaze-lasting/sums" (context :: (le 1 prover ++ le 1 verifier) :: t.map fun x => packZ (List.ofFn x))

/-! ## Rust's values as those of the text -/

def IsNames (n : trees.Names) (N : Names) : Prop := IsPrefix n.node N.node ∧ IsPrefix n.mark N.mark ∧ IsPrefix n.pad N.pad ∧ bytes n.check.val = N.check
/-- There are 31 trees, of one depth from 2 to 11. -/
structure IsProver (p : columns.Prover) (P : Prover) : Prop where
  (names : IsNames p.names P.names) (depth : p.depth.val = P.depth ∧ 2 ≤ P.depth ∧ P.depth ≤ 11)
  (roots : bytes p.roots.val = P.roots ∧ P.roots.length = 32 * 31) (tags : IsTable p.tags P.tags)
structure IsVerifier (v : columns.Verifier) (V : Verifier) : Prop where
  (names : IsNames v.names V.names) (depth : v.depth.val = V.depth ∧ 2 ≤ V.depth ∧ V.depth ≤ 11)
  (digits : nats v.held.digits.val = V.digits ∧ V.digits.length = 31 ∧ ∀ x ∈ V.digits, x < 2 ^ V.depth)
  (paths : bytes v.held.paths.val = V.paths ∧ V.paths.length = 32 * V.depth * 31) (keys : IsTable v.keys V.keys)
def IsFresh (f : columns.Fresh) (F : Fresh) : Prop := IsTable f.values F.values ∧ IsTable f.tags F.tags

/-- The calls of columns.rs on rows, covers and hashes, and the names. -/
class Laws : Prop where
  names : ∀ (sid : Std.Array U8 64#usize) (g h : Usize) (u : U8), trees.Names.new sid g h u ⦃ n => IsNames n (names (bytes sid.val) g.val h.val u.val) ⦄
  session : ∀ (st sid : Std.Array U8 64#usize) (p v : Usize),
    columns.session_label st sid p v ⦃ x => IsPrefix x (sessionLabel (bytes st.val) (bytes sid.val) p.val v.val) ⦄
  setup : ∀ (sid : Std.Array U8 64#usize) (p v : Usize), columns.setup_label sid p v ⦃ x => IsPrefix x (setupLabel (bytes sid.val) p.val v.val) ⦄
  putRows : ∀ f F (first : Usize) t R (out : alloc.vec.Vec zq.Zq) y, IsFresh f F → IsTable t R → first.val + R.length ≤ F.values.length → AreZ out.val y →
    y.length + 31 * R.length ≤ 2 ^ 32 → columns.Fresh.put_rows f first t out ⦃ r => IsFresh r.1 (F.putRows first.val R).1 ∧ AreZ r.2.val (y ++ (F.putRows first.val R).2) ⦄
  putCover : ∀ f F (place : Usize) z t (out : alloc.vec.Vec zq.Zq) y, IsFresh f F → place.val < F.values.length → IsZ z t → AreZ out.val y → y.length ≤ 2 ^ 32 →
    columns.Fresh.put_cover f place z out ⦃ r => IsFresh r.1 (F.putCover place.val t).1 ∧ AreZ r.2.val (y ++ (F.putCover place.val t).2) ⦄
  takeRows : ∀ v V (k : columns.Keys) K (first : Usize) (x : Slice zq.Zq) d, IsVerifier v V → IsTable k.keys K → AreZ x.val d → first.val + d.length / 31 ≤ K.length →
    columns.Verifier.take_rows v k first x ⦃ k' => IsTable k'.keys (V.takeRows K first.val d) ⦄
  takeCover : ∀ v V (k : columns.Keys) K (place : Usize) (x : Slice zq.Zq) d, IsVerifier v V → IsTable k.keys K → AreZ x.val d → place.val < K.length → 9 ≤ d.length →
    columns.Verifier.take_cover v k place x ⦃ k' => IsTable k'.keys (V.takeCover K place.val d) ⦄
  expected : ∀ v V r R k K, IsVerifier v V → IsCols r R → IsCols k K → columns.Verifier.expected v r k ⦃ a => IsCols a (V.expected R K) ⦄
  hash : ∀ (context : Slice U8) (p v : Usize) (s : Slice (Std.Array zq.Zq 31#usize)) t, context.length < 2 ^ 32 → List.Forall₂ IsCols s.val t → t.length < 2 ^ 32 →
    columns.hash context p v s ⦃ h => bytes h.val = sums (bytes context.val) p.val v.val t ⦄
  differ : ∀ (a : Std.Array U8 64#usize) (b : Slice U8), columns.differ a b ⦃ r => r.val = 0 ↔ bytes a.val = bytes b.val ⦄

/-- The two calls that expand all leaves, on up to 2^20 places. -/
class Expands (O : outParam Fns) : Prop where
  drawn : ∀ p P x label (n : Usize), IsProver p P → IsPrefix x label → n.val ≤ 2 ^ 20 → columns.Prover.draw p x n ⦃ f =>
    IsFresh f (O.drawn P label n.val) ∧ (O.drawn P label n.val).values.length = n.val ∧ (O.drawn P label n.val).tags.length = n.val ⦄
  keyed : ∀ v V x label (n : Usize), IsVerifier v V → IsPrefix x label → n.val ≤ 2 ^ 20 → columns.Verifier.draw v x n ⦃ k =>
    IsTable k.keys (O.keyed V label n.val) ∧ (O.keyed V label n.val).length = n.val ⦄

/-- **Rows, covers, keys and hashes are those of the text**, on the laws of residues, prefixes and rows. -/
def Claim : Prop := ∀ [Ext], Words64 → ∀ [Arith.Laws] [Sponges.Laws] [Code.Laws], Laws
/-- **Both ends expand their trees as the text does**, on the laws of residues and of sponges side by side. -/
def Sums : Prop := ∀ [Ext], Words64 → ∀ [Arith.Laws] [Sponges.Laws], Expands text
end Trees
end Refine.GlazeLasting
