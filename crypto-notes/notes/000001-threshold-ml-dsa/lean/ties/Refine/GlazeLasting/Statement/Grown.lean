import Refine.GlazeLasting.Statement.Trees
/-! # The message of a tree, and its holder's side (section 3 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read)
open Glaze (Words64 strs)
open GlazeJoined (zeros cut)

def xor (a b : Bytes) : Bytes := List.zipWith (fun x y => .ofNat 256 (x.val ^^^ y.val)) a b
def xorAll (n : ℕ) (l : List Bytes) : Bytes := l.foldl xor (zeros n)
section
variable (N : Names) (b c : ℕ)
def mark (x : ℕ) (leaf : Bytes) : Bytes := read (turbo N.mark (title c b x) leaf) 0 64
def pad (l side : ℕ) (s : Bytes) : Bytes := read (turbo N.pad (title c l side) s) 0 32
def treeCheck (marks : List Bytes) : Bytes := read (turbo N.check (title c b 0) marks.flatten) 0 64
/-- The message of tree c. Transfer b c + l serves level l + 1, and holds a string for each side. -/
def message (root : Bytes) (strings : List (List Bytes)) : Bytes :=
  let marks := (List.range (2 ^ b)).map fun x => mark N b c x (node N c root b x)
  ((List.range b).flatMap fun l => (List.range 2).flatMap fun side =>
    xor (xorAll 32 ((List.range (2 ^ l)).map fun i => node N c root (l + 1) (2 * i + side))) (pad N c (l + 1) side (strings[b * c + l]!)[side]!)) ++
  xorAll 64 marks ++ treeCheck N b c marks
variable (m choices : Bytes) (strings : List Bytes)
/-- The choice at level l + 1, and the digit, whose bits from the top are the complements of the choices. -/
def choice (l : ℕ) : ℕ := choices[b * c + l]!.val % 2
def digit : ℕ := (List.range b).foldl (fun d l => 2 * d + (1 - choice b c choices l)) 0
/-- The first l nodes of the path, from the message m of the tree: the sum of the chosen side, less its pad and all nodes that the holder knows there. -/
def path : ℕ → Bytes
  | 0 => []
  | l + 1 => let e := choice b c choices l; let Δ := digit b c choices
    path l ++ xor (xor ((m.drop (64 * l + 32 * e)).take 32) (pad N c (l + 1) e strings[b * c + l]!))
      (xorAll 32 (((List.range (2 ^ l)).erase (Δ / 2 ^ (b - l))).map fun i => child N c l (2 * i + e) (known N c b Δ (path l) l i)))
/-- The hash fits, with the missing mark formed from the XOR. -/
def Fits : Prop := let Δ := digit b c choices
  let others := (List.range (2 ^ b)).map fun x => if x = Δ then zeros 64 else mark N b c x (known N c b Δ (path N b c m choices strings b) b x)
  treeCheck N b c (others.set Δ (xor ((m.drop (64 * b)).take 64) (xorAll 64 others))) = (m.drop (64 * b + 64)).take 64
end

/-- The messages on a list of roots; digits, paths and the verdict of a holder; all leaves; and those of a holder, leaf y XOR digit at place y. -/
structure Grown where
  grow : Names → ℕ → List Bytes → List (List Bytes) → Bytes
  digits : ℕ → Bytes → List ℕ
  paths : Names → ℕ → Bytes → Bytes → List Bytes → Bytes
  Passes : Names → ℕ → Bytes → Bytes → List Bytes → Prop
  leaves : Names → ℕ → ℕ → Bytes → Bytes
  turned : Names → ℕ → ℕ → List ℕ → Bytes → Bytes
def grown : Grown where
  grow N b roots strings := roots.zipIdx.flatMap fun (root, c) => message N b c root strings
  digits b choices := (List.range (choices.length / b)).map fun c => digit b c choices
  paths N b m choices strings := (List.range (choices.length / b)).flatMap fun c => path N b c (m.drop ((64 * b + 128) * c)) choices strings b
  Passes N b m choices strings := ∀ c < choices.length / b, Fits N b c (m.drop ((64 * b + 128) * c)) choices strings
  leaves N b c root := (List.range (2 ^ b)).flatMap (node N c root b)
  turned N b c digits paths := (List.range (2 ^ b)).flatMap fun y => known N c b digits[c]! (paths.drop (32 * b * c)) b (y ^^^ digits[c]!)

/-- The calls of trees.rs that the set-up makes, on up to 31 trees of depth 2 to 11. -/
class Grows (O : outParam Grown) : Prop where
  size : ∀ b : Usize, b.val ≤ 11 → trees.message_bytes b ⦃ r => r.val = 64 * b.val + 128 ⦄
  grow : ∀ n N (b : Usize) (roots : Slice (Std.Array U8 32#usize)) (s : Slice (Std.Array (Std.Array U8 32#usize) 2#usize)), IsNames n N → 2 ≤ b.val → b.val ≤ 11 →
    roots.length ≤ 31 → b.val * roots.length ≤ s.length → trees.grow n b roots s ⦃ r =>
      bytes r.val.val = O.grow N b.val (strs roots.val) (s.val.map (strs ·.val)) ∧ r.val.val.length = roots.length * (64 * b.val + 128) ⦄
  puncture : ∀ n N (b : Usize) (m choices : Slice U8) (s : Slice (Std.Array U8 32#usize)) k, IsNames n N → 2 ≤ b.val → b.val ≤ 11 → k ≤ 31 →
    choices.length = b.val * k → m.length = k * (64 * b.val + 128) → b.val * k ≤ s.length → trees.puncture n b m choices s ⦃ r =>
      let M := bytes m.val; let e := bytes choices.val
      nats r.1.digits.val = O.digits b.val e ∧ r.1.digits.val.length = k ∧ (∀ x ∈ r.1.digits.val, x.val < 2 ^ b.val) ∧
      bytes r.1.paths.val = O.paths N b.val M e (strs s.val) ∧ r.1.paths.val.length = 32 * b.val * k ∧ (r.2.val = 0 ↔ O.Passes N b.val M e (strs s.val)) ⦄
  leaves : ∀ n N (b c : Usize) (root : Std.Array U8 32#usize), IsNames n N → 2 ≤ b.val → b.val ≤ 11 → c.val < 31 → trees.leaves n b c root ⦃ r =>
    bytes r.val = O.leaves N b.val c.val (bytes root.val) ∧ r.val.length = 32 * 2 ^ b.val ⦄
  turned : ∀ n N (b c : Usize) (h : trees.Punctured), IsNames n N → 2 ≤ b.val → b.val ≤ 11 → c.val < 31 → c.val < h.digits.val.length →
    (∀ x ∈ h.digits.val, x.val < 2 ^ b.val) → h.paths.val.length = 32 * b.val * h.digits.val.length → trees.turned_leaves n b c h ⦃ r =>
      bytes r.val = O.turned N b.val c.val (nats h.digits.val) (bytes h.paths.val) ∧ r.val.length = 32 * 2 ^ b.val ⦄

/-- **Grower and holder of a list of trees follow the text**, on the laws of sponges side by side. -/
def Punctures : Prop := ∀ [Ext], Words64 → ∀ [Sponges.Laws], Grows grown
end Refine.GlazeLasting.Trees
