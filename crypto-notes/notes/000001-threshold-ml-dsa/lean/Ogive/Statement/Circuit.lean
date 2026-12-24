import Ogive.Statement.Rows
/-! # The circuit of a kit

Section 7 of specs/ogive.md (Wires, The circuit). This file has the program, its values, and its run on pieces. Statement/CircuitViews has what an adversary sees, and
lists what both files leave out of Lemma 2. A pool of three signers makes J kits side by side, where J is the J' of the specification. Place i leads group i, holds group
i + 2 and lacks group i + 1. A stream is a uniform string, and both holders of a group read the same one. The check and the MACs enter as an exact test (Tested, Arrived).
The crate is tied to another text of Kit, which the project of ties joins to this one on rows 1 to 12, which have two of the four shapes. -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common

/-! ## Wires and programs -/
/-- A wire: a constant, random wire number f, the piece of group g of random wire f, gate number t, or a sum. Kit applies Only to random wires alone. -/
inductive Wire | zero | one | rand (f : ℕ) | only (f : ℕ) (g : Fin 3) | gate (t : ℕ) | add (x y : Wire)
instance : Zero Wire := ⟨.zero⟩
instance : One Wire := ⟨.one⟩
instance : Add Wire := ⟨.add⟩
/-- A list of wires is read by index, with zero past its end. -/
def At (x : List Wire) (j : ℕ) : Wire := x.getD j 0
/-- A gate is a sum of products. -/
abbrev Gate := List (Wire × Wire)
/-- The number of random wires, and the gates by number. -/
structure Circuit where (rands : ℕ) (gates : List Gate)
abbrev Build := StateM Circuit
/-- The number of a new random wire, the wire itself, and a new gate. -/
def Fresh : Build ℕ := fun C => (C.rands, { C with rands := C.rands + 1 })
def Rand : Build Wire := .rand <$> Fresh
def Dot (G : Gate) : Build Wire := fun C => (.gate C.gates.length, { C with gates := C.gates ++ [G] })

/-! ## The program Kit -/
def Prefix (n : ℕ) : Build (List Wire) := do
  (List.range' 1 (n - 1)).foldlM (fun (p : List Wire) j => do pure (p ++ [← Dot [(At p j, ← Rand)]])) [1, ← Rand]
/-- The places of the set bits of s, lowest first. -/
def setBits (s : ℕ) : List ℕ := (List.range s).filter s.testBit
def Mono (x : List Wire) : Build (List Wire) := (List.range' 1 (2 ^ x.length - 1)).foldlM (fun (m : List Wire) s => match setBits s with
  | [b] => pure (m ++ [At x b])
  | bits => let u := ((bits.take (bits.length / 2)).map (2 ^ ·)).sum; do pure (m ++ [← Dot [(At m u, At m (s - u))]])) [1]
/-- The coefficient of s in the algebraic normal form of f: the sum of f t over all t whose bits lie among those of s. -/
def anf (f : ℕ → Bool) (s : ℕ) : Bool := ((List.range (s + 1)).countP fun t => t &&& s == t && f t) % 2 == 1
def Table (m : List Wire) (f : ℕ → Bool) : Wire := (((List.range m.length).filter (anf f)).map (At m)).sum
/-- Add. It gives the bits of the sum and the last carry. -/
def Adder (x y : List Wire) (out : Bool) : Build (List Wire × Wire) := do
  (List.range' 1 (x.length - 1)).foldlM (fun (s : List Wire × Wire) j => do
    pure (s.1 ++ [At x j + At y j + s.2], ← if j < x.length - 1 ∨ out then (· + s.2) <$> Dot [(At x j + s.2, At y j + s.2)] else pure s.2))
    ([At x 0 + At y 0], ← Dot [(At x 0, At y 0)])
section
variable (g nb a : ℕ) (thr al : List ℕ)
/-- Lines 2 and 3, on the monomials m of the index. -/
def Coin (m : List Wire) : Build Wire := do
  let blocks ← (List.range 10).mapM fun k => do
    let p ← Prefix 8
    pure (← Dot ((List.range 8).map fun j => (At p j + At p (j + 1), Table m fun i => (thr.getD i 0).testBit (79 - 8 * k - j))), At p 8)
  let val : List Wire := blocks.map (·.1); let full : List Wire := blocks.map (·.2)
  let bef ← (List.range' 1 8).foldlM (fun (bef : List Wire) k => do pure (bef ++ [← Dot [(At bef k, At full k)]])) [1, At full 0]
  pure (At val 0 + (← Dot ((List.range' 1 9).map fun k => (At bef k, At val k))))
/-- Lines 1 to 6: the wires e. -/
def Number : Build (List Wire) := do
  let idx ← (List.range g).mapM fun _ => Rand; let m ← Mono idx; let keep ← Coin thr m
  let low ← (List.range g).mapM fun b => let x := Table m fun i => (al.getD i 0).testBit b; do pure (x + (← Dot [(keep, At idx b + x)]))
  let nc := 2 ^ (nb - g) - a; let p ← Prefix nc
  let e ← (List.range g).mapM fun b => do pure (At low b + At p nc + (← Dot [(At low b, At p nc)]))
  let hot (j : ℕ) : Wire := if j < nc - 1 then At p j + At p (j + 1) else At p j
  pure (e ++ (List.range (nb - g)).map fun b => (((List.range nc).filter fun j => (j + a).testBit b).map hot).sum)
/-- Line 7 and the first half of line 8: the numbers of the random wires r, and the wires from. -/
def Start : Build (List ℕ × List Wire) := do
  let r ← (List.range nb).mapM fun _ => Fresh
  let cy ← (List.range (nb - 1)).mapM fun j => let o := Wire.only (r.getD j 0); do pure ((← Dot [(o 0 + o 2, o 1 + o 2)]) + o 2)
  let x : List Wire := r.map .rand
  pure (r, At x 0 :: (← Adder x.tail cy false).1)
/-- Lines 9 and 10: the wires b_v. -/
def Ends («from» «to» : List Wire) (wrap : Wire) : Build (List Wire) := do
  let h := nb - nb / 2
  let fh ← Mono («from».drop h); let fl ← Mono («from».take h); let th ← Mono («to».drop h); let tl ← Mono («to».take h)
  (List.range (2 ^ nb)).mapM fun v => let u := v >>> h; let w := v % 2 ^ h; do
    pure (Table fh (· < u) + Table th (· < u) + wrap + (← Dot [(Table fh (· == u), Table fl (· ≤ w)), (Table th (· == u), Table tl (· < w))]))
/-- The wires e, the numbers of the random wires r, and the wires b_v. -/
structure Outputs where (e : List Wire) (r : List ℕ) (b : List Wire)
def Kit : Build Outputs := do
  let e ← Number g nb a thr al; let x ← Start nb; let y ← Adder x.2 e true
  pure ⟨e, x.1, ← Ends nb x.2 y.1 y.2⟩
end

/-! ## Layers -/
/-- The largest value L t over the gates t that a wire or a gate reads. -/
def Wire.most (L : ℕ → ℕ) : Wire → ℕ | gate t => L t | add x y => max (x.most L) (y.most L) | _ => 0
def Gate.most (L : ℕ → ℕ) (G : Gate) : ℕ := (G.map fun p => max (p.1.most L) (p.2.most L)).foldr max 0
namespace Circuit
variable (C : Circuit)
abbrev size : ℕ := C.gates.length
/-- The layer of each gate, and the number of layers. A number that names no gate has layer 0. -/
def layers : List ℕ := C.gates.foldl (fun L G => L ++ [G.most (L.getD · 0) + 1]) []
def layer (t : ℕ) : ℕ := C.layers.getD t 0
def depth : ℕ := C.layers.foldr max 0
/-- The wire reads gates of the circuit alone, and each gate reads earlier gates alone. -/
def Has (w : Wire) : Prop := w.most (· + 1) ≤ C.size
def Ordered : Prop := ∀ t : Fin C.size, (C.gates.get t).most (· + 1) ≤ t
end Circuit

/-! ## Values on plain bits -/
variable {J : ℕ}
/-- The value of a wire for each kit, from the pieces R g f of the random wires and the values z of the gates. -/
def Wire.value (R : Fin 3 → ℕ → Bits J) (z : ℕ → Bits J) : Wire → Bits J
  | zero => 0 | one => 1 | rand f => ∑ g, R g f | only f g => R g f | gate t => z t | add x y => x.value R z + y.value R z
def Gate.value (R : Fin 3 → ℕ → Bits J) (z : ℕ → Bits J) (G : Gate) : Bits J := (G.map fun p => p.1.value R z * p.2.value R z).sum
/-- The values of all gates in order, and the value of a wire. -/
def Circuit.plain (C : Circuit) (R : Fin 3 → ℕ → Bits J) : List (Bits J) := C.gates.foldl (fun z G => z ++ [G.value R (z.getD · 0)]) []
def Circuit.value (C : Circuit) (R : Fin 3 → ℕ → Bits J) (w : Wire) : Bits J := w.value R ((C.plain R).getD · 0)

/-! ## The run on pieces -/
/-- What a party has of one of its groups: the pieces of the random wires, the values η, and the strings z of the gates. -/
structure Store (J : ℕ) where (bit blind z : ℕ → Bits J)
/-- The piece of group g of a wire. -/
def Wire.piece (g : Fin 3) (s : Store J) : Wire → Bits J
  | zero => 0 | one => if g = 0 then 1 else 0 | rand f => s.bit f | only f g' => if g = g' then s.bit f else 0 | gate t => s.z t
  | add x y => x.piece g s + y.piece g s
/-- The stores of each place, for the group that it leads and for the group that it holds. -/
abbrev Places (J : ℕ) := Fin 3 → Store J × Store J
/-- The network. In layer m it reads the strings that each place has sent so far, and gives the strings that the next place gets from it. -/
abbrev Net (J : ℕ) := ℕ → (Fin 3 → ℕ → Bits J) → Fin 3 → ℕ → Bits J
def faithful : Net J := fun _ z => z
/-- A finite list of strings, with zero past its end. -/
def ext {n : ℕ} (x : Fin n → Bits J) (i : ℕ) : Bits J := if h : i < n then x ⟨i, h⟩ else 0
namespace Circuit
variable (C : Circuit)
/-- The two streams of a group, and one string for each gate. -/
abbrev Streams (J : ℕ) := (Fin C.rands → Bits J) × (Fin C.size → Bits J)
abbrev Strings (J : ℕ) := Fin C.size → Bits J
/-- The string z_i of gate t, from the stores of place i. -/
def term (i : Fin 3) (led held : Store J) (t : ℕ) : Bits J := led.blind t + held.blind t + ((C.gates.getD t []).map fun p =>
  p.1.piece i led * p.2.piece i led + p.1.piece i led * p.2.piece (i + 2) held + p.1.piece (i + 2) held * p.2.piece i led).sum
/-- Each string from place i meets its relation. -/
def Meets (i : Fin 3) (led held : Store J) : Prop := ∀ t < C.size, led.z t = C.term i led held t
/-- Keeps the strings x at the gates of layer m. -/
def fill (m : ℕ) (x : ℕ → Bits J) (s : Store J) : Store J := { s with z := fun t => if C.layer t = m then x t else s.z t }
/-- One layer, in lock step. Each place computes its strings and keeps them, and it keeps what it gets from the place before. -/
def round (net : Net J) (x : Places J) (m : ℕ) : Places J :=
  let led i := C.fill m (C.term i (x i).1 (x i).2) (x i).1
  fun i => (led i, C.fill m (net m (fun l => (led l).z) (i + 2)) (x i).2)
def run (net : Net J) (s : Fin 3 → C.Streams J) : Places J :=
  let start g : Store J := ⟨ext (s g).1, ext (s g).2, 0⟩
  (List.range' 1 C.depth).foldl (C.round net) fun i => (start i, start (i + 2))
/-- What the MACs and the check enforce beside a cheater at c. The strings between the two others came as they were sent, and each string from c meets its relation
on the stores of its two verifiers. -/
def Tested (c : Fin 3) (x : Places J) : Prop := (x (c + 2)).2.z = (x (c + 1)).1.z ∧ C.Meets c (x (c + 1)).2 (x (c + 2)).1
end Circuit
/-- What the MACs enforce among three honest parties. All strings came as they were sent. -/
def Arrived (x : Places J) : Prop := ∀ g, (x (g + 1)).2.z = (x g).1.z
/-- The store of each group at a party other than c. -/
def beside (c : Fin 3) (x : Places J) (g : Fin 3) : Store J := if g = c then (x (c + 1)).2 else (x g).1

/-! ## Kits -/
def numeral (n : ℕ) (x : ℕ → ZMod 2) : ℕ := ∑ j ∈ range n, (x j).val * 2 ^ j
section
variable (ρ : Row)
/-- The program Kit on a row, with the tables thr and alias. -/
def made : Outputs × Circuit := let t := Alias.of (lowMasses ρ.g); (Kit ρ.g ρ.bits ρ.a t.thr t.alias).run ⟨0, []⟩
abbrev outputs : Outputs := (made ρ).1
abbrev circuit : Circuit := (made ρ).2
/-- The number E of kit n in the clear. The random wires are the index, the coin and the chain, in this order. -/
def drawn (R : Fin 3 → ℕ → Bits J) (n : Fin J) : ℕ := let x (f : ℕ) := ∑ g, R g f n
  ρ.number (Fin.ofNat _ (numeral ρ.g x)) (fun j => x (ρ.g + j) = 1) fun j => x (ρ.g + 80 + j) = 1
/-- The mask r_G of kit n, from the pieces of the random wires of G. -/
def mask (bit : ℕ → Bits J) (n : Fin J) : ρ.Circle := numeral ρ.bits fun j => bit ((outputs ρ).r.getD j 0) n
/-- The pieces of the verdict bits of kit n. -/
def pieces (g : Fin 3) (s : Store J) (n : Fin J) (v : ρ.Circle) : ZMod 2 := (At (outputs ρ).b v.val).piece g s n
/-- What is kept of J kits: a mask and the pieces of all verdict bits, for each kit and group. -/
abbrev Kept (J : ℕ) := Fin J → Fin 3 → ρ.Circle × (ρ.Circle → ZMod 2)
def kept (x : Fin 3 → Store J) : Kept ρ J := fun n g => (mask ρ (x g).bit n, pieces ρ g (x g) n)
/-- The values of g, bits and a. -/
def Shaped : Prop := (ρ.g, ρ.bits, ρ.a) ∈ [(3, 6, 2), (4, 7, 2), (3, 7, 2), (3, 7, 3)]
end

/-! ## The claims -/
/-- All rows for three signers have one of the four shapes. -/
def Shapes : Prop := ∀ r ∈ Three.rows ++ Three.wider, Shaped r.ρ
/-- **Gates and layers.** The circuit is in order and holds its outputs. The list gives the numbers of random wires, gates, layers and products. -/
def Counts : Prop := ∀ ρ, Shaped ρ → let C := circuit ρ
  C.Ordered ∧ (∀ w ∈ (outputs ρ).e ++ (outputs ρ).b, C.Has w) ∧ [C.rands, C.size, C.depth, (C.gates.map List.length).sum] =
    if ρ.bits = 6 then [95, 199, 26, 341] else if ρ.g = 4 then [97, 289, 27, 495] else if ρ.a = 2 then [104, 288, 27, 494] else [103, 287, 27, 493]
/-- **The circuit on plain bits.** The wires e hold E + lo, and b_v is the verdict bit for E and the sum of the three masks. -/
def Computes : Prop := ∀ ρ, Shaped ρ → ∀ J (R : Fin 3 → ℕ → Bits J) n,
  numeral ρ.bits (fun j => (circuit ρ).value R (At (outputs ρ).e j) n) = drawn ρ R n + ρ.lo ∧
  ∀ v : ρ.Circle, (circuit ρ).value R (At (outputs ρ).b v.val) n = ρ.verdict (drawn ρ R n) (∑ g, mask ρ (R g) n) v
/-- **Lemma 2 (c), on stores.** If each string meets its relation, the pieces of each wire sum to its value. -/
def Sums : Prop := ∀ C : Circuit, C.Ordered → ∀ J (x : Fin 3 → Store J), (∀ i, C.Meets i (x i) (x (i + 2))) →
  ∀ w, C.Has w → ∑ g, w.piece g (x g) = C.value (fun g => (x g).bit) w
/-- **Lemma 2 (c), on runs.** Take any network. Each place meets its relations on its own stores. If the test holds beside c, the two other parties hold equal pieces of their
group, the pieces sum to the values, and the stores are those of the faithful run. If all strings arrived, the run is the faithful one. The faithful run passes the test at each
place, and both holders of each group have one store. -/
def Runs : Prop := ∀ C : Circuit, C.Ordered → ∀ J (s : Fin 3 → C.Streams J) c, let y := C.run faithful s
  (∀ net, let x := C.run net s; C.Meets c (x c).1 (x c).2 ∧ (Arrived x → x = y) ∧ (C.Tested c x → (beside c x = fun g => (y g).1) ∧ ∀ w, C.Has w →
    w.piece (c + 1) (x (c + 2)).2 = w.piece (c + 1) (x (c + 1)).1 ∧ ∑ g, w.piece g (beside c x g) = C.value (fun g => ext (s g).1) w)) ∧
  C.Tested c y ∧ (y (c + 1)).2 = (y c).1
/-- **The pieces of a faithful run.** The numbers E have the law kitLaw, all masks are uniform, two pieces of each verdict bit are uniform, and all of these are independent.
This claim holds no view. -/
def Spreads : Prop := ∀ ρ, Shaped ρ → ∀ J,
  (fun s => let x := (circuit ρ).run faithful s
    (drawn ρ fun g => ext (s g).1, fun g => mask ρ (ext (s g).1), pieces ρ 1 (x 1).1, pieces ρ 2 (x 2).1)) <$> unif (Fin 3 → (circuit ρ).Streams J) =
  do pure (← each J fun _ => ρ.kitLaw, ← unif _, ← unif _, ← unif _)
/-- **Control: the values η.** With no η from the group that place c lacks, a string that c receives shows a product of its own piece of r_j and the piece that it lacks. -/
def Needs : Prop := ∀ ρ, Shaped ρ → ∀ J c, let C := circuit ρ
  ∀ j < ρ.bits - 1, ∃ t : Fin C.size, ∀ s : Fin 3 → C.Streams J, (s (c + 1)).2 = 0 → let r g := ext (s g).1 ((outputs ρ).r.getD j 0)
    (C.run faithful s c).2.z t + (s (c + 2)).2 t = r (c + 2) * (r (c + 1) + if c = 0 then 1 else 0)
end Ogive.Wires
