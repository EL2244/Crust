import Selection.Spec.Sdith.Statements
/-!
# SDitH with the compact table (`sec:tables` of the paper)

The inner nodes are sorted into layers by height, the greatest distance to a leaf below. For each layer, each side and
each `j` below `τ` and the size of the layer, the table holds the sum of the children on that side, weighted by the `j`-th
powers of the points of their parents.
-/
namespace Selection.Sdith
open Faest Seeds
open Faest.Prog hiding pure bind
variable {P : Params}

/-- Layer `h ≥ 1` has the nodes from `edge h` up to but excluding `edge (h - 1)`. -/
def Params.edge (P : Params) (h : Nat) : Nat := (P.leaves + 2 ^ h - 1) / 2 ^ h
def Params.size (P : Params) (h : Nat) : Nat := P.edge (h - 1) - P.edge h
def Params.inLayer (P : Params) (h v : Nat) : Bool := P.edge h ≤ v && v < P.edge (h - 1)

/-- The layers, from the root down. -/
def Params.heights (P : Params) : List Nat := (List.range' 1 P.depth).reverse

/-- Layer, side and power of each entry. -/
def Params.slots (P : Params) : List (Nat × Nat × Nat) :=
  P.heights.flatMap fun h => [0, 1].flatMap fun b => (List.range (min (P.size h) P.tau)).map fun j => (h, b, j)

def point (P : Params) (h v : Nat) : K := ⟨.ofNat 128 (v - P.edge h + 1)⟩

def powerSum (P : Params) (nodes : Array Block) (h b j : Nat) : K := total (P.size h) fun n =>
  let v := P.edge h + n
  ⟨nodes.getD (2 * v + b) 0⟩ * point P h v ^ j

def sketch (P : Params) (nodes : Array Block) : Vector K P.slots.length :=
  .ofFn fun n => let (h, b, j) := P.slots[n]; powerSum P nodes h b j

/-- The coefficients of the polynomial that is 1 at the point of `p` and 0 at those of the other hidden nodes of layer `h`. -/
def weights (i : Indices P) (h p : Nat) : List K :=
  let others := (i.paths.inner.filter (P.inLayer h)).erase p
  let scale := inverse (others.foldr (fun o x => (point P h p + point P h o) * x) 1)
  others.foldr (fun o x => mulCoeffs [point P h o, 1] x) [scale]

/-- The row of node `c` applies the weights of its parent to the sums for its side. -/
def compactRows (i : Indices P) : List (Vector K P.slots.length) := i.cover.map fun c =>
  let h := (P.heights.find? (P.inLayer · (c / 2))).getD 0
  let x := weights i h (c / 2)
  .ofFn fun n => let (h', b, j) := P.slots[n]; if h' = h ∧ b = c % 2 then x.getD j 0 else 0

def compactPre (pk : PK) (w : Vector K 5) : Prog (O P) (Pub P × Vector K 4 × Vector K P.slots.length) := do
  let salt ← bits 128
  let (nodes, leaves) ← expand salt ⟨[(1, ← bits 128)], []⟩
  let (pub, a) ← prove pk w salt leaves
  pure (pub, a, sketch P nodes)

/-- The open nodes from the output `y` of `φ_ch`, layer by layer: remove the children of the open nodes of the layer from
the values for the children of its hidden nodes, and expand these. -/
def recover (salt : Block) (i : Indices P) (y : List (Nat × K)) : (layers : List Nat) → Array Block → Prog (O P) (Array Block)
  | [], nodes => pure nodes
  | h :: lower, nodes => do
    let sums := [0, 1].map fun b => (List.range (min (P.size h) P.tau)).map (powerSum P nodes h b)
    let z := (y.filter fun (c, _) => P.inLayer h (c / 2)).map fun (c, x) =>
      (c, (x + (List.zipWith (· * ·) (weights i h (c / 2)) (sums.getD (c % 2) [])).sum).val)
    recover salt i y lower (← nodesBelow salt z nodes)

def openedNodes (salt : Block) (i : Indices P) (y : List K) : Prog (O P) (List K) := do
  let nodes ← recover salt i (i.cover.zip y) P.heights (.replicate (2 * P.leaves) 0)
  pure (i.cover.map fun c => ⟨nodes.getD c 0⟩)

def compactEncode (pub : Pub P) (a : Vector K 4) (row : BitVec 256) (y : List K) : Prog (O P) (Option (Signature P)) := do
  let some (_, i) ← sampleChallenge row | pure none
  encode pub a row (← openedNodes pub.salt i y)

abbrev compact (P : Params) : Scheme :=
  { scheme P with
    l := P.slots.length
    pre := compactPre
    preOwner := compactPre
    rows ch := compactRows ch.2
    enc pub a _ R := compactEncode pub a R[0] }

/-- The output of `φ_ch`, from the opened nodes. -/
def released (salt : Block) (ch : Option (compact P).Ch) (z : List (Nat × Block)) : Prog (O P) (List K) := do
  pure ((compact P).phi ch (sketch P (← nodesBelow salt z)))

def compactSim : (compact P).Simulator := fun pk ch => do
  let (pub, a, z) ← sim pk ch
  pure (pub, a, ← released pub.salt ch ((ch.elim [] (·.2.cover)).zip (z.map (·.val))))

def compactTree (P : Params) : OneTree (compact P) 128 128 11 :=
  { tree P with
    signer pk w ch := fun (salt, o) => do
      let (nodes, leaves) ← expand salt o
      let (pub, a) ← prove pk w salt leaves
      pure (pub, a, (compact P).phi ch (sketch P nodes)) }

/-! ## Statements -/

def CompactLength : Prop :=
  [Params.fast, .fastCipher, .short, .shortCipher].map (·.slots.length) = [286, 270, 262, 262]

/-- The released values do not depend on the hidden nodes. -/
def ReleasedIgnoresHidden : Prop := ∀ P (ch : (compact P).Ch) (nodes nodes' : Array Block),
  (∀ v, v ∉ ch.2.paths.inner → v ∉ ch.2.leaves → nodes.getD v 0 = nodes'.getD v 0) →
  (compact P).phi (some ch) (sketch P nodes) = (compact P).phi (some ch) (sketch P nodes')

/-- The released values give the opened nodes. -/
def ReleasedDetermines : Prop := ∀ P (f : (scheme P).Others) salt (ch : (compact P).Ch) (z : List Block),
  z.length = ch.2.cover.length →
  Yields f (released salt (some ch) (ch.2.cover.zip z) >>= openedNodes salt ch.2) (z.map (⟨·⟩))

/-- Both tables give the same signatures. -/
def SameSignatures : Prop := ∀ P (F : (scheme P).Functions) pk w μ,
  SameLaw (withFns F do (scheme P).fin (← (scheme P).others (pre pk w)) μ)
    (withFns (O := (compact P).All) (fun | .other q => F (.other q) | .g j _ => j.elim0 | .last ι μ c => F (.last ι μ c)) do
      (compact P).fin (← (compact P).others (compactPre pk w)) μ)

def CompactMinEntropy : Prop := ∀ P f, (compact P).Unpredictable f compactSim (1 / 2 ^ 384)

def CompactFits : Prop := ∀ P f, (compactTree P).Fits f compactSim

def CompactPrfBound : Prop := ∀ P f qp D (a b : Rat), let B := (compactTree P).treeAdv qp D
  (∀ j < P.depth, advPrf f children (levelAdv children leafValues B j) ≤ a) → advPrf f leafValues (leafAdv B) ≤ b →
  (compact P).advZk f compactSim qp D ≤ P.depth * a + b

def CompactIdealBound : Prop := ∀ P hashes qp D q', Budget (P := P) hashes qp D q' →
  Within (mean hashes fun f => (compact P).advZk f compactSim qp D) (9 * q' / 2 ^ 128 + qp / 2 ^ P.level)

def CompactPreIdeal : Prop := ∀ P (hashes : Prog Sig.empty (Hashes P)) (A : (compact P).PreForger) (q qp n : Nat), let S := compact P
  S.Bounded A q qp → (∀ pk, (A pk).AtMost (Scheme.PreQ.calls (Scheme.Query.otherIn Call.isCipher)) n) →
  qp ≤ 2 ^ 64 → (P.cipher → hashes.expect selCalls ≤ 2 ^ 14) →
  mean hashes (fun f => S.probROM f (S.preGame A)) ≤
    mean hashes (fun f => S.probROM f (S.nmaGame (S.nmaForger compactSim A))) +
    9 * (n + P.verifyCalls + genCalls hashes) / 2 ^ 128 + qp / 2 ^ P.level + qp * (q + qp) / 2 ^ 384

end Selection.Sdith
