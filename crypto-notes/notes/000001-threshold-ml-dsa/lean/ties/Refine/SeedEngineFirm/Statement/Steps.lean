import Refine.SeedEngineFirm.Statement.Answers
/-! # The coordinator's search: moves, and steps 1 to 3

The algorithm (search) in section 5 of specs/exact-robust.md, in one check ring. Claims go by the rank of their sender. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)
namespace Dispute

/-- A row on which each preparer gives an account. -/
inductive Row
  | join
  | word (ring : Ring)
  | lane (w i : ℕ)
  | carried (ring : Ring) (n : ℕ)
/-- A question, a key dispute, accounts on claims in a ring, or the end. -/
inductive Next (R : Type)
  | ask (U : ℕ) (q : Bytes)
  | key (request : Bytes)
  | accounts (row : Row) (ring : Ring) (claims : List R)
  | named (U : ℕ)
  | late (U : ℕ)
  | order
/-- What the answers to the open question must meet. -/
inductive Wait (R : Type)
  | start
  | levels (left sums : List (List R))
  | sum (before : List R)
  | term (before : List R)
  | part (before : List R)
  | pads (terms : List R)
  | ties (gap : List (List R))
  | claim (q : Site) (a b : Bytes)
  | key (q : Site) (a b : Entry)
  | over
/-- Each party's factor of a row in each slot, the open question, those who were asked, and what they must meet. -/
structure Walk (R : Type) where
  factors : List (List R)
  ask : Ask
  asked : ℕ
  wait : Wait R
abbrev Out (R : Type) := Next R × Walk R

variable {R T : Type} [CommRing R] (C : Dead R T) (v : View R) (W : Walk R)

/-! ## Moves -/
def put (U kind : ℕ) (n : List ℕ) (wait : Wait R) : Out R :=
  let q : Ask := ⟨kind, W.ask.test, n ++ .replicate (5 - n.length) 0⟩
  (.ask U q.encode, { W with ask := q, asked := U, wait := wait })
def stop (x : Next R) : Out R := (x, { W with wait := .over })
/-- The members of U whose rank is bad, and the step that names them or else goes on. -/
def names (U : ℕ) (bad : ℕ → Prop) : ℕ := (((listed U).zipIdx.filter fun a => bad a.2).map (2 ^ ·.1)).sum
def naming (U : ℕ) (k : Out R) : Out R := if U = 0 then k else stop W (.named U)
/-- The first number under n with p. -/
def firstOf (n : ℕ) (p : ℕ → Prop) : Option ℕ := (List.range n).find? fun k => p k
/-- Reads the claims, or names the senders of malformed answers. -/
def reading (answers : List Bytes) (forms : List Prop) (k : List (List R) → Out R) : Out R :=
  naming W (names W.asked fun j => C.takeAll forms answers[j]! = none) (k (answers.map fun b => (C.takeAll forms b).getD []))
def column (c : List (List R)) (k : ℕ) : List R := c.map (·.getD k 0)
def cell (c : List (List R)) (j k : ℕ) : R := (c.getD j []).getD k 0
/-- Claims fit. Those on a lane modulo 2^n count modulo the power in which the points are held. -/
def Fits (y : List R) : Prop := C.Fit v.P.terms.f.val (preparers v.P) y
def FitsAt (a : At) (y : List R) : Prop := match a with
  | .lane w _ => match (node v.P w).ring with
    | .Z n => Fits C v (y.map (2 ^ (firmBits v.P - held v.P n.val) * ·))
    | _ => Fits C v y
  | _ => Fits C v y
/-- The value in slot s of claims that fit. -/
def valueAt (y : List R) (s : ℕ) : R := C.through v.P.terms.f.val (preparers v.P) y (C.slot v.P.terms s)
/-- Cuts a sum whose claims do not fit. -/
def cut (kind a b : ℕ) (y : List R) : Out R := (sumOf C v kind a b).elim (stop W .order) fun S =>
  let rest := y.map (· - S.constant)
  if S.terms = [] then stop W (.named (names (preparers v.P) (rest.getD · 0 ≠ 0)))
  else put W (preparers v.P) 2 [kind, a, b, 0, S.terms.length] (.sum rest)
/-- Goes on with a lane whose claims y do not fit. -/
def descend (a : At) (y : List R) : Out R := match a with
  | .carried n => stop W (.accounts (.carried C.small n) C.small y)
  | .lane w i => let ring := (node v.P w).ring
    match shownOf v.P w with
    | some m => stop W (.accounts (.lane m.1 i) ring (y.map (· - C.lane ring (v.x.publics m.2) i)))
    | none => if Basic v.P w then stop W (.accounts (.lane w i) ring y) else cut C v W 3 w i y
/-- Cuts rows whose terms do not cancel. -/
def onRows (a b : ℕ) (terms : List R) : Out R :=
  if terms.sum = 0 then stop W .order else if 1 < b - a then put W (preparers v.P) 3 [a, b] (.sum terms)
  else let r := (rows v)[a]!; put W (preparers v.P) 4 [(Slots.order v.t)[r.1]!, r.2, r.1] (.term terms)
def toPads (p i : ℕ) (terms : List R) : Out R := put W (step v.P p).senders.val 5 [p, i] (.pads terms)
/-- Asks two members of B to sign the values that they have claimed. -/
def toKey (p i B two : ℕ) (a b : Bytes) : Out R := 
  (quarrel v.P v.rid v.views [B] p i B).elim (stop W .order) fun s => put W two 8 [p, i, B] (.claim s a b)

/-! ## Step 1 -/
/-- A blind with its tested wire, its slot, its place in the claims, and the place of the part that goes with it. -/
structure Blind where
  (wire tested slot place : ℕ)
  part : Option ℕ
def tested (t : Test) : ℕ := t.lasts.val.length + (if t.rows.val = [] then 0 else 1) + if t.gap.val = [] then 0 else 1
def blinds (t : Test) : List Blind :=
  let n := t.lasts.val.length
  let on (l : List (Option Wire)) (i first : ℕ) (parts : Prop) := (l.zipIdx.filterMap fun a => a.1.map (·.val, a.2)).mapIdx fun k a =>
    if parts then (⟨a.1, i, a.2, first + 2 * k, some (first + 2 * k + 1)⟩ : Blind) else ⟨a.1, i, a.2, first + k, none⟩
  let first := 1 + tested t + 2 * n
  let rows := on t.rows.val n first (t.levels.val ≠ [])
  t.lasts.val.mapIdx (fun k a => ⟨a.blind.val, k, a.slot.val, 1 + tested t + 2 * k + 1, some (1 + tested t + 2 * k)⟩) ++ rows ++
    on t.gap.val (tested t - 1) (first + (if t.levels.val = [] then 1 else 2) * rows.length) True
/-- The term on tested wire i that the blinds and parts c of a party give. -/
def termOf (factors c : List R) (i : ℕ) : R := (((blinds v.t).filter (·.tested = i)).map fun b => b.part.elim 0 fun k =>
  factors.getD b.slot 0 * c.getD b.place 0 * (c.getD k 0 - v.t.lasts.val[i]?.elim 0 (Slots.opened C.toField v.P v.x))).sum
/-- The claims on the parts of tested wire i, by slot. -/
def bySlot (c : List (List R)) (i : ℕ) : List (List R) := (List.range v.P.terms.slots.val).map fun s =>
  (((blinds v.t).find? fun b => b.tested = i ∧ b.slot = s).bind (·.part)).elim (c.map fun _ => 0) (column c)
/-- entry gives the value m_j of each rank. -/
def start (entry : ℕ → Option R) (answers : List Bytes) : Out R :=
  let n := tested v.t
  reading C W answers (.replicate (1 + n + ((blinds v.t).map fun b => if b.part = none then 1 else 2).sum) True) fun c =>
  naming W (names (preparers v.P) fun j => ¬ (entry j = some ((c.getD j []).take (1 + n)).sum ∧ ∀ i < n,
    (v.t.levels.val = [] ∧ v.t.rows.val ≠ [] ∧ i = 0) ∨ termOf C v (W.factors.getD j []) (c.getD j []) i = cell c j (1 + i))) <|
  if (column c 0).sum ≠ 0 then stop W (.accounts (.word C.whole) C.whole (column c 0)) else
  (firstOf n fun i => (column c (1 + i)).sum ≠ 0).elim (stop W .order) fun i =>
  match (blinds v.t).find? fun b => b.tested = i ∧ ¬ Fits C v (column c b.place) with
  | some b => descend C v W (.lane b.wire 0) (column c b.place)
  | none =>
    if v.t.gap.val ≠ [] ∧ i = n - 1 then put W (preparers v.P) 6 [] (.ties (bySlot v c i))
    else if v.t.levels.val ≠ [] then put W (preparers v.P) 1 [] (.levels
      ((List.range v.t.lasts.val.length).map fun k => column c (1 + n + 2 * k)) (bySlot v c v.t.lasts.val.length))
    else onRows v { W with factors := W.factors.mapIdx fun j f => f.mapIdx fun s a =>
      ((blinds v.t).find? fun b => b.tested = i ∧ b.slot = s).elim 0 fun b => a * cell c j b.place } 0 (rows v).length (column c (1 + i))

/-! ## Step 2 -/
/-- The reply to a place of whole values, and the place in the claims of the mask at node m + 1 of level l. -/
def replyTo (p : ℕ) : List R := C.values (shownAt v.P v.x p)
def nodeAt (l m : ℕ) : ℕ :=
  v.t.lasts.val.length + v.P.terms.slots.val + 1 + (((nats v.t.blocks.val).take l).map (4 * · - 4)).sum + 2 * m
/-- The value from which γ at node 0 of the next level follows (after all levels the last value) and Z by slot after l levels, on the claims c of a party. -/
def chain (factors c : List R) : ℕ → R × (ℕ → R)
  | 0 => let n := v.t.lasts.val.length; let k := v.P.terms.slots.val
    (c.getD (n + k) 0 + ∑ s ∈ Finset.range k, factors.getD s 0 * c.getD (n + s) 0, fun s => c.getD (n + s) 0)
  | l + 1 => let b := Slots.blocks v.t l; let far (m : ℕ) := lag C.nodes (2 * b - 1) m (v.z l)
    let next (y : R) (g : ℕ → R) := far 0 * (y - ∑ m ∈ Finset.range (b - 1), g m) + ∑ m ∈ Finset.range (2 * b - 2), far (m + 1) * g m
    let y := chain factors c l
    (next y.1 fun m => c.getD (nodeAt v l m + 1) 0, fun s => if s = 0 then
      next (y.2 0) fun m => c.getD (nodeAt v l m) 0 + (replyTo C v (nats v.t.levels.val)[l]!).getD m 0 else far 0 * y.2 s)
/-- The claims of rank j keep the identities of the levels. -/
def Keeps (left parts : List (List R)) (c : List R) (j : ℕ) : Prop :=
  let f := W.factors.getD j []; let y := chain C v f c v.t.levels.val.length; let lasts := v.t.lasts.val.zipIdx
  y.1 = (lasts.map fun a => f.getD a.1.slot.val 0 * cell left a.2 j * c.getD a.2 0).sum ∧ ∀ s < v.P.terms.slots.val,
    v.t.rows.val.getD s none = none ∨ cell parts s j = ((lasts.filter (·.1.slot.val = s)).map fun a =>
      Slots.opened C.toField v.P v.x a.1 * c.getD a.2 0).sum - y.2 s
def onLevelsOf (left parts : List (List R)) (answers : List Bytes) : Out R :=
  let n := v.t.lasts.val.length; let lasts := v.t.lasts.val.zipIdx
  reading C W answers (.replicate (nodeAt v v.t.levels.val.length 0) True) fun c =>
  naming W (names (preparers v.P) fun j => ¬ Keeps C v W left parts (c.getD j []) j) <|
  let sides := lasts.map (fun a => (0, a.1.slot.val, left.getD a.2 [])) ++ lasts.map (fun a => (1, a.1.slot.val, column c a.2)) ++
    (List.range v.P.terms.slots.val).map fun s => (2, s, column c (n + s))
  match sides.find? fun a => ¬ Fits C v a.2.2 with
  | some a => cut C v W a.1 a.2.1 0 a.2.2
  | none => match lasts.find? fun a => valueAt C v (left.getD a.2 []) a.1.slot.val ≠ Slots.opened C.toField v.P v.x a.1 with
    | some a => toPads v W a.1.place.val 0 ((listed (preparers v.P)).mapIdx fun j h =>
        C.weight v.P.terms (step v.P a.1.place.val).senders.val h a.1.slot.val * cell left a.2 j)
    | none =>
      let nodes := v.t.levels.val.zipIdx.flatMap fun p => (List.range (2 * Slots.blocks v.t p.2 - 2)).map fun m => (p.1.val, m, nodeAt v p.2 m)
      match nodes.find? fun a => ¬ Fits C v (column c a.2.2) ∨
          (column c (a.2.2 + 1)).sum ≠ valueAt C v (column c a.2.2) 0 + (replyTo C v a.1).getD a.2.1 0 with
      | none => onRows v W 0 (rows v).length (column c (n + v.P.terms.slots.val))
      | some a => if Fits C v (column c a.2.2) then
          toPads v W a.1 a.2.1 (c.mapIdx fun j y => y.getD (a.2.2 + 1) 0 - cell W.factors j 0 * y.getD a.2.2 0)
        else descend C v W (.lane ((step v.P a.1).mask.elim 0 (·.val)) a.2.1) (column c a.2.2)

/-! ## Cuts -/
/-- The answers to a cut of rows (3), of the pads of a pair (7) or of a sum (2). -/
def onParts (before : List R) (answers : List Bytes) : Out R :=
  let n (i : ℕ) := W.ask.n[i]!
  let kind := W.ask.kind
  let r := if kind = 3 then (n 0, n 1) else if kind = 7 then (n 1, n 2) else (n 3, n 4)
  let ends := cuts r.1 r.2
  let count := ends.length - 1
  let raw := r.2 - r.1 ≤ 81 ∧ kind ≠ 3
  let terms := (sumOf C v (n 0) (n 1) (n 2)).elim [] fun S => range' S.terms r.1 r.2
  let lanes := range' (shared v.P (n 0)) r.1 r.2
  let forms := if raw then if kind = 7 then .replicate count False else terms.map (WholeAt v.P ·.1) else List.replicate count True
  let factors := if raw then if kind = 7 then lanes.map (laneWeight C v) else terms.map (·.2) else List.replicate count 1
  reading C W answers forms fun c =>
  naming W (names W.asked fun j => dot factors (c.getD j []) ≠ before.getD j 0) <|
  if kind = 3 then (firstOf count fun k => (column c k).sum ≠ 0).elim (stop W .order) fun k => onRows v W ends[k]! ends[k + 1]! (column c k)
  else if kind = 7 then (firstOf count fun k => cell c 0 k ≠ cell c 1 k).elim (stop W .order) fun k =>
    if raw then let value (j : ℕ) := pack 23 (C.coords (cell c j k))
      toKey v W (summed v.P)[lanes[k]!.1]!.place.val lanes[k]!.2 (n 0) W.asked (value 0) (value 1)
    else put W W.asked 7 [n 0, ends[k]!, ends[k + 1]!] (.sum (column c k))
  else if raw then (terms.zipIdx.find? fun a => ¬ FitsAt C v a.1.1 (column c a.2)).elim (stop W .order) fun a => descend C v W a.1.1 (column c a.2)
  else (firstOf count fun k => ¬ Fits C v (column c k)).elim (stop W .order) fun k =>
    put W W.asked 2 [n 0, n 1, n 2, ends[k]!, ends[k + 1]!] (.sum (column c k))

/-! ## Step 3 at one row -/
/-- What holder h gives at a place before pads or covers, from its forms by slot. -/
def sent (p h slot : ℕ) (form : ℕ → R) : R := let s := step v.P p
  if s.packed.isSome then form slot else
    let y := ∑ k ∈ Finset.range v.P.terms.slots.val, C.weight v.P.terms s.senders.val h k * form k
    if s.ring = .Bit ∨ ∃ n, s.ring = .Z n then small C (C.coordinate y 0 (bitsOf s.ring)) else y
/-- The claims give the earlier terms, or else the earlier parts of an element of a bundle. -/
def onRow (term : Prop) (before : List R) (answers : List Bytes) : Out R :=
  let L := line v.P W.ask.n[0]!; let i := W.ask.n[1]!; let slot := L.slot.elim 0 (·.val)
  let lanes := reads v.P L i
  reading C W answers (lanes.map fun _ => IsWhole L.ring) fun c =>
  naming W (names (preparers v.P) fun j =>
    if term then (lines C v)[W.ask.n[2]!]?.elim 0 (factor C · i) * rowTerm C v L i (c.getD j []) (W.factors.getD j []) ≠ before.getD j 0
    else ¬ C.Agree (bitsOf L.ring) (formOf C v L i (c.getD j []) slot) (before.getD j 0)) <|
  match lanes.zipIdx.find? fun a => ¬ FitsAt C v (.lane a.1.1 a.1.2) (column c a.2) with
  | some a => descend C v W (.lane a.1.1 a.1.2) (column c a.2)
  | none => naming W (((v.P.firm.elim [] (·.owners.val)).find? (·.1.val = W.ask.n[0]!)).elim 0 (2 ^ ·.2.val)) <|
    match placeOf v.P W.ask.n[0]! with
    | some p => if term then toPads v W p i ((listed (preparers v.P)).mapIdx fun j h => sent C v p h slot (formOf C v L i (c.getD j [])))
      else stop W .order
    | none => stop W .order

end Dispute
end Refine.SeedEngineFirm
