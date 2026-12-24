import Refine.Freshet.Statement.Prepare.Claims
import Refine.Freshet.Statement.Game
import Refine.RangeKeys.Statement.Game
import Freshet.Dealing.Witness.Statement
/-!
# The model of the preparation in byte forms

The setting of Freshet.Dealing that a group and its sessions give, the values of that model as rows of values mod q, and
the oracles of one call, which answer some inputs from the tables of the model.
-/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label drawnVec bodyBytes padBytes)
open Refine.RangeKeys (Wide A32)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point Coins DealOut Submission Weights Scores)
variable [Lock]

/-! ## The setting -/

instance : CharP F q := Lock.root.char
instance : Algebra Fq F := ZMod.algebra F q
/-- The parties, the corrupt ones, the row, the number of keys of a session, the shape of each session, the coordinates of the lock's field,
the frame, the domain, the lasting secrets, the identity keys, and the fixed functions with the calls that answer them. -/
structure Setting where
  (s : Spec.Setting) (C : Finset (Fin s.n)) (row : Rows.Row) (K U : ℕ) (sh : Fin U → prepare.shape.Shape) (spareNonces spareKeys : ℕ)
  (coords : F →ₗ[Fq] (Fin 9 → Fq)) (frame : Fin 61 → Fin 256) (domain : A32) (lasting : Fin s.n → A32)
  (SK : Type) (keygen : PMF (Bytes × SK)) (sign : SK → Bytes → PMF Bytes) (O : Oracles) (X : Oracles → Ext)
namespace Setting
variable (Y : Setting)
/-- The sizes that all sessions share. -/
def shape : Shape := ⟨[], 0, Y.K * Y.row.L, Y.row.L, Y.spareNonces, Y.spareKeys, 0⟩
def group (m : Members) (a : Rho × Mat) : Group := ⟨Y.s, m, a⟩
abbrev lots : ℕ := Y.shape.lots (Y.group ⟨[], [], []⟩ (0, 0))
/-- The place of the view that a message names under the terms of a session, or a number past all views. -/
def view (M : Bytes) : ℕ :=
  if h : ∃ e : Fin Y.U × ℕ, let τ := (shapeOf (Y.sh e.1)).terms []; τ.viewOf M >>= τ.place = .ok e.2 then h.choose.2 else Y.K * Y.row.L
/-- The bytes that the sampler of lot a reads, and the vector that it draws from the bytes D. -/
def reads (a : ℕ) : ℕ := if a < Y.shape.keyLots then 90112 else 200704
def drawn (a : ℕ) (D : Fin 270336 → Fin 256) : Pair :=
  if a < Y.shape.keyLots then (drawnVec 5 ![1, 7, 0, 0, 0, 0] (.ofFn D) 0, drawnVec 6 ![1, 3, 0, 0, 0, 0] (.ofFn D) 40960)
  else (drawnVec 5 ![1, 7, 49, 346, 519, 0] (.ofFn D) 0, drawnVec 6 ![1, 7, 49, Y.s.last, 0, 0] (.ofFn D) 102400)
/-- The identity keys as a scheme. They do not call H. -/
abbrev scheme : SigScheme Bytes fun _ => Out :=
  ⟨Bytes, Y.SK, Bytes, sample Y.keygen, fun k m => some <$> sample (Y.sign k m), fun pk m σ => pure (Y.O.verify 65 pk m σ = true)⟩
/-- The vouches of the model's game are tokens that name their string. The reductions pay for the code's signatures apart. -/
abbrev tokens : SigScheme Bytes fun _ => Out := ⟨Unit, Unit, Option Bytes, pure ((), ()), fun _ m => pure (some (some m)), fun _ m σ => pure (σ = some m)⟩
/-- The setting of the model. All sessions serve the views from 0 on, each with its own keys. -/
abbrev G : Dealing.Setting where
  toSetting := ⟨Y.s.n, Y.U, Y.row.L, Y.row.B, Y.lots, Y.shape.keyLots, Y.shape.kept (Y.group ⟨[], [], []⟩ (0, 0)), Y.row.b, 0, Y.C,
    ShortLived.Draw.pair Y.row.s1 Y.row.s2, ShortLived.Draw.pair Y.row.y1 Y.row.y2, tokens, fun pk t => pk.encode ++ t⟩
  K := Y.K
  ν := Y.s.slots
  reps := 16
  repsE := 10
  F := F
  Tag := Fin 10 → Fin 256
  view := Y.view
  Bits := Fin 270336 → Fin 256
  shape a := Y.drawn a
  terms _ k := zeros k
  covers t v := v / Y.row.L = (t.drop 64).length
  coords := Y.coords
  first _ := 0
  chunks := Dealing.Witness.chunksOf Y.lots Y.shape.keyLots (Y.K * Y.row.L)
  lay := Dealing.Witness.layOf _ _ _
abbrev Table := (z : Point Y.G) → z.Ans
structure Ok : Prop where
  (wide : Wide) (size : Y.s.Ok) (corrupt : Y.C.card = Y.s.f) (keys : 1 ≤ Y.K ∧ 1 ≤ Y.row.L)
  (row : Y.row.b = Y.s.bits ∧ Y.row.s1 = [1, 7] ∧ Y.row.s2 = [1, 3] ∧ Y.row.y1 = [1, 7, 49, 346, 519] ∧ Y.row.y2 = [1, 7, 49, Y.s.last])
  (shapes : ∀ κ, let sh := shapeOf (Y.sh κ); sh.Fits (Y.group ⟨[], [], []⟩ (0, 0)) ∧
    { sh with note := [], first := 0, attempt := 0 } = Y.shape ∧ ∀ κ', (shapeOf (Y.sh κ')).note = sh.note → (shapeOf (Y.sh κ')).first = sh.first)
  (coords : ∀ y, ofVals (.ofFn (Y.coords y)) 0 = y) (onto : Surjective Y.coords)
  (lengths : Refine.RangeKeys.Code.Lengths Y.O.toRange) (score : ∀ w t, Y.O.score w t < 2 ^ 32)
  (runs : ∀ O : Oracles, Refine.RangeKeys.Code.Lengths O.toRange → (∀ w t, O.score w t < 2 ^ 32) → Runs (Y.X O) O)
end Setting
variable {Y : Setting}
abbrev Party (Y : Setting) := Fin Y.s.n
abbrev Lot (Y : Setting) := Fin Y.lots
abbrev Op := _root_.RangeKeys.Op
abbrev Masks (Y : Setting) := (Fin 16 → Fq) × (Fin 10 → Fq)
abbrev Entries (Y : Setting) := Fin Y.G.V → Option (Fin Y.G.V × Vec 6 (ZMod 16))

/-! ## Values of the model as rows -/

def flat {n k : ℕ} (v : Fin n → Fin k → Fq) : Vals := (List.ofFn fun a => List.ofFn (v a)).flatten
/-- Points of the four rows of each view, nine values each. -/
def rowVals (r : Fin Y.G.V → Fin 4 → F) : Vals := (List.ofFn fun v => flat fun k => Y.coords (r v k)).flatten
/-- The points of a party in the low row and in the high row. -/
def lowOf (h : Dealing.Holding Y.G) (m : Masks Y) : Vals :=
  flat h.seed ++ (flat h.op).take (17 * Y.shape.keyLots) ++ List.ofFn h.master ++ rowVals h.rows ++ List.ofFn m.1
def highOf (h : Dealing.Holding Y.G) (m : Masks Y) : Vals := flat h.packed ++ List.ofFn m.2
/-- The holding and the mask points that two rows give. -/
def holdingFrom (Y : Setting) (low high : Vals) (extra : Bytes) : Dealing.Holding Y.G × Masks Y :=
  let o := 17 * Y.lots; let k := o + 17 * Y.shape.keyLots
  (⟨fun a j => low[17 * a.val + j.val]!, fun a j => if a.val < Y.shape.keyLots then low[o + 17 * a.val + j.val]! else 0,
    fun j => low[k + j.val]!, fun v c => ofVals low (k + 17 + 36 * v.val + 9 * c.val), fun a j => high[Y.s.width * a.val + j.val]!, extra⟩,
    fun r => low[k + 17 + 36 * Y.G.V + r.val]!, fun r => high[Y.s.width * Y.lots + r.val]!)
/-- The weights of both tests, in the order in which the code reads them. -/
def weightVals (w : Weights Y.G) : Vals := (List.ofFn fun r => List.ofFn (w.f r).2 ++ List.ofFn (w.f r).1).flatten ++
  (List.ofFn fun r => List.ofFn (w.e r).2 ++ List.ofFn (w.e r).1).flatten
/-- The scores at both bases of dealer i, from the scores at the parties, and the scores at the parties from a header. -/
def atBases (g : Group) (i : ℕ) (sc : Scores Y.G) : Vals :=
  let carried (base : Vals) (n : ℕ) (rows : List Vals) := base.flatMap fun x =>
    blend (rows.take base.length) (lagrange (points (List.range' 1 base.length)) x) 0 n
  carried (g.lowBase i) 16 (.ofFn fun j => .ofFn (sc j).1) ++ carried (g.highBase i) 10 (.ofFn fun j => .ofFn (sc j).2)
def scoresIn (g : Group) (i : ℕ) (front : Bytes) : Scores Y.G := fun j =>
  let v := (readVals ((front.take g.headerLen).drop g.scoresAt) g.scores).toOption.getD []; let c := 16 * (g.s.f + 1)
  (fun r => (claimed (v.take c) (g.lowBase i) 16 (j.val + 1))[r.val]!, fun r => (claimed (v.drop c) (g.highBase i) 10 (j.val + 1))[r.val]!)
/-- The digests of key lots in a string, with zero for nonce lots. -/
def digestsIn (x : Bytes) (a : Lot Y) : Dig := if a.val < Y.shape.keyLots then fix 64 (x.drop (64 * a.val)) else 0
/-- The opening that 51 bytes stand for. -/
def opIn (x : Bytes) : Op := fun k => (number (cut x (3 * k.val) 3) : Fq)
/-- The entries of a table. -/
def entriesOf (T : Table) : Entries Y := fun v => let e := T.entry v.val
  if e.nonce = noNonce then none else some (⟨e.nonce % Y.G.V, Nat.mod_lt _ v.pos⟩, e.w1)
def entriesIn (Y : Setting) (x : Bytes) : Entries Y := (readTable Y.O Y.s x).toOption.elim (fun _ => none) entriesOf

/-! ## An honest dealing, read from the tables -/
section Dealer
variable (T : Y.Table) (A : Mat) (κ : Fin Y.U) (i : Party Y)
def coinsOf : Coins Y.G := T (.coins κ i)
def drawOf (a : Lot Y) : (Fin 270336 → Fin 256) × Op := T (.draw (κ, i, a) ((coinsOf T κ i).seed a).1)
def padOf (a : Lot Y) : Dig × _root_.RangeKeys.Cover Y.G.toSetting := T (.commit (κ, i, a) (drawOf T κ i a).2)
def heldOf (l : Party Y) : Dealing.Holding Y.G := let c := coinsOf T κ i
  ⟨fun a => Dealing.poly (c.seed a).1 (c.seed a).2 l, fun a => if a.val < Y.G.ks then Dealing.poly (drawOf T κ i a).2 (c.opCoef a) l else 0,
    Dealing.poly c.master.1 c.master.2 l, fun v k => Locks.evalRow (c.rows v k) (Y.G.x l),
    fun a => Dealing.Packed.share (modq (Y.drawn a (drawOf T κ i a).1).1) (c.extra a) l, []⟩
/-- Both rows of points of party l. -/
def pointsOf (l : Party Y) : Vals :=
  lowOf (heldOf T κ i l) ((coinsOf T κ i).maskAt l) ++ highOf (heldOf T κ i l) ((coinsOf T κ i).maskAt l)
/-- Seeds, master, rows at zero and masks: the values that the dealer draws. -/
def freshOf : Vals := let c := coinsOf T κ i
  flat (fun a => (c.seed a).1) ++ List.ofFn c.master.1 ++ rowVals (fun v k => c.rows v k 0) ++ List.ofFn (fun r => (c.maskF r).1) ++
    flat fun u r => (c.maskE r).1 u
/-- What the model's game shows of the dealing. -/
def outOf : DealOut Y.G := let c := coinsOf T κ i
  let bodies a := _root_.RangeKeys.content (G := Y.G.toSetting) A a (Y.drawn a (drawOf T κ i a).1) + (padOf T κ i a).2
  let listed (a : Lot Y) : Op := if a.val < Y.G.ks then 0 else (drawOf T κ i a).2 + (T (.list κ i c.master.1 a) : Op)
  let roots l : Dig := T (.root κ i l (T (.salt κ i l)) (heldOf T κ i l) (c.maskAt l))
  let hd : Dig := T (.header κ i (fun a => (padOf T κ i a).1) bodies (listed, []) roots)
  ⟨hd, fun a => (padOf T κ i a).1, bodies, listed, roots, fun l => if l ∈ Y.C then some (heldOf T κ i l) else none,
    fun l => if l ∈ Y.C then some (c.maskAt l) else none, fun l => (heldOf T κ i l).scores (T (.weights κ i hd)) (c.maskAt l)⟩
end Dealer

/-! ## The oracles of a call -/

/-- A marked input of G under a label gives the named bytes and values. -/
abbrev Mark := String → Bytes → Option (Bytes × Vals)
def marked (O : Oracles) (k : Mark) : Oracles :=
  let find (l x : Bytes) := if h : ∃ s, label s = l ∧ (k s x).isSome then k h.choose x else none
  { O with
    g := fun l x => (find l x).elim (O.g l x) fun e => (e.1[·]!)
    gq := fun l x => (find l x).elim (O.gq l x) fun e => (fix 64 e.1, fun i => e.2[i.val]!)
    values := fun l x n => (find l x).elim (O.values l x n) fun e => (e.2[·]!) }
def Mark.or (k k' : Mark) : Mark := fun s x => (k s x).or (k' s x)
def Mark.any (l : List Mark) : Mark := fun s x => l.findSome? (· s x)
/-- The inputs under the label s that meet p. -/
def Mark.on (s : String) (p : Bytes → Prop) (y : Bytes × Vals) : Mark := fun s' x => if s' = s ∧ p x then some y else none
/-- The seed and the matrix are a. -/
def based (Y : Setting) (a : Rho × Mat) : Oracles :=
  { marked Y.O fun s _ => if s = "freshet/rho" then some (.ofFn a.1, []) else none with
    mat := fun ρ => if ρ = a.1 then a.2 else Y.O.mat ρ }
/-- The byte form of a point, in a call of session κ under the name sid, by a party with the seed own of its spice. A table is read behind
the digest pd of the plan and its keys, with entries numbered by session, so the same bytes stand for different points in two sessions. -/
def form (κ : Fin Y.U) (sid own : Bytes) (pd : Dig) : Point Y.G → Option (String × Bytes)
  | .commit e op => if e.1 = κ ∧ e.2.2.val < Y.G.ks then
      some ("freshet/commit", sid ++ lotName (e.2.1.val + 1) e.2.2 ++ seedBytes (.ofFn op)) else none
  | .draw e σ => if e.1 = κ then some ("freshet/draw", sid ++ lotName (e.2.1.val + 1) e.2.2 ++ seedBytes (.ofFn σ)) else none
  | .g (.table x e) => if x.take 64 = .ofFn pd ∧ e = Y.G.ents κ (entriesIn Y (x.drop 64)) then some ("freshet/table", le 1 Y.s.n ++ x.drop 64) else none
  | .g (.digest x) => some ("freshet/digest", x)
  | .g (.mult d) => some ("freshet/multipliers", .ofFn d)
  | .g (.tag d b i j y) => some ("freshet/tag",
      .ofFn d ++ le 1 b.toNat ++ spice Y.O own b.toNat (.ofFn d) ++ le 1 (i.val + 1) ++ le 1 (j.val + 1) ++ enc y)
  | .g (.check d i y) => some ("freshet/check", .ofFn d ++ le 1 (i.val + 1) ++ enc y)
  | .g (.key d i y) => some ("freshet/key", .ofFn d ++ le 1 (i.val + 1) ++ enc y)
  | .g (.salt d φ) => some ("freshet/salt", .ofFn d ++ encs (.ofFn φ))
  | .g (.pad d i y) => some ("freshet/pad", .ofFn d ++ le 1 (i.val + 1) ++ enc y)
  | _ => none
/-- The bytes and values of an answer. -/
def shown : (z : Point Y.G) → z.Ans → Bytes × Vals
  | .commit .., v => (.ofFn v.1, .ofFn v.2.1)
  | .draw .., v => (.ofFn v.1, .ofFn v.2)
  | .g (.table ..), v | .g (.digest _), v | .g (.tag ..), v | .g (.check ..), v | .g (.key ..), v | .g (.salt ..), v => (.ofFn v, [])
  | .g (.mult _), v => ([], flat fun k => Y.coords (v k))
  | .g (.pad ..), v => ([], .ofFn v)
  | _, _ => ([], [])
/-- H and each input with a byte form answer from the table, and the marks k go first. -/
def tabled (a : Rho × Mat) (T : Y.Table) (κ : Fin Y.U) (sid own : Bytes) (pd : Dig) (k : Mark) : Oracles :=
  { marked (based Y a) (k.or fun s x => if h : ∃ z, form κ sid own pd z = some (s, x) then some (shown h.choose (T h.choose)) else none) with
    h := fun x => T (.h x) }
/-- The points that party l reads in a parcel from dealer i, under its seed for this dealer. -/
def parcelPoints (O : Oracles) (g : Group) (sid : Bytes) (i l : ℕ) (pc seed : Bytes) : Vals :=
  let n := Y.shape.low g + Y.shape.high g; let y := stream O sid i l (O.decaps seed (pc.take 1568)) n
  if g.Streams i l then y else addVals y ((readVals (pc.drop 1568) n).toOption.getD [])
/-- The holding under the root of a corrupt dealer's parcel, and the point of its header. -/
def parcelHolding (g : Group) (sid : Bytes) (i l : Party Y) (pc seed : Bytes) : Dealing.Holding Y.G × Masks Y :=
  let v := parcelPoints (Y := Y) Y.O g sid (i + 1) (l + 1) pc seed
  holdingFrom Y (v.take (Y.shape.low g)) (v.drop (Y.shape.low g)) pc
def rootsIn (front : Bytes) (j : Party Y) : Dig := fix 64 (front.drop (128 + 64 * j.val))
def headerPoint (g : Group) (κ : Fin Y.U) (i : Party Y) (front : Bytes) : Point Y.G :=
  .header κ i (digestsIn (front.drop (g.headerLen + 7219))) 0 (0, front.take g.scoresAt) (rootsIn front)

end Refine.Freshet.Whole
