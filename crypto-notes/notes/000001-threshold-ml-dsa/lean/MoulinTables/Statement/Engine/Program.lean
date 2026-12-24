import MoulinTables.Statement.Engine.Frame

/-! # Frazil on the engine: the program of a batch

Nonces, kits and coins share one batch (section 2 of proofs/frazil.md). A request fixes their numbers. Panels, bundles of packed places
and the rows of the check come from a *layout*, which may be any that meets the engine's rules. A kept place whose mask is a lifted bit is
written as an open place that this bit covers. It has the same messages and the same row. A layout also names the check ring for values modulo
powers of 2, which Verdict tests beside `K`, and says how the coins of the check are read from an answer of the hash. No batch has a link, so no opened coin is expanded. -/
noncomputable section
namespace MoulinTables.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinCores.Run (val total drawn const times lin quad squared)
open MoulinCores.Circuits (Bit number square root)

namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
variable (F C C') in
/-- Panels, the rows of the check, and the bundle of a packed place with its way into the messages. -/
structure Layout where
  (panel : F.Spot → Finset p.Party) (wide narrow : Finset p.Party)
  (lines : List (F.setting C C').Line) (pair : (F.setting C C').Line → F.A × Option F.B)
  scale : (c : (F.setting C C').Rg) → (F.setting C C').Line → ((F.setting C C').ring c).Λ
  (blocks : (F.setting C C').Rg → List ℕ) (layout : (F.setting C C').Rg → F.R.Slot → ℕ → Option ℕ)
  (bundle : F.Spot → Option F.Bundle) (pack : (x : F.Spot) → (b : F.Bundle) → (F.kind x.sort).Pack (F.carrier b))
  /-- The batch takes the second check ring for values modulo powers of 2. -/
  small : Bool := false
  /-- How the coins of a round are read from an answer of the hash, which holds a tuple and a stream. -/
  coins : ℕ → (F.setting C C').Coins × F.Tail → (F.setting C C').Coins := fun _ => Prod.fst
variable (F C C') in
/-- A wire of the kind `s`. -/
abbrev Line (s : Sort' p) := (F.setting C C').Wire (F.kind s)
/-- The item of a value: a nonce (`true`) or a kit, with its index. -/
def Lifted.item : F.Lifted → Bool × F.Index | wide a .. | narrow a .. => (true, a) | low a _ => (false, a)
def Root.item : F.Root → Bool × F.Index | mask l => l.item | sign a _ => (true, a) | cell a _ => (false, a)
def Spot.item : F.Spot → Bool × F.Index
  | square r => r.item | lifted l => l.item | wide a .. | narrow a .. | cover a _ => (true, a) | toss a _ | cells a _ | difference a => (false, a)
/-- The slot of an item. -/
def slotOf (y : Bool × F.Index) : F.R.Slot := if y.1 then F.nonceSlot y.2 else F.kitSlot y.2

/-! ## Wires -/
/-- The wire `μ + e` of a kept place. -/
def held (x : F.Spot) : F.Line C C' x.sort := .held (G := F.setting C C') x (slotOf x.item) none (·.2 x)
/-- A drawn value of the kind `k`. -/
def draw (s : F.R.Slot) (k : Sort' p) (piece : F.Sources → (F.kind k).V) : F.Line C C' k := drawn (G := F.setting C C') s _ fun t => piece t.1
/-- A value that is known to `l`. -/
def owned (s : F.R.Slot) (k : Sort' p) (l : p.Party) (piece : F.Sources → (F.kind k).V) : F.Line C C' k := .known s l fun t => val _ (piece t.1)
/-- The value under a square, and its parity as a bit. -/
def rootWire (r : F.Root) : F.Line C C' (.ring r.size) := draw (slotOf r.item) _ (·.root r)
def parityWire (r : F.Root) : F.Line C C' .bit := draw (slotOf r.item) _ fun t => parity (t.root r)
/-- This bit as a value of its ring, on the reply to the square. -/
def upWire (r : F.Root) : F.Line C C' (.ring r.size) :=
  times (fun e => Ring.inverse (-1 - 2 * root (e (.square r)))) ((rootWire r).add (const (slotOf r.item) _ fun e => -root (e (.square r))))
/-- The bit that opened under a lifted mask, as a value of the ring of the mask. -/
def bitWire (l : F.Lifted) : F.Line C C' (.ring (Root.mask l).size) :=
  let e (e : F.Values) : ZMod (2 ^ ((Root.mask l).size.val + 1)) := ZMod.val (n := 2) (e (.lifted l))
  (const (slotOf l.item) _ e).add (times (fun y => 1 - 2 * e y) (upWire (.mask l)))
/-- An integer multiple, read modulo `2^(n + 1)`. -/
def scaleTo {m : Fin 22} (n : Fin 22) (c : ℤ) (w : F.Line C C' (.ring m)) : F.Line C C' (.ring n) := w.map fun _ => F.words.scale m n c
/-- `c x` at a place of a nonce, for `x = ∑ 2^b (m_b ⊕ s) - 15 s` or `- 31 s`. -/
def nonceWire (a : F.Index) (n : Fin 22) (c : ℤ) : Entry → F.Line C C' (.ring n)
  | .inl i => total (F.nonceSlot a) (scaleTo n (-15 * c) (upWire (.sign a (.inl i))) ::
      (List.finRange 4).map fun b => scaleTo n (2 ^ b.val * c) (bitWire (.wide a i b)))
  | .inr i => total (F.nonceSlot a) (scaleTo n (-31 * c) (upWire (.sign a (.inr i))) ::
      (List.finRange 5).map fun b => scaleTo n (2 ^ b.val * c) (bitWire (.narrow a i b)))
def wideWire (a : F.Index) (i : Fin (5 * 256)) : Option (Fin F.wide.drawn) ⊕ F.wide.gates.Gate → F.Line C C' .bit
  | .inl none => parityWire (.sign a (.inl i)) | .inl (some b) => draw (F.nonceSlot a) _ (·.wide a i b) | .inr x => held (.wide a i x)
def narrowWire (a : F.Index) (i : Fin (6 * 256)) : Option (Fin F.narrow.drawn) ⊕ F.narrow.gates.Gate → F.Line C C' .bit
  | .inl none => parityWire (.sign a (.inr i)) | .inl (some b) => draw (F.nonceSlot a) _ (·.narrow a i b) | .inr x => held (.narrow a i x)
def tossWire (a : F.Index) : Fin F.kit.drawn ⊕ F.kit.toss.Gate → F.Line C C' .bit
  | .inl b => draw (F.kitSlot a) _ (·.coin a b) | .inr x => held (.toss a x)
def cellsWire (a : F.Index) : (Fin 7 ⊕ Fin 123) ⊕ F.kit.cells.Gate → F.Line C C' .bit
  | .inl (.inl b) => parityWire (.cell a ⟨15 + b.val, by omega⟩)
  | .inl (.inr i) => lin (G := F.setting C C') (F.kitSlot a) (F.kit.above i) (fun _ => ()) (tossWire a)
  | .inr x => held (.cells a x)
/-- The form of a bit that opens under a lifted mask. -/
def liftedForm : F.Lifted → (F.setting C C').Form (F.kind .bit)
  | .wide a i b => quad (G := F.setting C C') (F.nonceSlot a) (F.wide.out b) (fun _ => ()) (wideWire a i)
  | .narrow a i b => quad (G := F.setting C C') (F.nonceSlot a) (F.narrow.out b) (fun _ => ()) (narrowWire a i)
  | .low a b => quad (G := F.setting C C') (F.kitSlot a) (F.kit.low b) (fun _ => ()) (tossWire a)
/-- Coefficient `c` of `u - r`. The product `x_m s_(m - c)` has the sign `+` if `c ≤ m`. The key stands in the left factors, with the factor 2 on `s₂`. -/
def coverForm (a : F.Index) (c : Fin 256) : (F.setting C C').Form (F.kind (.ring 16)) :=
  let key (n : Short) (m : Fin 256) (i : Entry) : F.Line C C' (.ring 16) :=
    times (fun _ => if c ≤ m then n else -n) (.last (G := F.setting C C') (.ring 16) (F.nonceSlot a, i))
  ⟨((List.finRange _).map fun i => (key 1 i.modNat (.inl (finProdFinEquiv (i.divNat, i.modNat - c))), nonceWire a 16 1 (.inl i))) ++
    (List.finRange _).map fun i => (key 2 i.modNat (.inr (finProdFinEquiv (i.divNat, i.modNat - c))), nonceWire a 16 1 (.inr i)),
    [times (fun _ => -1) (draw (F.nonceSlot a) _ (·.r a c))]⟩
/-- `o - E_lo - ϱ`. -/
def differenceForm (a : F.Index) : (F.setting C C').Form (F.kind (.ring 21)) :=
  ⟨[], draw (F.kitSlot a) (.ring 21) (fun t => (-(scaled (t.mask a, t.round a) : ℕ) : Dial)) ::
    ((List.finRange 22).map fun b => scaleTo 21 (2 ^ b.val) (upWire (.cell a b))) ++
    (List.finRange 15).map fun b => scaleTo 21 (-2 ^ b.val) (bitWire (.low a b))⟩

/-! ## The program -/
namespace Order
variable (o : F.Order) (L : F.Layout C C')
/-- The nonce or kit is in use. -/
def Has (y : Bool × F.Index) : Prop := y.2.val < if y.1 then o.nonces else o.kits
def role (x : F.Spot) : (F.setting C C').Role (F.kind x.sort) := if o.Has x.item then match x with
  | .square r => .opened (L.panel (.square r)) (squared (rootWire r)) .fixed
  | .wide a i x => .kept (L.panel (.wide a i x)) (quad (G := F.setting C C') (F.nonceSlot a) (F.wide.gates.form x) (fun _ => ()) (wideWire a i))
  | .narrow a i x => .kept (L.panel (.narrow a i x)) (quad (G := F.setting C C') (F.nonceSlot a) (F.narrow.gates.form x) (fun _ => ()) (narrowWire a i))
  | .toss a x => .kept (L.panel (.toss a x)) (quad (G := F.setting C C') (F.kitSlot a) (F.kit.toss.form x) (fun _ => ()) (tossWire a))
  | .cells a x => .kept (L.panel (.cells a x)) (quad (G := F.setting C C') (F.kitSlot a) (F.kit.cells.form x) (fun _ => ()) (cellsWire a))
  | .lifted l => .opened (L.panel (.lifted l)) ⟨(liftedForm l).prods, parityWire (.mask l) :: (liftedForm l).lin⟩ .covered
  | .cover a c => .opened (L.panel (.cover a c)) (coverForm a c) .covered
  | .difference a => .opened (L.panel (.difference a)) (differenceForm a) .covered
  else .idle
end Order
/-- The round of a place that is in use. The file proofs/frazil.md fixes no rounds. This is one schedule, and not the one that it prices. -/
def Spot.round : F.Spot → ℕ
  | square _ => 1 | wide _ _ x => F.wide.gates.layer x | narrow _ _ x => F.narrow.gates.layer x | toss _ x => F.kit.toss.layer x
  | cells _ x => F.kit.toss.depth + F.kit.cells.layer x
  | lifted (.wide ..) => F.wide.gates.depth + 1 | lifted (.narrow ..) => F.narrow.gates.depth + 1 | lifted (.low ..) => F.kit.toss.depth + 1
  | cover .. => max F.wide.gates.depth F.narrow.gates.depth + 2 | difference _ => F.kit.toss.depth + 2
variable (F) in
def depth : ℕ := max (max F.wide.gates.depth F.narrow.gates.depth + 2) (F.kit.toss.depth + max F.kit.cells.depth 2)
namespace Order
variable (o : F.Order) (L : F.Layout C C')
def out : (s : Sort' p) → F.Made s → Option ((F.setting C C').Output (F.kind s))
  | .bit, (a, j) => if a.val < o.kits then
      some ⟨lin (G := F.setting C C') (F.kitSlot a) (F.kit.verdict j) (fun _ => ()) (cellsWire a), none, ∅⟩ else none
  | .ring n, (a, i) => if a.val < o.nonces ∧ n = i.elim (fun _ => 16) fun _ => 15 then some ⟨nonceWire a n 1 i, none, ∅⟩ else none
  | .zero, (a, i) => if a.val < o.nonces then some ⟨draw default _ (·.μ a i), none, ∅⟩ else none
  | .lane s, (a, i) => if a.val < o.nonces ∧ i.val % (p.T - p.f) = s.val then some ⟨draw default _ (·.μ a i), none, ∅⟩ else none
  | .wide, (a, some c) => if a.val < o.nonces then
      some ⟨(draw default .wide fun t => (up (t.r a c) : Fp)).add (const default _ fun e => (up (e (.cover a c)) : Fp)), none, ∅⟩ else none
  | .wide, (a, none) => if a.val < o.kits then
      some ⟨(draw default .wide (·.mask a)).add (const default _ fun e => (widened (e (.difference a)) : Fp)), none, ∅⟩ else none
  | .key, (a, l, b) => if a.val < o.kits then some ⟨owned (F.kitSlot a) _ l (·.seed a l b), none, {l}⟩ else none
  | .guard, (a, l, b) => if a.val < o.kits then
      some (if b then ⟨draw default _ (·.guard a l b), none, ∅⟩ else ⟨owned default _ l (·.guard a l b), none, {l}⟩) else none
  | .toss, (a, x) => if a.val < o.coins then some (match x with
      | .inr (l, 0) => ⟨owned default _ l (·.toss a x), none, {l}⟩ | x => ⟨draw default _ (·.toss a x), none, ∅⟩) else none
/-- The program of a request. The one public test asks that squares are even. -/
def program : (F.setting C C').Program where
  preparers := p.preparers
  targets := p.preparers
  round x := if o.Has x.item then x.round else 0
  role := o.role L
  mask x t := t.2 x
  maskSlot x := slotOf x.item
  depth := F.depth
  test r e := r = 1 → ∀ x, parity (e (.square x)) = 0
  allowed _ _ := True
  claim _ := none
  reads _ _ := none
  needs | .ring n, _ => 0 < o.nonces ∧ n = 16
  out := o.out
  early _ _ := ()
  late _ _ := ()
  dealers := ∅
  numbers _ := ∅
  weight _ _ _ := 0
  bit _ c := c.elim
  factor _ c := c.elim
  side c := c.1.elim
  tied := 0
  layers _ := 0
  leafAt _ _ := none
  wide := L.wide
  narrow := L.narrow
  into | .bit, .two => some ⟨F.embE, F.pointsE.1, F.pointsE.2, 1, by
          rintro _ ⟨v, rfl⟩
          rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) v with rfl | rfl <;> simp [F.oneE]⟩
       | .ring n, .more false => if L.small then none else some (F.words.into n)
       | .ring n, .more true => if h : L.small ∧ n ≤ F.small.size then some (F.small.into n h.2) else none
       | _, _ => none
  lines := L.lines
  pair := L.pair
  scale := L.scale
  blocks := L.blocks
  layout := L.layout
  bundle := L.bundle
  pack := L.pack
  rings := some {.two, .more L.small}
  coins := L.coins
/-- The sizes are within the profile. -/
def Fits : Prop := o.nonces ≤ F.most ∧ o.kits ≤ F.most ∧ o.coins ≤ F.most
end Order

/-- The matching for rule (W2). A matched piece is the hidden piece of a mask or of `r`, the bit under a square, or the number `o`. The rest of the hidden
stream holds the squares in place of the values under them, but for the signs, whose hidden pieces it keeps. The gates that read the top bits of `o` come last in the order. -/
def matching (P : (F.setting C C').Program) : (F.setting C C').Matching where
  piece t
    | .lifted l => parity (∑ U, (t U).1.root (.mask l))
    | .cover a c => (t C').1.r a c
    | .difference a => (number fun b => parity (∑ U, (t U).1.root (.cell a b)) : Dial)
    | x => (t C').2 x
  rest t := ({ (t C').1 with
      root r := match r with
        | .mask l => if P.Opens (.lifted l) .covered then square (∑ U, (t U).1.root (.mask l)) else (t C').1.root (.mask l)
        | .cell a b => if P.Opens (.difference a) .covered then square (∑ U, (t U).1.root (.cell a b)) else (t C').1.root (.cell a b)
        | r => (t C').1.root r
      r a c := if P.Opens (.cover a c) .covered then 0 else (t C').1.r a c },
    fun x => if P.Matched x ∧ ¬ P.Opens x .covered then 0 else (t C').2 x)
  rank | .cells a x => P.depth + P.round (.cells a x) | x => P.round x
  gap _ _ _ _ := 0

variable (F C C') in
/-- The public rules: a layout for each request, and the reading of replies. -/
structure Rules where
  layout : F.Order → F.Layout C C'
  read : (F.setting C C').Program → ℕ → F.Str → Option (F.setting C C').Msg
namespace Rules
variable (X : F.Rules C C')
/-- The engine's profile. Other inputs of the hash for names hold no request. -/
def profile : (F.setting C C').Profile where
  parse | .inl o => if o.Fits then some ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩ else none | .inr _ => none
  read := X.read
  used := univ
  rowed := univ
  width := p.N + 2
/-- The layouts meet the engine's rules on panels, rows, bundles and coins. A ring of the batch checks each place in use, and the ring that it leaves out has no level. -/
def Ok : Prop := ∀ o : F.Order, o.Fits → let P := o.program (X.layout o)
  (∀ x S φ, (P.role x = .kept S φ ∨ ∃ how, P.role x = .opened S φ how) → P.Panel S φ) ∧
  (P.wide ⊆ P.preparers ∧ 2 * p.f + 1 ≤ #P.wide) ∧ (P.narrow ⊆ P.preparers ∧ p.f + 1 ≤ #P.narrow) ∧ (P.lines.Nodup ∧ ∀ l, l ∈ P.lines) ∧
  (∀ c, (P.blocks c).length ≤ F.top ∧ ∀ b ∈ P.blocks c, 1 ≤ b ∧ b ≤ 8) ∧
  (∀ c o W v s, if P.Folds c then ∀ i ≤ (P.entries c o W v s).length, ∃! n, n < (P.blocks c).prod ∧ P.layout c s n = some i
    else P.entries c o W v s = [] ∨ 3 * p.f + 1 ≤ #P.preparers) ∧ P.Separates ∧
  (∀ x b, P.bundle x = some b → P.Spare ∧ P.Checked x ∧ P.round x = P.when (.bundle b)) ∧ P.Fair ∧
  (∀ x, P.Checked x → P.Checks x.sort) ∧ ¬ P.Folds (.more !(X.layout o).small)
end Rules
end Frame

/-- **The program is sealed and meets the rules of the engine.** This is the part on rules of Lemma 1. -/
def ProgramGood : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C'),
  F.Ok → X.Ok → X.profile.Ok Frame.matching ∧ ∀ o : F.Order, (o.program (X.layout o)).Sealed ∧ ¬ (o.program (X.layout o)).Linked

end MoulinTables.Run
