import MoulinTables.Statement.Two.Engine.Frame

/-! # Frazil on the engine in two rounds: the program of a batch

Attempts with their kits and coins share one batch (section 2 of proofs/frazil.md). A request fixes their numbers. As in `Engine/Program`, panels,
bundles of packed places, the rows of the check and the reading of its coins come from a *layout*, which may be any that meets the engine's rules, and a kept place
whose mask is a lifted bit is written as an open place that this bit covers. No batch has a link, so no coin is expanded, and each of the three check rings
is tested in each batch. -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinCores.Run (val total drawn const times lin quad squared)
open MoulinCores.Circuits (Bit number square root)

namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
variable (F C C') in
/-- Panels, the rows of the check, the bundle of a packed place with its way into the messages, and the reading of coins from an answer of the hash. -/
structure Layout where
  (panel : F.Spot → Finset p.Party) (wide narrow : Finset p.Party)
  (lines : List (F.setting C C').Line) (pair : (F.setting C C').Line → F.A × Option F.B)
  scale : (c : (F.setting C C').Rg) → (F.setting C C').Line → ((F.setting C C').ring c).Λ
  (blocks : (F.setting C C').Rg → List ℕ) (layout : (F.setting C C').Rg → F.R.Slot → ℕ → Option ℕ)
  (bundle : F.Spot → Option F.Bundle) (pack : (x : F.Spot) → (b : F.Bundle) → (F.kind x.sort).Pack (F.carrier b))
  coins : ℕ → (F.setting C C').Coins × F.Tail → (F.setting C C').Coins := fun _ => Prod.fst
variable (F C C') in
/-- A wire of the kind `s`. -/
abbrev Line (s : Sort' p) := (F.setting C C').Wire (F.kind s)
/-- The attempt of a value. -/
def Lifted.index : F.Lifted → F.Index | wide a .. | narrow a .. | low a _ => a
def Root.index : F.Root → F.Index | mask l => l.index | sign a _ | cell a _ => a
def Spot.index : F.Spot → F.Index
  | square r => r.index | lifted l => l.index | wide a .. | narrow a .. | cover a _ | toss a _ | cells a _ | difference a | gram a _ => a
/-- The slot of a place. Residues modulo `P` lie in the first slot. -/
def Spot.slot : F.Spot → F.R.Slot | gram .. => default | x => F.slot x.index

/-! ## Wires -/
/-- The wire `μ + e` of a kept place. -/
def held (x : F.Spot) : F.Line C C' x.sort := .held (G := F.setting C C') x x.slot none (·.2 x)
/-- A drawn value of the kind `k`. -/
def draw (s : F.R.Slot) (k : Sort' p) (piece : F.Sources → (F.kind k).V) : F.Line C C' k := drawn (G := F.setting C C') s _ fun t => piece t.1
/-- A value that is known to `l`. -/
def owned (s : F.R.Slot) (k : Sort' p) (l : p.Party) (piece : F.Sources → (F.kind k).V) : F.Line C C' k := .known s l fun t => val _ (piece t.1)
/-- The value under a square, and its parity as a bit. -/
def rootWire (r : F.Root) : F.Line C C' (.ring r.size) := draw (F.slot r.index) _ (·.root r)
def parityWire (r : F.Root) : F.Line C C' .bit := draw (F.slot r.index) _ fun t => parity (t.root r)
/-- This bit as a value of its ring, on the reply to the square. -/
def upWire (r : F.Root) : F.Line C C' (.ring r.size) :=
  times (fun e => Ring.inverse (-1 - 2 * root (e (.square r)))) ((rootWire r).add (const (F.slot r.index) _ fun e => -root (e (.square r))))
/-- The bit that opened under a lifted mask, as a value of the ring of the mask. -/
def bitWire (l : F.Lifted) : F.Line C C' (.ring (Root.mask l).size) :=
  let e (e : F.Values) : ZMod (2 ^ ((Root.mask l).size.val + 1)) := ZMod.val (n := 2) (e (.lifted l))
  (const (F.slot l.index) _ e).add (times (fun y => 1 - 2 * e y) (upWire (.mask l)))
/-- An integer multiple, read modulo `2^(n + 1)`. -/
def scaleTo {m : Fin 22} (n : Fin 22) (c : ℤ) (w : F.Line C C' (.ring m)) : F.Line C C' (.ring n) := w.map fun _ => F.words.scale m n c
/-- `c x` at a place of a nonce, for `x = ∑ 2^b (m_b ⊕ s) - 15 s` or `- 31 s`. -/
def nonceWire (a : F.Index) (n : Fin 22) (c : ℤ) : Entry → F.Line C C' (.ring n)
  | .inl i => total (F.slot a) (scaleTo n (-15 * c) (upWire (.sign a (.inl i))) ::
      (List.finRange 4).map fun b => scaleTo n (2 ^ b.val * c) (bitWire (.wide a i b)))
  | .inr i => total (F.slot a) (scaleTo n (-31 * c) (upWire (.sign a (.inr i))) ::
      (List.finRange 5).map fun b => scaleTo n (2 ^ b.val * c) (bitWire (.narrow a i b)))
def wideWire (a : F.Index) (i : Fin (5 * 256)) : Option (Fin F.wide.drawn) ⊕ F.wide.gates.Gate → F.Line C C' .bit
  | .inl none => parityWire (.sign a (.inl i)) | .inl (some b) => draw (F.slot a) _ (·.wide a i b) | .inr x => held (.wide a i x)
def narrowWire (a : F.Index) (i : Fin (6 * 256)) : Option (Fin F.narrow.drawn) ⊕ F.narrow.gates.Gate → F.Line C C' .bit
  | .inl none => parityWire (.sign a (.inr i)) | .inl (some b) => draw (F.slot a) _ (·.narrow a i b) | .inr x => held (.narrow a i x)
def tossWire (a : F.Index) : Fin F.kit.drawn ⊕ F.kit.toss.Gate → F.Line C C' .bit
  | .inl b => draw (F.slot a) _ (·.coin a b) | .inr x => held (.toss a x)
def cellsWire (a : F.Index) : (Fin p.row.cellBits ⊕ Fin p.row.top) ⊕ F.kit.cells.Gate → F.Line C C' .bit
  | .inl (.inl b) => parityWire (.cell a (p.row.topBit b))
  | .inl (.inr i) => lin (G := F.setting C C') (F.slot a) (F.kit.above i) (fun _ => ()) (tossWire a)
  | .inr x => held (.cells a x)
/-- The form of a bit that opens under a lifted mask. -/
def liftedForm : F.Lifted → (F.setting C C').Form (F.kind .bit)
  | .wide a i b => quad (G := F.setting C C') (F.slot a) (F.wide.out b) (fun _ => ()) (wideWire a i)
  | .narrow a i b => quad (G := F.setting C C') (F.slot a) (F.narrow.out b) (fun _ => ()) (narrowWire a i)
  | .low a b => quad (G := F.setting C C') (F.slot a) (F.kit.low b) (fun _ => ()) (tossWire a)
/-- Coefficient `c` of `u - r`. The product `x_m s_(m - c)` has the sign `+` if `c ≤ m`. The key stands in the left factors, with the factor 2 on `s₂`. -/
def coverForm (a : F.Index) (c : Fin 256) : (F.setting C C').Form (F.kind (.ring p.row.wideTop)) :=
  let n := p.row.wideTop
  let key (k : ℤ) (m : Fin 256) (i : Entry) : F.Line C C' (.ring n) :=
    times (fun _ => if c ≤ m then k else -k) (.last (G := F.setting C C') (.ring n) (F.slot a, i))
  ⟨((List.finRange _).map fun i => (key 1 i.modNat (.inl (finProdFinEquiv (i.divNat, i.modNat - c))), nonceWire a n 1 (.inl i))) ++
    (List.finRange _).map fun i => (key 2 i.modNat (.inr (finProdFinEquiv (i.divNat, i.modNat - c))), nonceWire a n 1 (.inr i)),
    [times (fun _ => -1) (draw (F.slot a) _ fun t => ((t.piece a).1 c).val)]⟩
/-- `o - E_lo - ϱ`. -/
def differenceForm (a : F.Index) : (F.setting C C').Form (F.kind (.ring 21)) :=
  ⟨[], draw (F.slot a) (.ring 21) (fun t => (-(t.piece a).turn (t.round a) : Dial)) ::
    ((List.finRange 22).map fun b => scaleTo 21 (2 ^ b.val) (upWire (.cell a b))) ++
    (List.finRange _).map fun b => scaleTo 21 (-2 ^ b.val) (bitWire (.low a b))⟩
/-- Coefficient `i` of `g₀ Γ - γ`. -/
def gramForm (a : F.Index) (i : Fin 128) : (F.setting C C').Form (F.kind .wide) :=
  ⟨[], [.last (G := F.setting C C') .wide i, draw default .wide fun t => -(t.piece a).2.1 i]⟩
/-- The second form modulo a prime of `M₀`: scaled pieces, and the scaled reply. -/
def scaledWire (i : Fin 5) (piece : F.Sources → ℕ) (reply : F.Values → ℕ) : F.Line C C' (.small i) :=
  (draw default (.small i) fun t => (piece t : Wire.Res p i)).add (const default _ fun e => (reply e : Wire.Res p i))

/-! ## The program -/
namespace Order
variable (o : F.Order) (L : F.Layout C C')
/-- The attempt is in use. -/
def Has (a : F.Index) : Prop := a.val < o.attempts
def role (x : F.Spot) : (F.setting C C').Role (F.kind x.sort) := if o.Has x.index then match x with
  | .square r => .opened (L.panel (.square r)) (squared (rootWire r)) .fixed
  | .wide a i x => .kept (L.panel (.wide a i x)) (quad (G := F.setting C C') (F.slot a) (F.wide.gates.form x) (fun _ => ()) (wideWire a i))
  | .narrow a i x => .kept (L.panel (.narrow a i x)) (quad (G := F.setting C C') (F.slot a) (F.narrow.gates.form x) (fun _ => ()) (narrowWire a i))
  | .toss a x => .kept (L.panel (.toss a x)) (quad (G := F.setting C C') (F.slot a) (F.kit.toss.form x) (fun _ => ()) (tossWire a))
  | .cells a x => .kept (L.panel (.cells a x)) (quad (G := F.setting C C') (F.slot a) (F.kit.cells.form x) (fun _ => ()) (cellsWire a))
  | .lifted l => .opened (L.panel (.lifted l)) ⟨(liftedForm l).prods, parityWire (.mask l) :: (liftedForm l).lin⟩ .covered
  | .cover a c => .opened (L.panel (.cover a c)) (coverForm a c) .covered
  | .difference a => .opened (L.panel (.difference a)) (differenceForm a) .covered
  | .gram a i => .opened (L.panel (.gram a i)) (gramForm a i) .covered
  else .idle
end Order
/-- The round of a place that is in use. The file proofs/frazil.md fixes no rounds. This is one schedule, and not the one that it prices. -/
def Spot.round : F.Spot → ℕ
  | square _ | gram .. => 1 | wide _ _ x => F.wide.gates.layer x | narrow _ _ x => F.narrow.gates.layer x | toss _ x => F.kit.toss.layer x
  | cells _ x => F.kit.toss.depth + F.kit.cells.layer x
  | lifted (.wide ..) => F.wide.gates.depth + 1 | lifted (.narrow ..) => F.narrow.gates.depth + 1 | lifted (.low ..) => F.kit.toss.depth + 1
  | cover .. => max F.wide.gates.depth F.narrow.gates.depth + 2 | difference _ => F.kit.toss.depth + 2
variable (F) in
def depth : ℕ := max (max F.wide.gates.depth F.narrow.gates.depth + 2) (F.kit.toss.depth + max F.kit.cells.depth 2)
namespace Order
variable (o : F.Order) (L : F.Layout C C')
def out : (s : Sort' p) → F.Made s → Option ((F.setting C C').Output (F.kind s))
  | .bit, (a, j) => if o.Has a then some ⟨lin (G := F.setting C C') (F.slot a) (F.kit.verdict j) (fun _ => ()) (cellsWire a), none, ∅⟩ else none
  | .ring n, (a, i) => if o.Has a ∧ n = i.elim (fun _ => p.row.wideTop) fun _ => p.row.narrowTop then some ⟨nonceWire a n 1 i, none, ∅⟩ else none
  | .zero, (a, i) => if o.Has a then some ⟨draw default _ (·.μ a i), none, ∅⟩ else none
  | .lane s, (a, i) => if o.Has a ∧ i.val % (p.T - p.f) = s.val then some ⟨draw default _ (·.μ a i), none, ∅⟩ else none
  | .small i, .second a c => if o.Has a then some ⟨scaledWire i (fun t => scaled (modulus p.seeds) ((t.piece a).1 c, (t.round a).1 c))
      fun e => near (modulus p.seeds) (a := 2 ^ (p.row.wideTop.val + 1)) (e (.cover a c)), none, ∅⟩ else none
  | .small i, .gram a c => if o.Has a then some ⟨scaledWire i (fun t => scaled (modulus p.seeds) ((t.piece a).2.1 c, (t.round a).2.1 c))
      fun e => near (modulus p.seeds) (a := prime) (e (.gram a c)), none, ∅⟩ else none
  | .small i, .mask a => if o.Has a then some ⟨scaledWire i (fun t => (t.piece a).2.2.val)
      fun e => near (modulus p.seeds) (a := 2 ^ 22) (e (.difference a)), none, ∅⟩ else none
  | .small i, .label a g e => if o.Has a then some ⟨owned default _ g (·.label a g i e), none, {g}⟩ else none
  | .small i, .delta g e => if 0 < o.attempts then some ⟨owned default _ g (·.delta g i e), none, {g}⟩ else none
  | .key, (a, l, b) => if o.Has a then some ⟨owned (F.slot a) _ l (·.seed a l b), none, {l}⟩ else none
  | .toss, (a, x) => if a.val < o.coins then some (match x with
      | .inr (l, 0) => ⟨owned default _ l (·.toss a x), none, {l}⟩ | x => ⟨draw default _ (·.toss a x), none, ∅⟩) else none
/-- The program of a request. The one public test asks that squares are even. -/
def program : (F.setting C C').Program where
  preparers := p.preparers
  targets := p.preparers
  round x := if o.Has x.index then x.round else 0
  role := o.role L
  mask x t := t.2 x
  maskSlot x := x.slot
  depth := F.depth
  test r e := r = 1 → ∀ x, parity (e (.square x)) = 0
  allowed _ _ := True
  claim _ := none
  reads _ _ := none
  needs | .ring n, _ => 0 < o.attempts ∧ n = p.row.wideTop | .wide, _ => 0 < o.attempts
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
       | .ring n, .more false => some (F.words.into n)
       | .wide, .more true => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, by
          rintro _ ⟨v, rfl⟩
          exact (one_mul _).congr_left.trans ⟨fun h => (congrArg F.pr h).trans (map_zero _),
            fun h => (congrArg F.up ((F.back v).symm.trans h)).trans (map_zero _)⟩⟩
       | _, _ => none
  lines := L.lines
  pair := L.pair
  scale := L.scale
  blocks := L.blocks
  layout := L.layout
  bundle := L.bundle
  pack := L.pack
  coins := L.coins
/-- The sizes are within the profile. -/
def Fits : Prop := o.attempts ≤ F.most ∧ o.coins ≤ F.most
end Order

/-- The matching for rule (W2). A matched piece is the hidden piece of a mask, of `r` or of `γ`, the bit under a square, or the number `o`. The rest of the
hidden stream holds the squares in place of the values under them, but for the signs, whose hidden pieces it keeps. The gates that read the top bits of `o` come last in the order. -/
def matching (P : (F.setting C C').Program) : (F.setting C C').Matching where
  piece t
    | .lifted l => parity (∑ U, (t U).1.root (.mask l))
    | .cover a c => (((t C').1.piece a).1 c).val
    | .difference a => (number fun b => parity (∑ U, (t U).1.root (.cell a b)) : Dial)
    | .gram a i => ((t C').1.piece a).2.1 i
    | x => (t C').2 x
  rest t := ({ (t C').1 with
      root r := match r with
        | .mask l => if P.Opens (.lifted l) .covered then square (∑ U, (t U).1.root (.mask l)) else (t C').1.root (.mask l)
        | .cell a b => if P.Opens (.difference a) .covered then square (∑ U, (t U).1.root (.cell a b)) else (t C').1.root (.cell a b)
        | r => (t C').1.root r
      piece a := let y := (t C').1.piece a
        (fun c => if P.Opens (.cover a c) .covered then 0 else y.1 c, fun i => if P.Opens (.gram a i) .covered then 0 else y.2.1 i, y.2.2) },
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
/-- The layouts meet the engine's rules on panels, rows, bundles and coins. -/
def Ok : Prop := ∀ o : F.Order, o.Fits → let P := o.program (X.layout o)
  (∀ x S φ, (P.role x = .kept S φ ∨ ∃ how, P.role x = .opened S φ how) → P.Panel S φ) ∧
  (P.wide ⊆ P.preparers ∧ 2 * p.f + 1 ≤ #P.wide) ∧ (P.narrow ⊆ P.preparers ∧ p.f + 1 ≤ #P.narrow) ∧ (P.lines.Nodup ∧ ∀ l, l ∈ P.lines) ∧
  (∀ c, (P.blocks c).length ≤ F.top ∧ ∀ b ∈ P.blocks c, 1 ≤ b ∧ b ≤ 8) ∧
  (∀ c o W v s, if P.Folds c then ∀ i ≤ (P.entries c o W v s).length, ∃! n, n < (P.blocks c).prod ∧ P.layout c s n = some i
    else P.entries c o W v s = [] ∨ 3 * p.f + 1 ≤ #P.preparers) ∧ P.Separates ∧
  (∀ x b, P.bundle x = some b → P.Spare ∧ P.Checked x ∧ P.round x = P.when (.bundle b)) ∧ P.Fair
end Rules
end Frame

/-- **The program is sealed and meets the rules of the engine.** This is the part on rules of Lemma 1, with its changes (e) and (f). -/
def ProgramGood : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C'),
  F.Ok → X.Ok → X.profile.Ok Frame.matching ∧ ∀ o : F.Order, (o.program (X.layout o)).Sealed ∧ ¬ (o.program (X.layout o)).Linked

end MoulinTables.Two.Run
