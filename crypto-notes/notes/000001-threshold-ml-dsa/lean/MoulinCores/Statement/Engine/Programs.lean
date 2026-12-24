import MoulinCores.Statement.Engine.Frame
import SeedEngine.Statement.Simulator

/-! # Serac on the engine: the three programs

The batch of attempts is the program for cores of section 7 of proofs/seed-engine.md, and those for nonces and kits are in section 2 of
proofs/serac.md. A request fixes the program. Panels, bundles of packed places, the tree of the link and the rows of the check come
from a *layout*, which may be any that meets the engine's rules. Gates that read each other lie in one slot. Here all bits of a group of
places do, from the inputs to the top, in a slot that the index of the attempt and the group fix. Table F of proofs/serac.md takes this slot from the place
alone, which is the case of a rule that reads no index.
Each summand of a block has a dealer, who knows it over all sets without it. On rows with one line proofs/seed-engine.md and specs/serac.md take `f` dealers on
nested families and one value of their set. This form is not covered.

One reading differs from the two files under proofs in name alone. A kept place whose mask is a lifted bit is written as an open place that this bit covers. It
has the same messages and the same row.

A layout may name the rings that Verdict tests, and leave out a ring in which the program has nothing to test. If it names none, Verdict tests all
four rings, and in a ring with no row its message is pads alone. A layout also says how coins are read from an answer of the engine's hash, in
which order the tree takes its variables, and whether the first level of the check runs beside the tags, as in specs/seed-engine.md, or after them. An
answer of the model's hash still holds a tuple of ready coins, which serves unused entries and a stream that runs out. That file has no tuple
and reads the first coin through pages, and `Engine/Specified` pays for both steps. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.Negacyclic Finset Function Classical SeedEngine SeedEngine.Setting Circuits

/-! ## Wires -/
section Wires
variable {G : Setting} {k : Kind G.H G.σ} {Pub V : Type}
/-- A value, as an element of the ring of points. -/
def val {H σ : Type} (k : Kind H σ) (v : k.V) : k.W := ⟨k.up v, k.up_mem v⟩
/-- A sum of wires that lie in the slot `s`. It takes the slot of its first wire, and `s` if there is none. -/
def total (s : G.σ) (ws : List (G.Wire k)) : G.Wire k := ws.foldr .add (.public' s 0)
/-- A drawn value with these pieces. -/
def drawn (s : G.σ) (k : Kind G.H G.σ) (piece : G.Stream → k.V) : G.Wire k := .drawn s fun t => val k (piece t)
def const (s : G.σ) (k : Kind G.H G.σ) (c : G.Replies → k.V) : G.Wire k := .public' s fun e => val k (c e)
def times (c : G.Replies → k.V) (w : G.Wire k) : G.Wire k := w.map fun e => .times k (val k (c e))
/-- A sum of bits, on the wires `w`, with the public value `π`. -/
def lin (s : G.σ) (l : Lin Pub V) (π : G.Replies → Pub) (w : V → G.Wire G.bits) : G.Wire G.bits :=
  total s (const s _ (fun e => l.const (π e)) :: l.terms.map fun t => times (fun e => t.2 (π e)) (w t.1))
def quad (s : G.σ) (φ : Quad Pub V) (π : G.Replies → Pub) (w : V → G.Wire G.bits) : G.Form G.bits :=
  ⟨φ.prods.map fun t => (lin s t.1 π w, lin s t.2 π w), [lin s φ.lin π w]⟩
/-- The form `ϱ² + ϱ`. -/
def squared (ϱ : G.Wire k) : G.Form k := ⟨[(ϱ, ϱ)], [ϱ]⟩
end Wires
/-- An integer factor, from values modulo one power of 2 to values modulo another. -/
def Words.scale {H σ : Type} {n : ℕ} (w : Words H σ n) (m m' : Fin (n + 1)) (c : ℤ) : (w.kind m).Map (w.kind m') :=
  ⟨.mulLeft c, fun _ _ => mul_left_comm _ _ _, fun _ _ => mul_left_comm _ _ _, fun _ h => mul_mem (intCast_mem _ c) h⟩

namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
variable (F C C') in
/-- Panels, the tree of each dealer, the rows of the check, the bundle of a packed place with its way into the messages, the rings of Verdict, and the
reading of coins. -/
structure Layout where
  (panel : F.Spot → Finset p.Party) (wide narrow : Finset p.Party)
  (layers : p.Party → ℕ) (leafAt : p.Party → List Bool → Option (F.setting C C').Leaf)
  (lines : List (F.setting C C').Line) (pair : (F.setting C C').Line → F.A × Option F.B)
  scale : (c : (F.setting C C').Rg) → (F.setting C C').Line → ((F.setting C C').ring c).Λ
  (blocks : (F.setting C C').Rg → List ℕ) (layout : (F.setting C C').Rg → F.Position → ℕ → Option ℕ)
  (bundle : F.Spot → Option F.Bundle) (pack : (x : F.Spot) → (b : F.Bundle) → (F.kind x.sort).Pack (F.carrier b))
  order : p.Party → ℕ → ℕ := fun _ k => k
  rings : Option (Finset (F.setting C C').Rg) := none
  coins : ℕ → (F.setting C C').Coins × F.Tail → (F.setting C C').Coins := fun _ => Prod.fst
  expand : Bool → (F.setting C C').Expansion × F.Tail → (F.setting C C').Expansion := fun _ => Prod.fst
  /-- The check does not wait for the tags. -/
  beside : Bool := false
/-- The layout names no rings, or it names this one. -/
def Layout.Has (L : F.Layout C C') (c : (F.setting C C').Rg) : Prop := ∀ R, L.rings = some R → c ∈ R
variable (F C C') in
/-- A wire of the kind `s`. -/
abbrev Line (s : Sort') := (F.setting C C').Wire (F.kind s)
/-- The wire `μ + e` of an input or a kept place. -/
def held (s : F.Position) (x : F.Spot) (owner : Option p.Party) : F.Line C C' x.sort := .held (G := F.setting C C') x s owner (·.2 x)
/-- A drawn value of the kind `k`. -/
def draw (s : F.Position) (k : Sort') (piece : F.Sources → (F.kind k).V) : F.Line C C' k := drawn (G := F.setting C C') s _ fun t => piece t.1
/-- The bit `ϱ mod 2` as a value modulo `2^(m + 1)`, on the reply `θ` to the square. -/
def liftedBit {n : ℕ} {w : Words p.Party F.Position n} {m : Fin (n + 1)} (ϱ : (F.setting C C').Wire (w.kind m))
    (θ : F.Values → ZMod (2 ^ (m.val + 1))) : (F.setting C C').Wire (w.kind m) :=
  times (fun e => Ring.inverse (-1 - 2 * root (θ e))) (ϱ.add (const ϱ.slot _ fun e => -root (θ e)))
/-- The sum of the pieces that a party holds. -/
def mine {β : Type} [AddCommMonoid β] (x : (F.setting C C').Own) (piece : F.Sources → β) : β := ∑ U, (x.t U).elim 0 (piece ·.1)

namespace Order
variable (o : F.Order)
/-- The index is in use, in a batch of this program. -/
def Has (g : Program) (a : F.Index) : Prop := o.program = g ∧ a.val < o.size
/-- The block `b` of attempt `a` is new. -/
def New (a : F.Index) (b : p.Slot) : Prop := o.Has .attempts a ∧ o.carried a b = none
/-- Some block is new. -/
def Fresh : Prop := ∃ a b, o.New a b
/-- The round of the terms. -/
def sends : ℕ := F.wait o.Fresh + 1
/-- The last round before the carries: that of the terms, or of the adders if a block is new. -/
def ready : ℕ := max (if o.Fresh then F.core.make.depth + 1 else 0) o.sends
def dealer (c : F.Column) : p.Party := F.dealer o.crew o.turn c.1 c.2.1 c.2.2
/-- The slot of the bits of attempt `a` at a place. A carried block keeps the slots of its first batch. -/
def bitSlot (a : F.Index) (i : Place) : F.Position := F.groupSlot ((o.carried a (p.slot i)).elim a (·.2.2)) (F.e.seat i).1
/-- The slot of the sharing in which a place has its wires and its mask. -/
def slot : F.Spot → F.Position
  | .input c _ => F.groupSlot c.1 c.2.1 | .make a g _ => F.groupSlot a g | .carry a i _ => o.bitSlot a i | .terms _ | .void .. | .tagLow .. | .tagTop .. => default
  | .gate a .. | .square a .. | .sign a _ | .lifted a .. | .cover a _ => F.nonceSlot a
  | .toss a _ | .root a _ | .difference a | .add a _ => F.kitSlot a

/-! ### Attempts -/
/-- `ξ_p`, known to its dealer. -/
def dealtWire (c : F.Column) : F.Line C C' .residue := .known default (o.dealer c) fun t => val _ (t.1.xi c)
def inputWire (c : F.Column) (i : Digit) : F.Line C C' .bit := held (F.groupSlot c.1 c.2.1) (.input c i) (some (o.dealer c))
/-- The inputs and gates of the adders of a group. -/
def makeWire (a : F.Index) (g : Fin F.e.groups) : Fin F.e.dealers × Digit ⊕ F.core.make.Gate → F.Line C C' .bit
  | .inl y => o.inputWire (a, g, y.1) y.2
  | .inr x => held (F.groupSlot a g) (.make a g x) none
/-- `ξ' = E ξ` at a place of a new block, and the carried residue else. -/
def coreWire (a : F.Index) (i : Place) : F.Line C C' .residue :=
  if o.New a (p.slot i) then total default ((List.finRange _).map fun d =>
    times (fun _ => (F.e.matrix (F.e.seat i).2 d : Fq)) (o.dealtWire (a, (F.e.seat i).1, d)))
  else .carry (G := F.setting C C') default .residue (a, i)
def keptWire (a : F.Index) (i : Place) (n : Fin F.core.kept) : F.Line C C' .bit :=
  if o.New a (p.slot i) then
    lin (G := F.setting C C') (o.bitSlot a i) (F.core.keep (F.e.seat i).2 n) (fun _ => ()) (o.makeWire a (F.e.seat i).1)
  else .carry (G := F.setting C C') (o.bitSlot a i) .bit (a, i, n)
/-- The kept bits, the dithers and the gates against `J`. -/
def carryWire (a : F.Index) (i : Place) : (Fin F.core.kept ⊕ Fin F.core.holders × Fin 4) ⊕ F.core.carry.Gate → F.Line C C' .bit
  | .inl (.inl n) => o.keptWire a i n
  | .inl (.inr y) => .known (o.bitSlot a i) (F.holder o.crew i y.1) fun t => val _ (t.1.dither a y.1 i y.2)
  | .inr x => held (o.bitSlot a i) (.carry a i x) none
/-- The reply `J/2^(r - r₂)`, and `J`. -/
def reply (a : F.Index) (e : F.Values) (i : Place) : ℕ := (e (.terms a) i).val
def sumOfCells (a : F.Index) (e : F.Values) : Vec 6 ℕ := fun i => reply a e i * 2 ^ (p.r - p.r₂)
/-- The private term `W_j + u'_j/16`. -/
def ownTerm (a : F.Index) (j : p.Party) (x : (F.setting C C').Own) : Vec 6 Fq := x.priv a + fun i =>
  ((∑ h with F.holder o.crew i h = j, number fun b => mine x (·.dither a h i b) : ℕ) : Fq) * 16⁻¹
/-- `-1/16` times a residue, at one place of the terms. -/
def place (i : Place) : (F.kind .residue).Map (F.kind .terms) where
  map := (AddMonoidHom.single (fun _ : Place => Fq) i).comp (.mulLeft (-16⁻¹))
  point j y := funext fun l => show Pi.single (M := fun _ => Fq) i (-16⁻¹ * (F.ptsQ.x j * y)) l = F.ptsQ.x j * Pi.single (M := fun _ => Fq) i (-16⁻¹ * y) l by
    rw [Pi.single_apply, Pi.single_apply, mul_ite, mul_zero, mul_left_comm]
  slot s y := funext fun l => show Pi.single (M := fun _ => Fq) i (-16⁻¹ * (F.slotQ s * y)) l = F.slotQ s * Pi.single (M := fun _ => Fq) i (-16⁻¹ * y) l by
    rw [Pi.single_apply, Pi.single_apply, mul_ite, mul_zero, mul_left_comm]
  value _ _ := trivial
/-- A term with a coefficient `q - 1` makes the attempt void. -/
def Void (d : Vec 6 Fq) : Prop := ∃ i, d i = -1
/-- The cells, or zeros. -/
def cells (d : Vec 6 Fq) : Vec 6 Fq := if Void d then 0 else fun i => ((d i).val / ((Common.q - 1) / 2 ^ p.r) : ℕ)

/-- The bits of `W`. -/
def topWire (a : F.Index) (i : Place) (b : Fin 4) : F.Line C C' .bit :=
  lin (G := F.setting C C') (o.bitSlot a i) (F.core.top b) (reply a · i) (o.carryWire a i)
/-- A residue or a bit as a whole value, times `c`. -/
def intoLow (c : F.F.Λ) : (F.kind .residue).Map (F.kind .low) :=
  ⟨(AddMonoidHom.mulLeft c).comp F.embQ, fun j y => by simp [F.pointsQ.1, mul_left_comm], fun s y => by simp [F.pointsQ.2, mul_left_comm], fun _ _ => trivial⟩
def intoHigh (c : F.K.Λ) : (F.kind .bit).Map (F.kind .high) :=
  ⟨(AddMonoidHom.mulLeft c).comp F.embE, fun j y => by simp [F.pointsE.1, mul_left_comm], fun s y => by simp [F.pointsE.2, mul_left_comm], fun _ _ => trivial⟩
/-- `⟨K_v, ξ'⟩`. -/
def lowForm (a : F.Index) (v : p.Party) : (F.setting C C').Form (F.kind .low) :=
  ⟨(List.finRange _).map fun m => (.last (G := F.setting C C') .low (v, m),
    total default ((List.finRange _).map fun i => (o.coreWire a i).map fun _ => intoLow (F.sumLow m i))), []⟩
/-- `⟨K'_v, W⟩`, with one product for each slot and element of the key. -/
def topForm (a : F.Index) (v : p.Party) : (F.setting C C').Form (F.kind .high) :=
  ⟨(univ : Finset (F.Position × Fin F.topKeys)).toList.map fun y => (.last (G := F.setting C C') .high (y.1, v, y.2),
    total y.1 (({e | o.bitSlot a e.1 = y.1} : Finset (Place × Fin 4)).toList.map fun e =>
      (o.topWire a e.1 e.2).map fun _ => intoHigh (F.sumTop y.2 e))), []⟩
/-- The attempt has tags for this signer. -/
def Tags (a : F.Index) (v : p.Party) : Prop := F.tagged ∧ o.Has .attempts a ∧ v ∈ p.signers o.crew

/-! ### Nonces and kits -/
/-- The sign, the drawn bits and the gates at one place of a nonce. -/
def gateWire (a : F.Index) (i : Entry) : Option (Fin F.nonce.drawn) ⊕ F.nonce.gates.Gate → F.Line C C' .bit
  | .inl none => draw (F.nonceSlot a) _ fun t => parity (n := 16) (t.sign a i)
  | .inl (some b) => draw (F.nonceSlot a) _ (·.bits a i b)
  | .inr x => held (F.nonceSlot a) (.gate a i x) none
/-- `x = ∑ 2^b (m_b ⊕ s) - 31 s`. It is read modulo `2^17`. -/
def nonceWire (a : F.Index) (i : Entry) (n : Fin 17) : F.Line C C' (.short n) :=
  let s := F.nonceSlot a
  total s (((liftedBit (draw s (Spot.sign (F := F) a i).sort (·.sign a i)) (· (.sign a i))).map fun _ => F.short.scale _ n (-31)) ::
    (List.finRange 5).map fun b : Fin 5 =>
      let e (e : F.Values) : ZMod (2 ^ (16 - b.val + 1)) := ZMod.val (n := 2) (e (.lifted a i b))
      ((const s _ e).add (times (fun y => 1 - 2 * e y)
        (liftedBit (draw s (Spot.square (F := F) a i b).sort (·.roots a i b)) (· (.square a i b))))).map fun _ => F.short.scale _ n (2 ^ b.val))
/-- Coefficient `c` of `u - r`. The product `x_m s_(m - c)` has the sign `+` if `c ≤ m`. -/
def coverForm (a : F.Index) (c : Fin 256) : (F.setting C C').Form (F.kind (Spot.cover (F := F) a c).sort) :=
  ⟨(List.finRange _).map fun i : Entry => (nonceWire a i _, times (fun _ => if c ≤ i.modNat then 1 else -1)
    (.last (G := F.setting C C') (.short _) (F.nonceSlot a, finProdFinEquiv (i.divNat, i.modNat - c)))),
    [times (fun _ => -1) (draw (F.nonceSlot a) _ (·.r a c))]⟩
/-- `ϱ - ∑ 2^b β_b`. -/
def differenceForm (a : F.Index) : (F.setting C C').Form (F.kind (Spot.difference (F := F) a).sort) :=
  ⟨[], draw (F.kitSlot a) _ (fun t => (down (t.mask a) : ZMod (2 ^ 41))) :: (List.finRange 41).map fun b : Fin 41 =>
    (liftedBit (draw (F.kitSlot a) (Spot.root (F := F) a b).sort (·.beta a b)) (· (.root a b))).map fun _ => F.long.scale _ _ (-2 ^ b.val)⟩
def tossWire (a : F.Index) : Fin F.kit.drawn ⊕ F.kit.toss.Gate → F.Line C C' .bit
  | .inl b => draw (F.kitSlot a) _ (·.coin a b)
  | .inr x => held (F.kitSlot a) (.toss a x) none
def addWire (a : F.Index) : (Fin 41 ⊕ Fin 41) ⊕ F.kit.add.Gate → F.Line C C' .bit
  | .inl (.inl b) => draw (F.kitSlot a) _ fun t => parity (t.beta a b)
  | .inl (.inr b) => lin (G := F.setting C C') (F.kitSlot a) (F.kit.coinBit b) (fun _ => ()) (tossWire a)
  | .inr x => held (F.kitSlot a) (.add a x) none

/-! ### The program -/
variable (L : F.Layout C C')
def role : (x : F.Spot) → (F.setting C C').Role (F.kind x.sort)
  | .input c i => if o.New c.1 (F.home c.2.1) then .input (o.dealer c) fun x _ => spell (larger (mine x (·.xi c))) i else .idle
  | .make a g x => if o.New a (F.home g) then
      .kept (L.panel (.make a g x)) (quad (G := F.setting C C') (F.groupSlot a g) (F.core.make.form x) (fun _ => ()) (o.makeWire a g)) else .idle
  | .terms a => if o.Has .attempts a then .sum (p.signers o.crew) (fun j x _ _ => o.ownTerm a j x)
      ((List.finRange _).map fun i => (o.coreWire a i).map fun _ => place i) (cells (p := p)) true else .idle
  | .void a j => if o.Has .attempts a ∧ j ∈ p.signers o.crew then .note j fun _ _ d => if Void (d (.terms a)) then 1 else 0 else .idle
  | .carry a i x => if o.Has .attempts a then
      .kept (L.panel (.carry a i x)) (quad (G := F.setting C C') (o.bitSlot a i) (F.core.carry.form x) (reply a · i) (o.carryWire a i)) else .idle
  | .gate a i x => if o.Has .nonces a then
      .kept (L.panel (.gate a i x)) (quad (G := F.setting C C') (F.nonceSlot a) (F.nonce.gates.form x) (fun _ => ()) (gateWire a i)) else .idle
  | .square a i b => if o.Has .nonces a then
      .opened (L.panel (.square a i b)) (squared (draw (F.nonceSlot a) _ (·.roots a i b))) .fixed else .idle
  | .sign a i => if o.Has .nonces a then .opened (L.panel (.sign a i)) (squared (draw (F.nonceSlot a) _ (·.sign a i))) .fixed else .idle
  | .lifted a i b => if o.Has .nonces a then
      let φ := quad (G := F.setting C C') (F.nonceSlot a) (F.nonce.out b) (fun _ => ()) (gateWire a i)
      .opened (L.panel (.lifted a i b)) ⟨φ.prods, draw (F.nonceSlot a) .bit (fun t => parity (t.roots a i b)) :: φ.lin⟩ .covered else .idle
  | .cover a c => if o.Has .nonces a then .opened (L.panel (.cover a c)) (coverForm a c) .covered else .idle
  | .toss a x => if o.Has .kits a then
      .kept (L.panel (.toss a x)) (quad (G := F.setting C C') (F.kitSlot a) (F.kit.toss.form x) (fun _ => ()) (tossWire a)) else .idle
  | .root a b => if o.Has .kits a then .opened (L.panel (.root a b)) (squared (draw (F.kitSlot a) _ (·.beta a b))) .fixed else .idle
  | .difference a => if o.Has .kits a then .opened (L.panel (.difference a)) (differenceForm a) .covered else .idle
  | .add a x => if o.Has .kits a then
      .kept (L.panel (.add a x)) (quad (G := F.setting C C') (F.kitSlot a) (F.kit.add.form x) (· (.difference a)) (addWire a)) else .idle
  | .tagLow a v => if o.Tags a v then .loose (L.panel (.tagLow a v)) (o.lowForm a v) (some v) else .idle
  | .tagTop a v => if o.Tags a v then .loose (L.panel (.tagTop a v)) (o.topForm a v) (some v) else .idle
/-- The round of a place that is in use. Section 7 of proofs/seed-engine.md puts the terms in round 1 or 2. Here they may leave in any round, also beside the inputs, and
the carries follow the terms and the adders. Tags take one more round after the carries. The specification sends each gate in the round after its wires
stand, so adders of dithers, carries and the carries of a kit run beside earlier circuits, and the circuit for `W` depends on whether a block is new.
This schedule is not covered. -/
def round : F.Spot → ℕ
  | .input .. | .square .. | .sign .. | .root .. => 1 | .terms _ | .void .. => o.sends | .difference _ => 2
  | .make _ _ x => 1 + F.core.make.layer x | .carry _ _ x => o.ready + F.core.carry.layer x
  | .gate _ _ x => F.nonce.gates.layer x | .lifted .. => F.nonce.gates.depth + 1 | .cover .. => F.nonce.gates.depth + 2
  | .toss _ x => F.kit.toss.layer x | .add _ x => max F.kit.toss.depth 2 + F.kit.add.layer x
  | .tagLow .. | .tagTop .. => o.ready + F.core.carry.depth + 1
def depth : ℕ := match o.program with
  | .attempts => max (if o.Fresh then 5 else 0) (o.ready + F.core.carry.depth + F.tagged.toNat) | .nonces => F.nonce.gates.depth + 2
  | .kits => max F.kit.toss.depth 2 + F.kit.add.depth
/-- The rounds at the end that hold tags alone. -/
def tail : ℕ := if o.program = .attempts then o.depth - max (if o.Fresh then 5 else 0) (o.ready + F.core.carry.depth) else 0
/-- The public tests: squares are even, and the reply of the terms has `r₂` bits. -/
def Test (r : ℕ) (e : F.Values) : Prop :=
  (r = 1 → ∀ a, (∀ i, parity (n := 16) (e (.sign a i)) = 0 ∧ ∀ b, parity (e (.square a i b)) = 0) ∧ ∀ b, parity (e (.root a b)) = 0) ∧
  (r = o.sends → ∀ a i, reply a e i < 2 ^ p.r₂)
/-- The address of a carried wire: the batch that made the block, its index there, the place, the part and the slot. -/
def address (a : F.Index) (i : Place) (part : Option (Fin F.core.kept)) : Option (F.setting C C').Address :=
  if o.Has .attempts a then (o.carried a (p.slot i)).map fun y =>
    ⟨y.2.1, (y.2.2, i, part), if part.isSome then o.bitSlot a i else default, ∅⟩ else none
def out : (s : Sort') → F.Made s → Option ((F.setting C C').Output (F.kind s))
  | .bit, .inl (a, i, n) => if o.New a (p.slot i) then some ⟨o.keptWire a i n, some (a, i, some n), ∅⟩ else none
  | .bit, .inr (.inl (a, i, b)) => if o.Has .attempts a then some ⟨o.topWire a i b, none, ∅⟩ else none
  | .bit, .inr (.inr (a, c)) => if o.Has .kits a then
      some ⟨lin (G := F.setting C C') (F.kitSlot a) (F.kit.cell c) (· (.difference a)) (addWire a), none, ∅⟩ else none
  | .residue, (false, a, i) => if o.New a (p.slot i) then some ⟨o.coreWire a i, some (a, i, none), ∅⟩ else none
  | .residue, (true, a, i) => if o.Has .attempts a then
      some ⟨(o.coreWire a i).add (const default _ fun e => 16 * p.moved (sumOfCells a e) i), none, ∅⟩ else none
  | .short n, (a, i) => if o.Has .nonces a ∧ n.val = 16 then some ⟨nonceWire a i n, none, ∅⟩ else none
  | .wide, (a, some c) => if o.Has .nonces a then
      some ⟨(draw default .wide fun t => (up (t.r a c) : Fp)).add (const default _ fun e => (up (e (.cover a c)) : Fp)), none, ∅⟩ else none
  | .wide, (a, none) => if o.Has .kits a then some ⟨draw default .wide (·.mask a), none, ∅⟩ else none
  | .low, (a, v) => if o.Tags a v then some ⟨.mask default none (·.2 (.tagLow a v)), none, ∅⟩ else none
  | .high, (a, v) => if o.Tags a v then some ⟨.mask default none (·.2 (.tagTop a v)), none, ∅⟩ else none
/-- The program of a request. All targets are preparers. -/
def program' : (F.setting C C').Program where
  preparers := F.preparers o.crew
  targets := F.preparers o.crew
  round x := match o.role L x with | .idle => 0 | _ => o.round x
  role := o.role L
  mask x t := t.2 x
  maskSlot := o.slot
  depth := o.depth - if L.beside then o.tail else 0
  tail := if L.beside then o.tail else 0
  test := o.Test
  allowed _ _ := True
  claim c := if o.New c.1.1 (F.home c.1.2.1) then
    some (o.dealer c.1, quad (G := F.setting C C') (F.groupSlot c.1.1 c.1.2.1) (F.core.upper c.2) (fun _ => ()) (o.inputWire c.1)) else none
  reads | .bit, (a, i, n) => o.address a i (some n) | .residue, (a, i) => o.address a i none
  needs | .short n, _ => o.program = .nonces ∧ n.val = 16 | .low, _ | .high, _ => F.tagged ∧ o.program = .attempts
  out := o.out
  early _ _ := fun _ => none
  late _ t := fun U => (t U).map (·.1.pool)
  dealers := image o.dealer {c | o.New c.1 (F.home c.2.1)}
  numbers j := {c | o.New c.1 (F.home c.2.1) ∧ o.dealer c = j}
  weight _ _ := gammaWeight
  bit _ c i := o.inputWire c (.inl i)
  factor _ c c' _ := if c = c'.2 then 1 else 0
  side c := if o.New c.2.1 (F.home c.2.2.1) then o.dealtWire c.2 else total default []
  tied := 1
  layers := L.layers
  leafAt := L.leafAt
  wide := L.wide
  narrow := L.narrow
  into | .bit, .two => some ⟨F.embE, F.pointsE.1, F.pointsE.2, 1, by
          rintro _ ⟨v, rfl⟩
          rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) v with rfl | rfl <;> simp [F.oneE]⟩
       | .short n, .more false => if L.Has (.more false) then some (F.short.into n) else none
       | .long n, .more true => if L.Has (.more true) then some (F.long.into n) else none
       | _, _ => none
  lines := L.lines
  pair := L.pair
  scale := L.scale
  blocks := L.blocks
  layout := L.layout
  bundle := L.bundle
  pack := L.pack
  order := L.order
  rings := L.rings
  coins := L.coins
  expand := L.expand
/-- The request: each carried wire by the last digest of its batch and its name there. -/
def request : (F.setting C C').Request where
  prog := o.program' L
  salt := o.salt
  source
    | .bit, (a, i, n) => ((o.carried a (p.slot i)).elim (Classical.arbitrary _, a) fun y => (y.1, y.2.2)).map id fun a => .inl (a, i, n)
    | .residue, (a, i) => ((o.carried a (p.slot i)).elim (Classical.arbitrary _, a) fun y => (y.1, y.2.2)).map id fun a => (false, a, i)

/-! ### The pieces that cover places -/
/-- The matched pieces: the hidden piece of a mask or of `r`, the bit under a square, or the number `∑ 2^b β_b`. -/
def piece (t : Sets p.Party p.f → F.Sources × F.Values) : F.Values
  | .lifted a i b => parity (∑ U, (t U).1.roots a i b)
  | .cover a c => (t C').1.r a c
  | .difference a => (number fun b => parity (∑ U, (t U).1.beta a b) : ZMod (2 ^ 41))
  | x => (t C').2 x
end Order
/-- The matching for rules (W2) and (W3), read off a program. The rest of the hidden stream holds the squares in place of the values under them, but for the
signs, whose hidden pieces it keeps. -/
def matching (P : (F.setting C C').Program) : (F.setting C C').Matching where
  piece := Order.piece (C' := C')
  rest t := (({ (t C').1 with
      roots a i b := if P.Opens (.lifted a i b) .covered then square (∑ U, (t U).1.roots a i b) else (t C').1.roots a i b
      r a c := if P.Opens (.cover a c) .covered then 0 else (t C').1.r a c
      beta a b := if P.Opens (.difference a) .covered then square (∑ U, (t U).1.beta a b) else (t C').1.beta a b },
    fun x => if P.Matched x ∧ ¬ P.Opens x .covered then 0 else (t C').2 x), 0)
  rank := P.round
  gap t _ e _ c := if ∃ j ∈ C'.1, c.2 ∈ P.numbers j then P.gap ⟨fun U => (t U).getD (default, 0), fun _ _ => none, 0, 0⟩ e c else 0

variable (F C C') in
/-- The public rules: a layout for each request, and the reading of replies. -/
structure Rules where
  layout : F.Order → F.Layout C C'
  read : (F.setting C C').Program → ℕ → F.Str → Option (F.setting C C').Msg
namespace Rules
variable (X : F.Rules C C')
/-- The engine's profile. Other inputs of the hash for names hold no request. -/
def profile : (F.setting C C').Profile where
  parse | .inl o => if o.size ≤ F.most then some (o.request (X.layout o)) else none | .inr _ => none
  read := X.read
  used := univ
  rowed := {.two, .more false, .more true}
  width := p.N + F.most * p.slots + 2
/-- The matching of a program. -/
def matching (_ : F.Rules C C') (P : (F.setting C C').Program) : (F.setting C C').Matching := Frame.matching P
/-- The layouts meet the engine's rules on panels, trees, rows and bundles. A bundle may join any kept and open places of one round. The rules
do not ask that its reply can be read from the messages, which only honest runs need. Named rings hold each ring with something to test, among them
the ring modulo `2^17` for nonces and the ring modulo `2^41` for kits. Uniform answers of the hash give uniform coins. -/
def Ok : Prop := ∀ o : F.Order, o.size ≤ F.most → let P := o.program' (X.layout o)
  (∀ x S φ, (P.role x = .kept S φ ∨ (∃ how, P.role x = .opened S φ how) ∨ ∃ v, P.role x = .loose S φ v) → P.Panel S φ) ∧
  (P.wide ⊆ P.preparers ∧ 2 * p.f + 1 ≤ #P.wide) ∧ (P.narrow ⊆ P.preparers ∧ p.f + 1 ≤ #P.narrow) ∧
  (∀ j ∈ P.dealers, P.layers j ≤ F.deep ∧ (∀ x l, P.leafAt j x = some l → P.Uses j l) ∧
    ∀ l, P.Uses j l → ∃! x, x.length = P.layers j ∧ P.leafAt j x = some l) ∧
  (P.lines.Nodup ∧ ∀ l, l ∈ P.lines) ∧
  (∀ c, (P.blocks c).length ≤ F.top ∧ (∀ b ∈ P.blocks c, 1 ≤ b ∧ b ≤ 8) ∧ (P.Folds c → c ∈ X.profile.rowed)) ∧
  (∀ c o W v s, if P.Folds c then ∀ i ≤ (P.entries c o W v s).length, ∃! n, n < (P.blocks c).prod ∧ P.layout c s n = some i
    else P.entries c o W v s = [] ∨ 3 * p.f + 1 ≤ #P.preparers) ∧ P.Separates ∧
  (∀ x b, P.bundle x = some b → P.Spare ∧ P.Checked x ∧ P.round x = P.when (.bundle b)) ∧
  (∀ R, P.rings = some R → (∀ c, P.Tests c → c ∈ R) ∧ (o.program = .nonces → .more false ∈ R) ∧ (o.program = .kits → .more true ∈ R)) ∧ P.Fair
end Rules
end Frame

/-- **The programs are sealed and meet the rules of the engine.** This is the part on rules of Proposition 4 of proofs/seed-engine.md and of Lemma 1 of proofs/serac.md. -/
def ProgramsGood : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C'),
  p.Ok → F.Ok → X.Ok → C ⊆ C'.1 → X.profile.Ok X.matching ∧ ∀ o : F.Order, (o.program' (X.layout o)).Sealed

end MoulinCores.Run
