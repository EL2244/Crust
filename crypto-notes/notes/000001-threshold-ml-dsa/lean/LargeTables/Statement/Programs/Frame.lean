import LargeTables.Statement.Engine.Rules
import LargeTables.Statement.Wire.Rings
import MoulinTables.Statement.Engine.Gates

/-! # Frazil for large groups on the engine: circuits, rings and names

The setting in which the four programs run: batches of attempts and of kits (section 2 of proofs/frazil-large.md) and the two batches of key
generation (section 5). The programs take any circuits that compute the stated functions. One circuit serves each table, where the specification lets a request pick
deep or short ones. An item lies in one slot and one lane of the packed wires of its
*set*. The fold of a small batch, which spreads a nonce over several slots, is not covered. K has 2^256 elements, as in the specification, since it also holds
the seed ρ. Points of five or six bits, with K of 260 or 258 bits, are not covered. -/
noncomputable section
namespace LargeTables.Run
open Common Finset Function Classical SeedEngine
open MoulinTables (Row)
open MoulinTables.Run (PlaceCircuit)
open MoulinCores.Run (Lin Quad Circuit)
open MoulinCores.Circuits (Bit number)

/-! ## Circuits -/
/-- The circuits of a kit, as in Frazil, where a verdict bit is one more form. -/
structure KitGates where
  drawn : ℕ
  toss : Circuit Unit (Fin drawn)
  low : Fin 15 → Quad Unit (Fin drawn ⊕ toss.Gate)
  above : Fin 123 → Lin Unit (Fin drawn ⊕ toss.Gate)
  cells : Circuit Unit (Fin 7 ⊕ Fin 123)
  verdict : Fin 128 → Quad Unit ((Fin 7 ⊕ Fin 123) ⊕ cells.Gate)
namespace KitGates
variable (c : KitGates) (b : Fin c.drawn → Bit)
def aboveBits (i : Fin 123) : Bit := (c.above i).value () (c.toss.wires () b)
def coin : ℕ × ℕ := (number fun i => (c.low i).value () (c.toss.wires () b), #{i | c.aboveBits b i = 1})
/-- The circuits give the coin of row 3 and the verdict bits. -/
structure Ok : Prop where
  layered : c.toss.Layered ∧ c.cells.Layered
  coin : (unif (Fin c.drawn → Bit)).map c.coin = Row.three.coin
  verdict : ∀ b (β : Fin 7 → Bit) j, (c.verdict j).value () (c.cells.wires () (Sum.elim β (c.aboveBits b))) =
    if 0 ≤ ((number β : ℤ) - j.val - 5) % 128 - 123 + (c.coin b).2 then 1 else 0
end KitGates
/-- The circuit for a coefficient of the key, with the four bits of s + 4. -/
structure KeyGates where (drawn : ℕ) (gates : Circuit Unit (Fin drawn)) (out : Fin 4 → Quad Unit (Fin drawn ⊕ gates.Gate))
def KeyGates.value (c : KeyGates) (b : Fin c.drawn → Bit) : ℕ := number fun i => (c.out i).value () (c.gates.wires () b)
/-- The masses lie on 0 to 8, and each is at most (1 + 2^-39)/9. So each is at least (1 - 2^-36)/9. -/
def KeyGates.Ok (c : KeyGates) : Prop := c.gates.Layered ∧ (∀ b, c.value b ≤ 8) ∧
  ∀ v, ((unif (Fin c.drawn → Bit)).map c.value v).toReal ≤ (1 + 1 / 2 ^ 39) / 9
/-- The comparisons of a number R with two public numbers, on 64 bits each. -/
structure CompareGates where (gates : Circuit Unit (Fin 64 ⊕ Bool × Fin 64)) (out : Lin Unit gates.Gate)
/-- The output is the sum of the two bits. -/
def CompareGates.Ok (c : CompareGates) : Prop := c.gates.Layered ∧ ∀ (x : Fin 64 → Bit) (y : Bool × Fin 64 → Bit),
  c.out.value () (c.gates.wires () (Sum.elim x y) <| .inr ·) =
    (if number x < number (fun b => y (false, b)) then 1 else 0) + if number x < number (fun b => y (true, b)) then 1 else 0

/-! ## The frame -/
/-- Bits, values modulo 2^17 and 2^64, and residues modulo q. -/
inductive Rg | bit | short | long | res
instance : Fintype Rg := Fintype.ofEquiv _ (proxy_equiv% Rg)
/-- The shapes in use: packed with lanes, equal slots with one value, single with lanes, single with one value, single and whole, single with trace zero, and
the slots of a bundle. -/
inductive Shaped | laned | plain | lanes | one | whole | traceless | low
/-- A place of the wide part or of the narrow part. -/
abbrev Entry := Fin (5 * 256) ⊕ Fin (6 * 256)

/-- The data of the profile beyond p. -/
structure Frame (p : Profile) where
  (wide : PlaceCircuit 4) (narrow : PlaceCircuit 5) (kit : KitGates) (key : KeyGates) (compare : CompareGates)
  σ : Type
  [slots : Fintype σ]
  base : σ
  (bits short long res : Kind p.Party σ)
  (downS : Ring.Down short.toRing bits.toRing) (downL : Ring.Down long.toRing bits.toRing)
  /-- The reduction from 64 to 17 bits, and the map y ↦ 2^47 y back. -/
  (cut : Ring.Map long.toRing short.toRing) (up : Ring.Map short.toRing long.toRing)
  /-- The lane at which a wire with one value is read, and the one lane of residues. -/
  first : bits.Lane
  only : res.Lane
  /-- The check field for bits and the residues, in the form that the messages read. -/
  K : Type
  [fieldK : Field K] [finK : Fintype K]
  (toK : bits.Λ ≃+* K) (ptsK : Points p.Party K) (enc : p.Toss ≃ K) (seed : K ≃ Rho)
  (toQ : res.P ≃+* Fq) (ptsQ : Points p.Party Fq) (slotsQ : Slots ptsQ σ) (κz : ℕ) (zslot : Fin κz ↪ σ)
  /-- The largest batch, the sets, and the set, slot and lane of each item. The single wires and lanes of u and ρ. -/
  (most sets us rhos : ℕ)
  (spot : Fin most ↪ Fin sets × σ × bits.Lane) (uAt : Fin most × Fin 256 ↪ Fin us × bits.Lane) (rhoAt : Fin most ↪ Fin rhos × bits.Lane)
  /-- The packed wires of the key with the place of each coefficient, the places and lanes of R₁ and R₂, and the dealers of each row of masks. -/
  keys : ℕ
  (keyAt : Entry ↪ Fin keys × σ × bits.Lane) (maskAt : Bool ↪ σ × bits.Lane) (maskLane : Bool ↪ bits.Lane)
  dealers : Fin keys ⊕ Fin 12 → Finset p.Party
  /-- The types of the engine. -/
  (top : ℕ) (nodeAt : Fin 14 → Fin 14 × σ) (shown : ℕ → Finset p.Party)
  (Key St Listed Dg Mac A B : Type)
  [keyF : Fintype Key] [st : AddCommGroup St] [st' : Fintype St] [listed : AddCommGroup Listed] [dg : Fintype Dg] [dg' : Nonempty Dg]
  [mac : AddCommGroup Mac] [mac' : Fintype Mac] [left : Fintype A] [right : Fintype B]
  members : Key → Finset p.Party
  (shapeB : Shaped → bits.Shape) (shapeS : Shaped → short.Shape) (shapeL : Shaped → long.Shape) (shapeQ : Shaped → res.Shape)
attribute [instance] Frame.slots Frame.fieldK Frame.finK Frame.keyF Frame.st Frame.st' Frame.listed Frame.dg Frame.dg' Frame.mac Frame.mac' Frame.left Frame.right

namespace Frame
variable {p : Profile} (F : Frame p)
abbrev Index := Fin F.most
abbrev Set' := Fin F.sets
abbrev Keys := Fin F.keys
@[reducible] def kind : Rg → Kind p.Party F.σ | .bit => F.bits | .short => F.short | .long => F.long | .res => F.res
def shape : (ρ : Rg) → Shaped → (F.kind ρ).Shape | .bit => F.shapeB | .short => F.shapeS | .long => F.shapeL | .res => F.shapeQ
/-- A lane in each ring, from a lane of bits. Residues have one lane. -/
def lane (b : F.bits.Lane) : (ρ : Rg) → (F.kind ρ).Lane | .bit => b | .short => F.downS.lane.symm b | .long => F.downL.lane.symm b | .res => F.only
/-- The rings of the messages. -/
abbrev rings : Wire.Rings p := ⟨F.σ, F.base, F.K, F.ptsK, F.toK (algebraMap _ _ (F.bits.slots.a F.base)), F.enc, F.short.toRing, F.long.toRing, F.up,
  fun b => F.lane (F.downS.lane b) .long, F.lane F.first .long, F.ptsQ, F.slotsQ, F.κz, F.zslot⟩

/-- Wires over bits: of attempts, of kits, and of the two batches of key generation. -/
inductive BitWire
  | wideIn (i : F.Set') (e : Fin (5 * 256)) (b : Fin F.wide.drawn) | wideGate (i : F.Set') (e : Fin (5 * 256)) (g : F.wide.gates.Gate)
  | narrowIn (i : F.Set') (e : Fin (6 * 256)) (b : Fin F.narrow.drawn) | narrowGate (i : F.Set') (e : Fin (6 * 256)) (g : F.narrow.gates.Gate)
  | sign (i : F.Set') (e : Entry) | toss (a : F.Index) (t : Fin F.bits.d) | blind (a : F.Index) (l : Fin p.T) (t : Fin F.bits.d)
  | coinIn (i : F.Set') (b : Fin F.kit.drawn) | tossGate (i : F.Set') (g : F.kit.toss.Gate) | cell (i : F.Set') (b : Fin 7)
  | cellGate (i : F.Set') (g : F.kit.cells.Gate) | verdict (a : F.Index) (j : Fin 128)
  | keyIn (t : F.Keys) (b : Fin F.key.drawn) | keyGate (t : F.Keys) (g : F.key.gates.Gate) | maskBit (b : Fin 64) | seed (t : Fin F.bits.d)
  | bound (y : Bool × Fin 64) | compareGate (g : F.compare.gates.Gate)
/-- Wires modulo 2^17: the key, the nonce (x₁ and 2 x₂) and u. -/
inductive ShortWire | key (e : Entry) | x (i : F.Set') (e : Entry) | u (n : Fin F.us)
/-- Wires modulo 2^64: ρ and the cover z of kits, and for the key s + 4 (packed and with equal slots), Γ (with equal slots and single), Y₂, the wire of R₁ and R₂,
and the masks r and m. -/
inductive LongWire
  | rho (n : Fin F.rhos) | cover (a : F.Index) | packed (t : F.Keys) | equal (e : Entry) | gramEq (k : Fin 256) | gram (k : Fin 256) | squares | masks
  | r (t : F.Keys) | m (k : Fin 12)
/-- Wires modulo q: bundles of μ, the masks r (one wire for each lane) and m, the opened e - 4, the selectors, s' and the bundles of the turns. -/
inductive ResWire
  | mu (a : F.Index) (i : Fin (5 * 256)) | r (t : F.Keys) (b : F.bits.Lane) | m (k : Fin 12) | opened (t : F.Keys) (b : F.bits.Lane)
  | select (s : Fin F.κz) | copy (e : Entry) | turn (ς : Fin F.κz) (i : Fin (5 * 256))
/-- Lifts modulo powers of 2 up to 2^17: the bits m_b ⊕ s and the signs. -/
inductive ShortLift | wide (i : F.Set') (e : Fin (5 * 256)) (b : Fin 4) | narrow (i : F.Set') (e : Fin (6 * 256)) (b : Fin 5) | sign (i : F.Set') (e : Entry)
/-- Lifts up to 2^64: the bits of o, U and E_lo, of s + 4, and of R₁ and R₂. -/
inductive LongLift | o (i : F.Set') (b : Fin 64) | dither (i : F.Set') (b : Fin 20) | low (i : F.Set') (b : Fin 15) | key (t : F.Keys) (b : Fin 4) | mask (b : Fin 64)
instance : Fintype F.BitWire := Fintype.ofEquiv _ (proxy_equiv% F.BitWire)
instance : Fintype F.ShortWire := Fintype.ofEquiv _ (proxy_equiv% F.ShortWire)
instance : Fintype F.LongWire := Fintype.ofEquiv _ (proxy_equiv% F.LongWire)
instance : Fintype F.ResWire := Fintype.ofEquiv _ (proxy_equiv% F.ResWire)
instance : Fintype F.ShortLift := Fintype.ofEquiv _ (proxy_equiv% F.ShortLift)
instance : Fintype F.LongLift := Fintype.ofEquiv _ (proxy_equiv% F.LongLift)
@[reducible] def Wires : Rg → Type | .bit => F.BitWire | .short => F.ShortWire | .long => F.LongWire | .res => F.ResWire
@[reducible] def Lifts : Rg → Type | .short => F.ShortLift | .long => F.LongLift | _ => Empty
/-- The integers of a dealer: r for each wire, slot and lane, and m₁ to m₁₂. -/
abbrev Masks (V : Type) := (F.Keys × F.σ × F.bits.Lane → V) × (Fin 12 → V)
/-- What list 1 opens: the slots of e = s + 4 + r on each wire, and the value of the wire that holds D₁ and D₂. -/
abbrev Opened := (F.Keys → F.σ → F.long.P) × F.long.P
/-- What a request asks for. A batch of attempts names the last digest of the first batch of key generation, or none for a dealt key. The request of the
second batch holds the slots of list 1, where proofs/frazil-large.md has their hash. -/
inductive Order | attempts (kid : Option F.Dg) (count : ℕ) | kits (kid : Option F.Dg) (count : ℕ) | first | second (g : F.Dg) (e : F.Opened)

/-- The setting of the engine. A cover is named by the wire that it serves, and a value by its wire, slot and lane. A dealer stores the key modulo 2^17. -/
@[reducible] def setting : Setting where
  H := p.Party
  f := p.f
  σ := F.σ
  base := F.base
  Rg := Rg
  kind := F.kind
  bit := .bit
  Wire := F.Wires
  Cover := F.Wires
  Value ρ := F.Wires ρ × F.σ × (F.kind ρ).Lane
  Lift := F.Lifts
  Stored | .short => Entry | _ => Empty
  Further | .long => F.Wires .long × F.σ × F.long.Lane | _ => Empty
  wires ρ := by cases ρ <;> infer_instance
  covers ρ := by cases ρ <;> infer_instance
  values ρ := by cases ρ <;> infer_instance
  lifts ρ := by cases ρ <;> infer_instance
  furthers ρ := by cases ρ <;> infer_instance
  down | .short, _ => F.downS | .long, _ => F.downL
  laned ρ := F.shape ρ .laned
  plain ρ := F.shape ρ .plain
  storedAt _ _ := univ
  top := F.top
  nodeAt := F.nodeAt
  shown := F.shown
  Key := F.Key
  St := F.St
  Priv := F.Masks F.long.A × F.Masks F.res.A
  Listed := F.Listed
  members := F.members
  Dg := F.Dg
  Mac := F.Mac
  Name := F.Order × (p.Party → F.Dg) ⊕ Bytes
  A := F.A
  B := F.B

/-- The domain of each shape. -/
def Within (ρ : Rg) (m : F.σ → (F.kind ρ).P) : Shaped → Prop
  | .laned => ∀ s, ∃ x, m s = (F.kind ρ).inn x | .plain => ∃ a : (F.kind ρ).A, ∀ s, m s = algebraMap _ _ a
  | .lanes => ∃ x, m = Pi.single F.base ((F.kind ρ).inn x) | .one => ∃ a : (F.kind ρ).A, m = Pi.single F.base (algebraMap _ _ a)
  | .whole => ∃ y, m = Pi.single F.base y | .traceless => ∃ y, (F.kind ρ).tr y = 0 ∧ m = Pi.single F.base y
  | .low => ∀ s ∉ Set.range F.zslot, m s = 0
/-- The premises on the frame. -/
structure Ok : Prop where
  circuits : F.wide.Draws (Row.signed Row.three.wideMasses) ∧ F.narrow.Draws (Row.signed Row.three.narrowMasses) ∧ F.kit.Ok ∧ F.key.Ok ∧ F.compare.Ok
  engine : F.setting.Ok
  messages : F.rings.Ok
  shapes : ∀ ρ h, (F.shape ρ h).used = (match h with | .laned | .plain | .low => univ | _ => {F.base}) ∧ ∀ m, m ∈ (F.shape ρ h).domain ↔ F.Within ρ m h
  residues : F.res.N = q ∧ (∀ y, F.toQ (F.res.inn y) = (y F.only).val) ∧ (∀ j, F.toQ (F.res.pts.x j) = F.ptsQ.x j) ∧ ∀ s, F.toQ (F.res.slots.a s) = F.slotsQ.a s
  check : ∀ j, F.toK (algebraMap _ _ (F.bits.pts.x j)) = F.ptsK.x j
  /-- The reduction keeps integers. -/
  cut : ∀ a : ℤ, F.cut.map a = a
  /-- A row has f + 1 distinct dealers, the same in both rings, and no sum wraps in honest runs. -/
  dealers : (∀ r, #(F.dealers r) = p.f + 1) ∧ p.f + 1 ≤ 127
  /-- List 4 has the degree f' + κ - 1. -/
  last : #(F.shown (F.setting.f' + Fintype.card F.σ - 1)) = F.setting.f' + Fintype.card F.σ
end Frame

end LargeTables.Run
