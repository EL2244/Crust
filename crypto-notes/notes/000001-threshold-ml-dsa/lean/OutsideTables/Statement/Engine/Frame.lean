import OutsideTables.Statement.Wire.Game
import MoulinTables.Statement.Engine.Gates
import MoulinCores.Statement.Engine.Programs

/-! # Frazil for outside signers, on the engine: rings, places and names

The helpers run their batches on the engine on seeds (`SeedEngine`). This file gives its setting for one key. Circuits and places are those of Frazil in three
rounds (`MoulinTables/Statement/Engine`). The sources for `μ`, coins, keys, blinds and seeds are dropped, screens and factors are added, and values modulo `P` lie in
slots. A batch has no input, no sum place, no tie and no carried wire. -/
noncomputable section
namespace OutsideTables.Run
open Common Finset Function Classical SeedEngine Wire
open MoulinTables (Row Short Dial Fp)
open MoulinTables.Run (PlaceCircuit KitCircuit)
open MoulinCores.Run (Words whole)
open MoulinCores.Circuits (Bit)

/-- The data of the profile beyond `p`. -/
structure Frame (p : Profile) where
  (wide : PlaceCircuit 4) (narrow : PlaceCircuit 5) (kit : KitCircuit)
  /-- The rings of the hand-off, and the slots of nonces by their index. -/
  R : Rings p
  nonceSlot : ℕ → Slot R
  apart : R.gridP.Apart ∧ R.gridK.Apart
  /-- The nodes of the check in `K`, and points of bits in `E`. -/
  (node : ℕ → R.K) (nodes : Nodes node)
  (E : Type) [ringE : CommRing E] [charE : CharP E 2] (ptsE : Points p.Helper E) (slotE : Slot R → E) (isSlotE : ∀ s, ptsE.Slot (slotE s))
  (prE : E →+ Bit) (oneE : prE 1 = 1) (embE : E →+* R.K)
  pointsE : (∀ j, embE (ptsE.x j) = R.gridK.pts.x j) ∧ ∀ s, embE (slotE s) = R.gridK.slots.x s
  /-- The one ring for values modulo powers of 2, with its check ring, and the reductions modulo `2^17` and `2^16`. -/
  (words : Words p.Helper (Slot R) 21) (down₁ : words.R →+* R.G₁) (down₂ : words.R →+* R.G₂)
  /-- Bundles of packed places with their rings, and the sets that have keys for covers. -/
  (Bundle : Type) [bundles : Fintype Bundle] (carrier : Bundle → Carrier p.Helper (Slot R)) (family : Finset (Finset p.Helper))
  /-- The sizes and types of the engine's check and hash. -/
  top : ℕ
  (Dg Mac Str A B : Type) [dg : Fintype Dg] [dg' : Nonempty Dg] [mac : AddCommGroup Mac] [mac' : Fintype Mac] [left : Fintype A] [right : Fintype B]
attribute [instance] Frame.bundles Frame.ringE Frame.charE Frame.dg Frame.dg' Frame.mac Frame.mac' Frame.left Frame.right

namespace Frame
variable {p : Profile} (F : Frame p)
/-- An index in a batch. -/
abbrev Index (_ : Frame p) := Fin p.most
/-- A place of the wide part or of the narrow part. -/
abbrev Entry := Fin (5 * 256) ⊕ Fin (6 * 256)
/-- Kit `i` lies in the slot `i mod κ`. Frazil leaves this rule free. -/
def kitSlot (i : ℕ) : Slot F.R := slotOf i

/-- Kinds of values: bits, values modulo `2^(n + 1)`, residues modulo `P`, and whole values of `K` and of `L`. -/
inductive Sort' | bit | ring (n : Fin 22) | wide | key | guard
instance : Fintype Sort' := Fintype.ofEquiv _ (proxy_equiv% Sort')
@[reducible] def bits : SeedEngine.Kind p.Helper (Slot F.R) where
  V := Bit
  P := F.E
  pts := F.ptsE
  slot := F.slotE
  isSlot := F.isSlotE
  W := (ZMod.castHom (dvd_refl 2) F.E).range
  pr := F.prE
  up := ZMod.castHom (dvd_refl 2) F.E
  up_mem v := ⟨v, rfl⟩
  pr_up v := by
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) v with rfl | rfl
    exacts [by simp, by simpa using F.oneE]
/-- The points modulo `P`, read in `L`. -/
def ptsL : Points p.Helper F.R.L :=
  ⟨fun j => algebraMap Fp _ (F.R.gridP.pts.x j), fun j l h => by simpa using (F.R.gridP.pts.apart j l h).map (algebraMap Fp F.R.L)⟩
@[reducible] def kind : Sort' → SeedEngine.Kind p.Helper (Slot F.R)
  | .bit => F.bits | .ring n => F.words.kind n | .wide => whole F.R.gridP.pts F.R.gridP.slots.x F.apart.1
  | .key => whole F.R.gridK.pts F.R.gridK.slots.x F.apart.2
  | .guard => whole F.ptsL (fun s => algebraMap Fp _ (F.R.gridP.slots.x s)) fun s j => by simpa [ptsL] using (F.apart.1 s j).map (algebraMap Fp F.R.L)
/-- The check field for bits. -/
@[reducible] def K : CheckRing p.Helper (Slot F.R) :=
  { Λ := F.R.K, pts := F.R.gridK.pts, slot := F.R.gridK.slots.x, isSlot := F.apart.2, node := F.node, nodes := F.nodes }

/-- The bits that open under a lifted mask: `m_b ⊕ s` in both parts, and the bits of `E_lo`. -/
inductive Lifted
  | wide (a : F.Index) (i : Fin (5 * 256)) (b : Fin 4) | narrow (a : F.Index) (i : Fin (6 * 256)) (b : Fin 5) | low (a : F.Index) (b : Fin 15)
instance : Fintype F.Lifted := Fintype.ofEquiv _ (proxy_equiv% F.Lifted)
/-- The values under squares: the masks of these bits, the signs, and the bits of `o`. -/
inductive Root | mask (l : F.Lifted) | sign (a : F.Index) (i : Entry) | cell (a : F.Index) (b : Fin 22)
instance : Fintype F.Root := Fintype.ofEquiv _ (proxy_equiv% F.Root)
variable {F} in
/-- The value is drawn modulo `2^(n + 1)`. -/
@[reducible] def Root.size : F.Root → Fin 22
  | mask (.wide _ _ b) => ⟨16 - b.val, by omega⟩ | mask (.narrow _ _ b) => ⟨15 - b.val, by omega⟩ | mask (.low _ b) => ⟨21 - b.val, by omega⟩
  | sign _ (.inl _) => 16 | sign _ (.inr _) => 15 | cell _ b => ⟨21 - b.val, by omega⟩
/-- The places: squares, gates, lifted bits, `e_u` and `e_o`. -/
inductive Spot
  | square (r : F.Root) | wide (a : F.Index) (i : Fin (5 * 256)) (x : F.wide.gates.Gate) | narrow (a : F.Index) (i : Fin (6 * 256)) (x : F.narrow.gates.Gate)
  | toss (a : F.Index) (x : F.kit.toss.Gate) | cells (a : F.Index) (x : F.kit.cells.Gate) | lifted (l : F.Lifted)
  | cover (a : F.Index) (c : Fin 256) | difference (a : F.Index)
instance : Fintype F.Spot := Fintype.ofEquiv _ (proxy_equiv% F.Spot)
variable {F} in
@[reducible] def Spot.sort : F.Spot → Sort' | square r => .ring r.size | cover .. => .ring 16 | difference _ => .ring 21 | _ => .bit

/-- The screen (`none`), and two values for each place: `f⁰` and `f¹` in `K`, and the two halves of `f^P` in `L`. -/
abbrev Part (p : Profile) := Option (p.Place × Bool)
/-- The pieces of all sources in the stream of one seed. `mask` is `r̂_U` and `round` is `υ_U`. `key` and `guard` hold screens and factors in `K` and in `L`. -/
structure Sources where
  root : (r : F.Root) → ZMod (2 ^ (r.size.val + 1))
  (wide : F.Index → Fin (5 * 256) → Fin F.wide.drawn → Bit) (narrow : F.Index → Fin (6 * 256) → Fin F.narrow.drawn → Bit)
  (coin : F.Index → Fin F.kit.drawn → Bit) (r : F.Index → Fin 256 → Short) (mask round : F.Index → Fp)
  (key : F.Index → Part p → F.R.K) (guard : F.Index → Part p → F.R.L)
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Fintype F.Sources := Fintype.ofEquiv _ (proxy_equiv% F.Sources)
instance : Inhabited F.Sources := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- A value for each place. -/
abbrev Values := (x : F.Spot) → (F.kind x.sort).V
/-- Outputs: verdict bits, the nonce, `û` and `r̂` (`none`), screens and factors. -/
@[reducible] def Made : Sort' → Type
  | .bit => F.Index × Fin 128 | .ring _ => F.Index × Entry | .wide => F.Index × Option (Fin 256) | .key | .guard => F.Index × Part p
/-- Lasting wires: both parts of the key, in each slot, at `n = 16`. Points are held modulo `2^22`, and messages and rows read them modulo `2^17` and `2^16`. -/
@[reducible] def Las : Sort' → Type | .ring _ => Slot F.R × Entry | _ => Empty
/-- A request: that of `Signers`, with `S`, the numbers of items and the salts of the holders, and the salts of the helpers. -/
structure Order extends OutsideTables.Order p where fresh : p.Helper → F.Dg

set_option linter.unusedVariables false in
/-- The setting, for the corrupt set `C` and the set `C⁺` of the proof. -/
@[reducible] def setting (C : Finset p.Helper) (C' : Sets p.Helper p.h) : Setting where
  H := p.Helper
  f := p.h
  corrupt := C
  σ := Slot F.R
  base := 0
  S := Sort'
  kind := F.kind
  Mod := Empty
  modulus := Empty.elim
  R := Unit
  K := F.K
  F := Empty.elim
  more _ := F.words.check
  E := F.E
  ptsE := F.ptsE
  slotE := F.slotE
  isSlotE := F.isSlotE
  prE := F.prE
  prE_one := F.oneE
  ptsQ m := m.elim
  slotQ m := m.elim
  isSlotQ m := m.elim
  embE := F.embE
  embQ m := m.elim
  θ m := m.elim
  w := 1
  star := 1
  deep := 0
  top := F.top
  Place := F.Spot
  Claim := Empty
  Tie _ := Empty
  Num := Empty
  Digit := Empty
  sort := Spot.sort
  claimSort _ := .bit
  Car _ := Empty
  Las := F.Las
  Out := F.Made
  lass s := by cases s <;> infer_instance
  outs s := by cases s <;> infer_instance
  lasSlot | .ring _, l => l.1
  Stream := F.Sources × F.Values
  Priv := Unit
  Entry := Unit
  Read := Unit
  Tag := Empty
  Rest := F.Sources × F.Values
  Dg := F.Dg
  Mac := F.Mac
  Name := F.Order ⊕ Bytes
  Str := F.Str
  A := F.A
  B := F.B
  Bundle := F.Bundle
  carrier := F.carrier
  family := F.family
/-- The set of the proof. -/
instance (C : Finset p.Helper) (C' : Sets p.Helper p.h) : (F.setting C C').Chosen := ⟨C'⟩
@[simp] theorem plus_eq (C : Finset p.Helper) (C' : Sets p.Helper p.h) : (F.setting C C').plus = C' := rfl

/-- The premises on the frame. -/
structure Ok : Prop where
  circuits : F.wide.Draws (Row.signed Row.three.wideMasses) ∧ F.narrow.Draws (Row.signed Row.three.narrowMasses) ∧ F.kit.Ok
  majority : 2 * p.h + 1 ≤ p.M
  /-- One seed for each set of `h` helpers. -/
  seeds : p.seeds + 1 = p.M.choose p.h
  /-- The reductions keep points and slots, and kill `2^17` and `2^16`. -/
  down₁ : (∀ j, F.down₁ (F.words.pts.x j) = F.R.grid₁.pts.x j) ∧ (∀ s, F.down₁ (F.words.slot s) = F.R.grid₁.slots.x s) ∧ (2 : F.R.G₁) ^ 17 = 0
  down₂ : (∀ j, F.down₂ (F.words.pts.x j) = F.R.grid₂.pts.x j) ∧ (∀ s, F.down₂ (F.words.slot s) = F.R.grid₂.slots.x s) ∧ (2 : F.R.G₂) ^ 16 = 0
end Frame

end OutsideTables.Run
