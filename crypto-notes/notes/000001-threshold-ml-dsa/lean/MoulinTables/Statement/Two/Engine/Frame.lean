import MoulinTables.Statement.Two.Engine.Gates
import MoulinTables.Statement.Two.Wire.Game
import MoulinCores.Statement.Engine.Programs

/-! # Frazil on the engine in two rounds: rings, places and names

The setting of the engine on seeds for one key in two rounds, as `Engine/Frame` gives it in three. An attempt holds its kit, and both lie in one slot. New are the
place `e_Γ` modulo `P` with a third check ring, and the residues modulo the five primes, which outputs alone read. A batch has no input, no sum place, no
tie and no carried wire. -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Finset Function Classical SeedEngine Wire
open MoulinCores.Run (Words whole)
open MoulinCores.Circuits (Bit)
open MoulinTables.Run (PlaceCircuit)

/-- The data of the profile beyond `p`. -/
structure Frame (p : Profile) where
  (wide : PlaceCircuit 4) (narrow : PlaceCircuit 5) (kit : KitCircuit p.row)
  /-- The largest batch. -/
  most : ℕ
  /-- The rings and roles of the steps after a pass, and the slot of an attempt by its index. -/
  R : Rings p
  [slots : Fintype R.Slot]
  slot : ℕ → R.Slot
  apart : (R.ptsK.Slot 0 ∧ R.ptsQ.Slot 0 ∧ ∀ i, (R.pts i).Slot 0) ∧ (∀ s, R.ptsK.Slot (R.slotK s)) ∧ ∀ s, R.ptsQ.Slot (R.lanes.x s)
  /-- The nodes of the check in `K`, and points of bits in `E`. -/
  (node : ℕ → R.K) (nodes : Nodes node)
  (E : Type) [ringE : CommRing E] [charE : CharP E 2] (ptsE : Points p.Party E) (slotE : R.Slot → E) (isSlotE : ∀ s, ptsE.Slot (slotE s))
  (prE : E →+ Bit) (oneE : prE 1 = 1) (embE : E →+* R.K)
  pointsE : (∀ j, embE (ptsE.x j) = R.ptsK.x j) ∧ ∀ s, embE (slotE s) = R.slotK s
  /-- The one ring for values modulo powers of 2, with its check ring, and the reductions modulo `2^n` and `2^(n - 1)`. -/
  (words : Words p.Party R.Slot 21) (down₁ : words.R →+* R.R₁) (down₂ : words.R →+* R.R₂)
  /-- The field that holds the points of residues modulo `P` and checks them. The form of proofs/frazil.md is the case in which the points lie in the prime field. -/
  (L : Type) [fieldL : Field L] [finL : Fintype L] (ptsL : Points p.Party L) (zeroL : ptsL.Slot 0)
  (up : Fp →+* L) (pr : L →+ Fp) (back : ∀ v, pr (up v) = v) (nodeL : ℕ → L) (nodesL : Nodes nodeL)
  /-- Bundles of packed places with their rings, and the sets that have keys for covers. -/
  (Bundle : Type) [bundles : Fintype Bundle] (carrier : Bundle → Carrier p.Party R.Slot) (family : Finset (Finset p.Party))
  /-- The sizes and types of the engine's check and hash. -/
  top : ℕ
  (Dg Mac Str A B : Type) [dg : Fintype Dg] [dg' : Nonempty Dg] [mac : AddCommGroup Mac] [mac' : Fintype Mac] [left : Fintype A] [right : Fintype B]
  /-- The stream in an answer of the engine's hash, from which a program may read its coins. -/
  Tail : Type := Unit
  [tail : Fintype Tail] [tail' : Nonempty Tail]
attribute [instance] Frame.slots Frame.bundles Frame.ringE Frame.charE Frame.fieldL Frame.finL Frame.dg Frame.dg' Frame.mac Frame.mac' Frame.left
  Frame.right Frame.tail Frame.tail'

namespace Frame
variable {p : Profile} (F : Frame p)
/-- An index in a batch. -/
abbrev Index := Fin F.most
/-- A place of the wide part or of the narrow part. -/
abbrev Entry := Fin (5 * 256) ⊕ Fin (6 * 256)

/-- Kinds of values: bits, values modulo `2^(n + 1)`, residues modulo `q` at 0 and in a lane, residues modulo `P`, residues modulo one of the five primes, and
whole values of `K` in a slot and at 0. -/
inductive Sort' (p : Profile) | bit | ring (n : Fin 22) | zero | lane (s : Fin (p.T - p.f)) | wide | small (i : Fin 5) | key | toss
instance : Fintype (Sort' p) := Fintype.ofEquiv _ (proxy_equiv% Sort' p)
@[reducible] def bits : Kind p.Party F.R.Slot where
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
@[reducible] def modP : Kind p.Party F.R.Slot :=
  { V := Fp, P := F.L, pts := F.ptsL, slot _ := 0, isSlot _ := F.zeroL, W := F.up.range, pr := F.pr, up := F.up, up_mem v := ⟨v, rfl⟩, pr_up := F.back }
@[reducible] def kind : Sort' p → Kind p.Party F.R.Slot
  | .bit => F.bits | .ring n => F.words.kind n | .zero => whole F.R.ptsQ (fun _ => 0) fun _ => F.apart.1.2.1
  | .lane s => whole F.R.ptsQ (fun _ => F.R.lanes.x s) fun _ => F.apart.2.2 s | .wide => F.modP
  | .small i => whole (F.R.pts i) (fun _ => 0) fun _ => F.apart.1.2.2 i
  | .key => whole F.R.ptsK F.R.slotK F.apart.2.1 | .toss => whole F.R.ptsK (fun _ => 0) fun _ => F.apart.1.1
/-- The check field for bits. -/
@[reducible] def K : CheckRing p.Party F.R.Slot :=
  { Λ := F.R.K, pts := F.R.ptsK, slot := F.R.slotK, isSlot := F.apart.2.1, node := F.node, nodes := F.nodes }
/-- The check rings for values modulo powers of 2 (`false`) and for residues modulo `P`, which lie at 0 in all slots. -/
@[reducible] def more : Bool → CheckRing p.Party F.R.Slot
  | false => F.words.check
  | true => { Λ := F.L, pts := F.ptsL, slot _ := 0, isSlot _ := F.zeroL, node := F.nodeL, nodes := F.nodesL }

/-- The bits that open under a lifted mask: `m_b ⊕ s` in both parts, and the bits of `E_lo`. -/
inductive Lifted
  | wide (a : F.Index) (i : Fin (5 * 256)) (b : Fin 4) | narrow (a : F.Index) (i : Fin (6 * 256)) (b : Fin 5) | low (a : F.Index) (b : Fin p.row.lowBits)
instance : Fintype F.Lifted := Fintype.ofEquiv _ (proxy_equiv% F.Lifted)
/-- The values under squares: the masks of these bits, the signs, and the bits of `o`. -/
inductive Root | mask (l : F.Lifted) | sign (a : F.Index) (i : Entry) | cell (a : F.Index) (b : Fin 22)
instance : Fintype F.Root := Fintype.ofEquiv _ (proxy_equiv% F.Root)
variable {F} in
/-- The value is drawn modulo `2^(n + 1)`. -/
@[reducible] def Root.size : F.Root → Fin 22
  | mask (.wide _ _ b) => ⟨p.row.wideTop - b.val, by omega⟩ | mask (.narrow _ _ b) => ⟨p.row.narrowTop - b.val, by omega⟩
  | mask (.low _ b) => ⟨21 - b.val, by omega⟩
  | sign _ (.inl _) => p.row.wideTop | sign _ (.inr _) => p.row.narrowTop | cell _ b => ⟨21 - b.val, by omega⟩
/-- The places: squares, gates, lifted bits, `e_u`, `e_o` and `e_Γ`. -/
inductive Spot
  | square (r : F.Root) | wide (a : F.Index) (i : Fin (5 * 256)) (x : F.wide.gates.Gate) | narrow (a : F.Index) (i : Fin (6 * 256)) (x : F.narrow.gates.Gate)
  | toss (a : F.Index) (x : F.kit.toss.Gate) | cells (a : F.Index) (x : F.kit.cells.Gate) | lifted (l : F.Lifted)
  | cover (a : F.Index) (c : Fin 256) | difference (a : F.Index) | gram (a : F.Index) (i : Fin 128)
instance : Fintype F.Spot := Fintype.ofEquiv _ (proxy_equiv% F.Spot)
variable {F} in
@[reducible] def Spot.sort : F.Spot → Sort' p
  | square r => .ring r.size | cover .. => .ring p.row.wideTop | difference _ => .ring 21 | gram .. => .wide | _ => .bit

/-- The whole values of a coin: the two parts of `κ`, and for each owner `ξ` (0) and the two parts of `λ`. -/
abbrev Part (p : Profile) := Bool ⊕ p.Party × Fin 3
/-- The pieces of all sources in the stream of one seed. `piece` holds `r_U`, `γ_U` and `r̂_U`, and `round` their `υ_U`. `seed` holds `σ` and `δ` (`true`). Each holder has
labels `K` for each attempt and `Δ` for the batch, and only those of garblers are used. -/
structure Sources where
  root : (r : F.Root) → ZMod (2 ^ (r.size.val + 1))
  (wide : F.Index → Fin (5 * 256) → Fin F.wide.drawn → Bit) (narrow : F.Index → Fin (6 * 256) → Fin F.narrow.drawn → Bit)
  (coin : F.Index → Fin F.kit.drawn → Bit) (piece round : F.Index → Piece p.row p.seeds) (μ : F.Index → Vec 5 Fq)
  (seed : F.Index → p.Party → Bool → F.R.K) (label : F.Index → p.Party → Labels F.R) (delta : p.Party → Labels F.R) (toss : F.Index → Part p → F.R.K)
instance : Fintype (Piece p.row p.seeds) := inferInstance
instance : Fintype (Labels F.R) := inferInstance
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Fintype F.Sources := Fintype.ofEquiv _ (proxy_equiv% F.Sources)
instance : Inhabited F.Sources := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- A value for each place. -/
abbrev Values := (x : F.Spot) → (F.kind x.sort).V
/-- The outputs modulo one prime: `û`, `Γ̂`, `r̂`, `K` and `Δ`. -/
inductive Residue (i : Fin 5)
  | second (a : F.Index) (c : Fin 256) | gram (a : F.Index) (c : Fin 128) | mask (a : F.Index)
  | label (a : F.Index) (g : p.Party) (e : Fin (F.R.len i)) | delta (g : p.Party) (e : Fin (F.R.len i))
instance (i : Fin 5) : Fintype (F.Residue i) := Fintype.ofEquiv _ (proxy_equiv% F.Residue i)
/-- Outputs: verdict bits, the nonce, `μ` in both forms, the residues modulo the primes, and the whole values. -/
@[reducible] def Made : Sort' p → Type
  | .bit => F.Index × Cell p | .ring _ => F.Index × Entry | .zero | .lane _ => F.Index × Fin (5 * 256) | .wide => Empty
  | .small i => F.Residue i | .key => F.Index × p.Party × Bool | .toss => F.Index × Part p
/-- Lasting wires: both parts of the key, in each slot, and `g₀ Γ`. Points of the key are held modulo `2^22`, and messages and rows read them modulo `2^n` and
`2^(n - 1)`. -/
@[reducible] def Las : Sort' p → Type | .ring _ => F.R.Slot × Entry | .wide => Fin 128 | _ => Empty
/-- What a request holds: the numbers of attempts and coins, and the salts. -/
structure Order where (attempts coins : ℕ) (salt : p.Party → F.Dg)

set_option linter.unusedVariables false in
/-- The setting, for the corrupt set `C` and the set `C⁺` of the proof. -/
@[reducible] def setting (C : Finset p.Party) (C' : Sets p.Party p.f) : SeedEngine.Setting where
  H := p.Party
  f := p.f
  corrupt := C
  σ := F.R.Slot
  base := default
  S := Sort' p
  kind := F.kind
  Mod := Empty
  modulus := Empty.elim
  R := Bool
  K := F.K
  F := Empty.elim
  more := F.more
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
  lasSlot | .ring _, l => l.1 | .wide, _ => default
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
  Tail := F.Tail
/-- The set of the proof. -/
instance (C : Finset p.Party) (C' : Sets p.Party p.f) : (F.setting C C').Chosen := ⟨C'⟩
@[simp] theorem plus_eq (C : Finset p.Party) (C' : Sets p.Party p.f) : (F.setting C C').plus = C' := rfl

/-- The premises on the frame. -/
structure Ok : Prop where
  circuits : F.wide.Draws (Row.signed p.row.wideMasses) ∧ F.narrow.Draws (Row.signed p.row.narrowMasses) ∧ F.kit.Ok
  preparers : 2 * p.f + 1 ≤ #p.preparers
  /-- One seed for each set of `f` holders. -/
  seeds : p.seeds + 1 = p.N.choose p.f
  /-- Panels are made of preparers. -/
  panels : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ (∀ i, p.narrow a i ⊆ p.preparers) ∧ F.R.panel a ⊆ p.preparers
  /-- The reductions keep points and slots, and kill `2^n` and `2^(n - 1)`. -/
  down₁ : (∀ j, F.down₁ (F.words.pts.x j) = F.R.pts₁.x j) ∧ (∀ s, F.down₁ (F.words.slot s) = F.R.slot₁ s) ∧ (2 : F.R.R₁) ^ p.row.n = 0
  down₂ : (∀ j, F.down₂ (F.words.pts.x j) = F.R.pts₂.x j) ∧ (∀ s, F.down₂ (F.words.slot s) = F.R.slot₂ s) ∧ (2 : F.R.R₂) ^ (p.row.n - 1) = 0
  /-- The coin is all of `K²`, so `ℓ = 256`. -/
  coin : Bijective F.R.enc
  /-- Names of items are numbered batch by batch (`Frame.name`). -/
  batch : ∀ a, F.R.batch a = a / F.most
end Frame

end MoulinTables.Two.Run
