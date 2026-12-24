import MoulinTables.Statement.Engine.Gates
import MoulinTables.Statement.Wire.Game
import MoulinCores.Statement.Engine.Programs

/-! # Frazil on the engine: rings, places and names

The engine on seeds (`SeedEngine`) runs programs in a *setting*. This file gives the setting for one key in three rounds: the kinds of
values, the places of a batch, the stream of a seed and the names of outputs. A batch has no input, no sum place, no tie and no carried wire. -/
noncomputable section
namespace MoulinTables.Run
open Common Finset Function Classical SeedEngine
open MoulinCores.Run (Words whole)
open MoulinCores.Circuits (Bit)

/-- A check ring modulo `2^(size + 1)` for the points of `w`. -/
structure Smaller {H σ : Type} (w : Words H σ 21) where
  (size : Fin 22) (check : CheckRing H σ) (emb : w.R →+* check.Λ)
  points : (∀ j, emb (w.pts.x j) = check.pts.x j) ∧ ∀ s, emb (w.slot s) = check.slot s
  char : CharP check.Λ (2 ^ (size.val + 1))
namespace Smaller
variable {H σ : Type} {w : Words H σ 21}
/-- A row of a value modulo `2^(m + 1)` is read times `2^(size - m)`. -/
def into (c : Smaller w) (m : Fin 22) (h : m ≤ c.size) : (w.kind m).Into c.check where
  emb := c.emb
  point := c.points.1
  slot := c.points.2
  factor := 2 ^ (c.size.val - m.val)
  zero := by
    rintro _ ⟨v, rfl⟩
    have := c.char
    change _ ↔ ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (m.val + 1))) (w.pr (w.alg v)) = 0
    rw [w.pr_alg, ← ZMod.natCast_zmod_val v, map_natCast, map_natCast, map_natCast, ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul,
      CharP.cast_eq_zero_iff _ (2 ^ (c.size.val + 1)), ZMod.natCast_eq_zero_iff,
      show 2 ^ (c.size.val + 1) = 2 ^ (c.size.val - m.val) * 2 ^ (m.val + 1) by rw [← pow_add]; congr 1; omega]
    exact Nat.mul_dvd_mul_iff_left (by positivity)
/-- The check ring of `w` itself. -/
@[reducible] def all (w : Words H σ 21) : Smaller w :=
  ⟨21, w.check, w.emb, w.points, charP_of_injective_ringHom (f := w.emb.comp w.alg) w.faithful _⟩
end Smaller

/-- The data of the profile beyond `p`. -/
structure Frame (p : Profile) where
  (wide : PlaceCircuit 4) (narrow : PlaceCircuit 5) (kit : KitCircuit)
  /-- The largest batch. -/
  most : ℕ
  /-- The rings of the steps after a pass, and the slots of nonces and kits by their index. -/
  R : Wire.Rings p
  [slots : Fintype R.Slot]
  (nonceSlot kitSlot : ℕ → R.Slot)
  apart : (R.ptsK.Slot 0 ∧ R.ptsL.Slot 0 ∧ R.ptsQ.Slot 0) ∧ (∀ s, R.ptsK.Slot (R.slotK s)) ∧ ∀ s, R.ptsQ.Slot (R.lanes.x s)
  back : ∀ v, R.pr (R.up v) = v
  /-- The nodes of the check in `K`, and points of bits in `E`. -/
  (node : ℕ → R.K) (nodes : Nodes node)
  (E : Type) [ringE : CommRing E] [charE : CharP E 2] (ptsE : Points p.Party E) (slotE : R.Slot → E) (isSlotE : ∀ s, ptsE.Slot (slotE s))
  (prE : E →+ Bit) (oneE : prE 1 = 1) (embE : E →+* R.K)
  pointsE : (∀ j, embE (ptsE.x j) = R.ptsK.x j) ∧ ∀ s, embE (slotE s) = R.slotK s
  /-- The one ring for values modulo powers of 2, with its check ring, and the reductions modulo `2^17` and `2^16`. -/
  (words : Words p.Party R.Slot 21) (down₁ : words.R →+* R.R₁) (down₂ : words.R →+* R.R₂)
  /-- A second check ring for these values. Section 2 of proofs/frazil.md takes it modulo `2^17`, for batches with no kit. By default it is the first ring again. -/
  small : Smaller words := .all words
  /-- Bundles of packed places with their rings, and the sets that have keys for covers. -/
  (Bundle : Type) [bundles : Fintype Bundle] (carrier : Bundle → Carrier p.Party R.Slot) (family : Finset (Finset p.Party))
  /-- The sizes and types of the engine's check and hash. -/
  top : ℕ
  (Dg Mac Str A B : Type) [dg : Fintype Dg] [dg' : Nonempty Dg] [mac : AddCommGroup Mac] [mac' : Fintype Mac] [left : Fintype A] [right : Fintype B]
  /-- The stream in an answer of the engine's hash, from which a program may read its coins. -/
  Tail : Type := Unit
  [tail : Fintype Tail] [tail' : Nonempty Tail]
attribute [instance] Frame.slots Frame.bundles Frame.ringE Frame.charE Frame.dg Frame.dg' Frame.mac Frame.mac' Frame.left Frame.right
  Frame.tail Frame.tail'

namespace Frame
variable {p : Profile} (F : Frame p)
/-- An index in a batch. -/
abbrev Index := Fin F.most
/-- A place of the wide part or of the narrow part. -/
abbrev Entry := Fin (5 * 256) ⊕ Fin (6 * 256)

/-- Kinds of values: bits, values modulo `2^(n + 1)`, residues modulo `q` at 0 and in a lane, residues modulo `P`, whole values of `K` in a slot and at 0, and
whole values of `L`. -/
inductive Sort' (p : Profile) | bit | ring (n : Fin 22) | zero | lane (s : Fin (p.T - p.f)) | wide | key | toss | guard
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
  { V := Fp, P := F.R.L, pts := F.R.ptsL, slot _ := 0, isSlot _ := F.apart.1.2.1, W := F.R.up.range, pr := F.R.pr, up := F.R.up,
    up_mem v := ⟨v, rfl⟩, pr_up := F.back }
@[reducible] def kind : Sort' p → Kind p.Party F.R.Slot
  | .bit => F.bits | .ring n => F.words.kind n | .zero => whole F.R.ptsQ (fun _ => 0) fun _ => F.apart.1.2.2
  | .lane s => whole F.R.ptsQ (fun _ => F.R.lanes.x s) fun _ => F.apart.2.2 s | .wide => F.modP
  | .key => whole F.R.ptsK F.R.slotK F.apart.2.1 | .toss => whole F.R.ptsK (fun _ => 0) fun _ => F.apart.1.1
  | .guard => whole F.R.ptsL (fun _ => 0) fun _ => F.apart.1.2.1
/-- The check field for bits. -/
@[reducible] def K : CheckRing p.Party F.R.Slot :=
  { Λ := F.R.K, pts := F.R.ptsK, slot := F.R.slotK, isSlot := F.apart.2.1, node := F.node, nodes := F.nodes }
/-- The check rings for values modulo powers of 2: the whole one, and the second one (`true`). -/
@[reducible] def more : Bool → CheckRing p.Party F.R.Slot | false => F.words.check | true => F.small.check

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
@[reducible] def Spot.sort : F.Spot → Sort' p | square r => .ring r.size | cover .. => .ring 16 | difference _ => .ring 21 | _ => .bit

/-- The whole values of a coin: the two parts of `κ`, and for each owner `ξ` (0) and the two parts of `λ`. -/
abbrev Part (p : Profile) := Bool ⊕ p.Party × Fin 3
/-- The pieces of all sources in the stream of one seed. `mask` is `r̂_U` and `round` is `υ_U`. `seed` holds `σ` and `δ` (`true`), and `guard` holds `ξ'` and `λ'` (`true`). -/
structure Sources where
  root : (r : F.Root) → ZMod (2 ^ (r.size.val + 1))
  (wide : F.Index → Fin (5 * 256) → Fin F.wide.drawn → Bit) (narrow : F.Index → Fin (6 * 256) → Fin F.narrow.drawn → Bit)
  (coin : F.Index → Fin F.kit.drawn → Bit) (r : F.Index → Fin 256 → Short) (μ : F.Index → Vec 5 Fq) (mask round : F.Index → Fp)
  (seed : F.Index → p.Party → Bool → F.R.K) (guard : F.Index → p.Party → Bool → F.R.L) (toss : F.Index → Part p → F.R.K)
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Fintype F.Sources := Fintype.ofEquiv _ (proxy_equiv% F.Sources)
instance : Inhabited F.Sources := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- A value for each place. -/
abbrev Values := (x : F.Spot) → (F.kind x.sort).V
/-- Outputs: verdict bits, the nonce, `μ` in both forms, `û` and `r̂` (`none`), and the whole values. -/
@[reducible] def Made : Sort' p → Type
  | .bit => F.Index × Fin 128 | .ring _ => F.Index × Entry | .zero | .lane _ => F.Index × Fin (5 * 256) | .wide => F.Index × Option (Fin 256)
  | .key | .guard => F.Index × p.Party × Bool | .toss => F.Index × Part p
/-- Lasting wires: both parts of the key, in each slot, at `n = 16`. Points are held modulo `2^22`, and messages and rows read them modulo `2^17` and `2^16`. -/
@[reducible] def Las : Sort' p → Type | .ring _ => F.R.Slot × Entry | _ => Empty
/-- What a request holds: the numbers of nonces, kits and coins, and the salts. -/
structure Order where (nonces kits coins : ℕ) (salt : p.Party → F.Dg)

set_option linter.unusedVariables false in
/-- The setting, for the corrupt set `C` and the set `C⁺` of the proof. -/
@[reducible] def setting (C : Finset p.Party) (C' : Sets p.Party p.f) : Setting where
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
  Tail := F.Tail
/-- The set of the proof. -/
instance (C : Finset p.Party) (C' : Sets p.Party p.f) : (F.setting C C').Chosen := ⟨C'⟩
@[simp] theorem plus_eq (C : Finset p.Party) (C' : Sets p.Party p.f) : (F.setting C C').plus = C' := rfl

/-- The premises on the frame. -/
structure Ok : Prop where
  circuits : F.wide.Draws (Row.signed Row.three.wideMasses) ∧ F.narrow.Draws (Row.signed Row.three.narrowMasses) ∧ F.kit.Ok
  preparers : 2 * p.f + 1 ≤ #p.preparers
  /-- One seed for each set of `f` holders. -/
  seeds : p.seeds + 1 = p.N.choose p.f
  /-- Panels are made of preparers. -/
  panels : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers
  /-- The reductions keep points and slots, and kill `2^17` and `2^16`. -/
  down₁ : (∀ j, F.down₁ (F.words.pts.x j) = F.R.pts₁.x j) ∧ (∀ s, F.down₁ (F.words.slot s) = F.R.slot₁ s) ∧ (2 : F.R.R₁) ^ 17 = 0
  down₂ : (∀ j, F.down₂ (F.words.pts.x j) = F.R.pts₂.x j) ∧ (∀ s, F.down₂ (F.words.slot s) = F.R.slot₂ s) ∧ (2 : F.R.R₂) ^ 16 = 0
  /-- The coin is all of `K²`, so `ℓ = 256`. -/
  coin : Bijective F.R.enc
end Frame

end MoulinTables.Run
