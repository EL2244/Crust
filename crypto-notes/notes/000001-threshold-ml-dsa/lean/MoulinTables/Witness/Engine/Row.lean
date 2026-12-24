import MoulinTables.Witness.Engine.Layouts
import MoulinTables.Witness.Wire.Rings
import MoulinTables.Witness.Rows
import MoulinCores.Witness.Engine.Nine

/-! # The premises of the joined claims are met on the row 17 of 25 beside 8

All 25 holders prepare. Bits have points in the field with 256 elements, and values modulo powers of 2 in a Galois ring of degree 8 modulo `2^22`. Both
checks run in degree 256. A batch has up to 128 nonces, kits and coins. On nine slots each kept or open place is packed, eight to a slot. -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame
open MoulinCores (bits)
open MoulinCores.Run (Words)
open MoulinCores.Run.Witness (Packer Tower exists_tower)
open MoulinCores.Run.Witness.Nine (Small Big card_small card_big embed fifteen)
open MoulinCores.Wire.Witness (first first_up)
open MoulinTables.Witness (large rows_ok)
open MoulinTables.Wire.Witness (AsInText inv_card)

/-! ## Points modulo a smaller power of 2 -/
section Cut
variable {H σ : Type} (w : Words H σ 21) (m : ℕ)
/-- The ring of points modulo `2^m`. -/
abbrev Cut := w.R ⧸ Ideal.span {(2 : w.R) ^ m}
def down : w.R →+* Cut w m := Ideal.Quotient.mk _
theorem two_pow : (2 : Cut w m) ^ m = 0 := by
  rw [← map_ofNat (down w m) 2, ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
def upCut : ZMod (2 ^ m) →+* Cut w m := ZMod.castHom (ringChar.dvd (by exact_mod_cast two_pow w m)) _
variable {m} (h : m ≤ 22)
def prCut : Cut w m →+ ZMod (2 ^ m) :=
  QuotientAddGroup.lift (Ideal.span {(2 : w.R) ^ m}).toAddSubgroup ((ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m))).toAddMonoidHom.comp w.pr) fun y hy => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (show y ∈ Ideal.span {(2 : w.R) ^ m} from hy)
    change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (w.pr _) = 0
    rw [← map_ofNat w.alg 2, ← map_pow, w.linear, map_mul, map_pow, map_ofNat]
    exact mul_eq_zero_of_left (by have := ZMod.natCast_self (2 ^ m); rwa [Nat.cast_pow, Nat.cast_ofNat] at this) _
theorem prCut_linear (c y) : prCut w h (upCut w m c * y) = c * prCut w h y := by
  rw [← ZMod.natCast_zmod_val c, map_natCast, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
theorem prCut_one : prCut w h 1 = 1 := by
  change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (w.pr 1) = 1
  rw [w.one, map_one]
end Cut

/-! ## The frame, on `κ + 1` slots -/
variable (κ : ℕ) [hκ : Fact (κ ≤ 8)]
theorem exists_small : ∃ s : Spots (Fin 25) (Fin (κ + 1)) Small, s.x (.inr 0) = 0 :=
  exists_spots Small (by have := hκ.out; rw [card_small]; simp; omega) 0
/-- Points and slots of bits. The first slot is 0. -/
def small : Spots (Fin 25) (Fin (κ + 1)) Small := (exists_small κ).choose
def tower : Tower 21 Small Big := (exists_tower embed 21).some
@[reducible] def words : Words (Fin 25) (Fin (κ + 1)) 21 := tower.words (small κ) fifteen
/-- The points of this ring, modulo `2^m`. -/
def cut (m : ℕ) : Spots (Fin 25) (Fin (κ + 1)) (Cut (words κ) m) := (tower.low.spots (small κ)).map (down (words κ) m)
theorem cardK : Fintype.card Big = 2 ^ 256 := Nat.card_eq_fintype_card.symm.trans card_big
def enc : Toss ≃ Big × Big := (Fintype.card_eq.1 (by
  rw [Fintype.card_prod, cardK, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  exact (pow_mul 2 8 64).symm)).some
/-- Modulo `q` and `P` holder `j` stands at `j + 1`, and lane `s` at `-(s + 1)`. -/
def spotsQ : Spots (Fin 25) (Fin 10) Fq := primeSpots Common.q 25 10 (by norm_num)
def spotsL : Spots (Fin 25) (Fin 1) (GaloisField prime 6) := (primeSpots prime 25 1 (by norm_num)).map (algebraMap _ _)
theorem zeroQ : spotsQ.slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod Common.q))
theorem zero_mapped (p N : ℕ) [Fact p.Prime] (h : N + 1 ≤ p) :
    ((primeSpots p N 1 h).map (algebraMap _ (GaloisField p 6))).slots.a 0 = 0 :=
  (congrArg (algebraMap (ZMod p) _) ((congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod p)))).trans (map_zero _)
theorem zeroL : spotsL.slots.a 0 = 0 := by rw [spotsL]; exact zero_mapped prime 25 _
theorem zeroK : ((small κ).map embed).slots.a 0 = 0 := (congrArg embed (exists_small κ).choose_spec).trans (map_zero _)
@[reducible] def rings : Wire.Rings large where
  K := Big
  L := GaloisField prime 6
  R₁ := Cut (words κ) 17
  R₂ := Cut (words κ) 16
  Slot := Fin (κ + 1)
  slots := ⟨0⟩
  ptsK := ((small κ).map embed).points
  ptsL := spotsL.points
  ptsQ := spotsQ.points
  pts₁ := (cut κ 17).points
  pts₂ := (cut κ 16).points
  slotK := ((small κ).map embed).slots.a
  slot₁ := (cut κ 17).slots.a
  slot₂ := (cut κ 16).slots.a
  lanes := ⟨fun t : Fin 9 => spotsQ.slots.a t.succ, fun _ _ h => spotsQ.slots.apart _ _ ((Fin.succ_injective _).ne h)⟩
  up₁ := upCut _ 17
  pr₁ := prCut _ (by norm_num)
  up₂ := upCut _ 16
  pr₂ := prCut _ (by norm_num)
  up := algebraMap _ _
  pr := first prime 6
  enc := enc
theorem cardL : Fintype.card (GaloisField prime 6) = prime ^ 6 := by rw [← Nat.card_eq_fintype_card, GaloisField.card prime 6 (by norm_num)]
/-- `pr` undoes `up`. -/
def Undoes {p : ℕ} {L : Type} [Field L] (pr : L →+ ZMod p) (up : ZMod p →+* L) : Prop := ∀ v, pr (up v) = v
theorem undoes (p n : ℕ) [Fact p.Prime] : Undoes (first p n) (algebraMap _ _) := first_up p n
theorem back_of {p : Profile} (R : Wire.Rings p) (h : Undoes R.pr R.up) : ∀ v, R.pr (R.up v) = v := h
theorem rings_ok : (rings κ).Ok (bits 256) :=
  ⟨(by decide : 2 * 8 + 1 ≤ 17), ⟨zeroK κ ▸ ((small κ).map embed).slots.slot 0, zeroL ▸ spotsL.slots.slot 0, zeroQ ▸ spotsQ.slots.slot 0⟩,
    fun t => ⟨((small κ).map embed).slots.slot t, (cut κ 17).slots.slot t, (cut κ 16).slots.slot t⟩, fun t : Fin 9 => spotsQ.slots.slot t.succ,
    ⟨prCut_linear (words κ) (m := 17) (by norm_num), prCut_one (words κ) (m := 17) (by norm_num), prCut_linear (words κ) (m := 16) (by norm_num),
      prCut_one (words κ) (m := 16) (by norm_num)⟩, back_of _ (undoes prime 6), enc.injective, inv_card cardK.ge, inv_card (cardL ▸ by norm_num)⟩

/-- Circuits that meet their premises. -/
structure Gates where
  (wide : PlaceCircuit 4) (narrow : PlaceCircuit 5) (kit : KitCircuit)
  ok : wide.Draws (Row.signed Row.three.wideMasses) ∧ narrow.Draws (Row.signed Row.three.narrowMasses) ∧ kit.Ok
theorem nodes : 15 ≤ residues Big := fifteen.trans (card_big.trans (residues_galoisField 2 256).symm).le
/-- The frame, before bundles, levels and pairs are sized. -/
@[reducible] def frame (g : Gates) : Frame large where
  wide := g.wide
  narrow := g.narrow
  kit := g.kit
  most := 128
  R := rings κ
  slots := inferInstanceAs (Fintype (Fin (κ + 1)))
  nonceSlot a := Fin.ofNat (κ + 1) a
  kitSlot a := Fin.ofNat (κ + 1) a
  apart := ⟨(rings_ok κ).zero, fun s => ((rings_ok κ).slots s).1, (rings_ok κ).lanes⟩
  back := (rings_ok κ).back
  node := (exists_nodes Big nodes).choose
  nodes := (exists_nodes Big nodes).choose_spec.1
  E := Small
  ptsE := (small κ).points
  slotE := (small κ).slots.a
  isSlotE := (small κ).slots.slot
  prE := first 2 8
  oneE := by simpa using first_up 2 8 1
  embE := embed
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  words := words κ
  down₁ := down _ 17
  down₂ := down _ 16
  Bundle := Empty
  carrier := nofun
  family := (wideCover ∅).family
  top := 0
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Str := ℕ
  A := Unit
  B := Unit

variable (g : Gates) (t a : ℕ)
theorem frame_ok : (resize (frame κ g) t a).Ok where
  circuits := g.ok
  preparers := (by decide : 2 * 8 + 1 ≤ #(univ : Finset (Fin 25)))
  seeds := rows_ok.2.2.1.trans (by decide +kernel)
  panels _ := ⟨fun _ => subset_univ _, fun _ => subset_univ _⟩
  down₁ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
  down₂ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
  coin := enc.bijective
/-- The sizes: batches of up to 128 items of each kind (section 5 of specs/frazil.md admits 128 attempts, 512 kits and 128 coins), digests of 64 bytes, MACs of
32, residue fields of `2^256` elements, and strings that are numbers. -/
structure Sized {p : Profile} (F : Frame p) : Prop where
  most : F.most = 128
  hash : Fintype.card F.Dg = 2 ^ 512 ∧ Fintype.card F.Mac = 2 ^ 256
  fields : Fintype.card F.R.K = 2 ^ 256 ∧ residues F.words.check.Λ = 2 ^ 256 ∧ Fintype.card F.R.L = prime ^ 6 ∧
    residues F.small.check.Λ = 2 ^ 256
  strings : Nonempty (F.Str ≃ ℕ)
theorem sized : Sized (resize (frame κ g) t a) := by
  refine ⟨rfl, ⟨Nat.card_eq_fintype_card.symm.trans ?_, Nat.card_eq_fintype_card.symm.trans ?_⟩,
    ⟨cardK, tower.high.residues_eq.trans card_big, cardL, tower.high.residues_eq.trans card_big⟩, ⟨.refl _⟩⟩
  · change Nat.card (Fin 512 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · change Nat.card (Fin 256 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

instance : Fact (0 ≤ 8) := ⟨by norm_num⟩
instance : Fact (8 ≤ 8) := ⟨le_rfl⟩
/-- **The premises of the joined claims hold together on one slot,** for each corrupt set inside a set of eight holders and each way to read replies. -/
theorem joined_one (g : Gates) : ∃ F : Frame large, (F.wide = g.wide ∧ F.narrow = g.narrow ∧ F.kit = g.kit) ∧ Sized F ∧ Fintype.card F.R.Slot = 1 ∧
    ∀ (C : Finset large.Party) (C' : Sets large.Party large.f), C ⊆ C'.1 → ∀ read, ∃ layout,
      Joined (F := F) (C := C) (C' := C') ⟨layout, read⟩ (2 ^ 256) (bits 256) := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize (frame 0 g) t a) := ⟨_, _, roomy_resize _⟩
  refine ⟨resize (frame 0 g) t a, ⟨rfl, rfl, rfl⟩, sized 0 g t a, Fintype.card_fin 1, fun C C' h read => ?_⟩
  obtain ⟨layout, ok⟩ := layouts_exist (frame_ok 0 g t a).preparers room C C' read
  exact ⟨layout, rows_ok.1, rings_ok 0, frame_ok 0 g t a, ok, ⟨(by decide : 1 ≤ 8), h⟩, Nat.one_le_two_pow, (sized 0 g t a).fields.1.ge,
    (sized 0 g t a).fields.2.1.ge, (sized 0 g t a).fields.2.2.2.ge⟩

/-! ## Nine slots -/
variable (n : ℕ)
/-- The ways into bundles. Only bits and values modulo powers of 2 have places. -/
theorem bits_packs : ∃ P : Packer (resize (frame 8 g) t a).bits 8, P.Reads := by
  let θ := Module.finBasisOfFinrankEq (ZMod 2) Small (GaloisField.finrank 2 (by norm_num))
  refine ⟨⟨⟨Small, (small 8).points, (small 8).slots⟩, fun c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) ?_ (θ c),
    fun c => (θ.coord c).toAddMonoidHom⟩, fun c c' v => ?_⟩
  · rintro _ ⟨v, rfl⟩ h
    rw [show v = 0 from ((frame 8 g).bits.pr_up v).symm.trans h, map_zero]
    rfl
  · change θ.repr (θ c' * ZMod.castHom (dvd_refl 2) Small v) c = _
    rw [show ZMod.castHom (dvd_refl 2) Small = algebraMap (ZMod 2) Small from Subsingleton.elim _ _, mul_comm, ← Algebra.smul_def, map_smul,
      θ.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases z : c = c'
    · simp [z]
    · simp [z, Ne.symm z]
def packer : ∀ s, Packer ((resize (frame 8 g) t a).kind s) 8
  | .bit => (bits_packs g t a).choose
  | .ring m => (tower.packs (small 8) fifteen card_small m).choose
  | .zero | .lane _ | .wide | .key | .toss | .guard => ⟨⟨Small, (small 8).points, (small 8).slots⟩, fun _ => default, 0⟩
/-- The frame with its sizes. -/
abbrev nine := repack (resize (frame 8 g) t a) (packer g t a) n
theorem nine_ok : (nine g t a n).Ok :=
  have h := frame_ok 8 g t a
  ⟨h.circuits, h.preparers, h.seeds, h.panels, h.down₁, h.down₂, h.coin⟩
/-- The 25 preparers are enough for nine slots, and each set of 17 or more holds an anchor. -/
theorem spare {C C'} (P : ((nine g t a n).setting C C').Program) (h : P.preparers = (univ : Finset (Fin 25))) : P.Spare := by
  have same {d d' : DecidableEq (Fin 25)} {j O} {S : Finset (Finset (Fin 25))} (z : @insert _ _ (@instInsert _ d) j O ∈ S) :
      @insert _ _ (@instInsert _ d') j O ∈ S := Subsingleton.elim d d' ▸ z
  have anchor (A : Finset (Fin 25)) (hA : 25 ≤ #A + 8) : ∃ O ⊆ A, #O = 9 ∧ ∀ j ∉ O, insert j O ∈ (wideCover ∅).family := by
    have := card_add_card_compl A
    rw [Fintype.card_fin] at this
    obtain ⟨O, o₁, o₂, o₃⟩ := (wide_ok Aᶜ (by omega)).2.2.2.2.2
    exact ⟨O, fun j hj => by_contra fun z => disjoint_left.1 o₂ hj (mem_compl.2 z), o₁, fun j hj => same (o₃ j hj)⟩
  refine ⟨by rw [h]; exact (by decide : 2 * 8 + Fintype.card (Fin 9) ≤ #(univ : Finset (Fin 25))), (by decide : Fintype.card (Fin 9) ≤ 8 + 1),
    (wide_ok ∅ (by simp)).2.2.2.2.1, fun A _ hA => ?_⟩
  rw [h] at hA
  obtain ⟨O, o₁, o₂, o₃⟩ := anchor A hA
  exact ⟨O, o₁, o₂, fun j _ hj => same (o₃ j hj)⟩

/-- **The premises of the joined claims hold together on nine slots.** Nonces and kits use all slots. Each kept or open place is packed, and its value reads
back from the element of its slot. -/
theorem joined_nine (g : Gates) : ∃ F : Frame large, (F.wide = g.wide ∧ F.narrow = g.narrow ∧ F.kit = g.kit) ∧ Sized F ∧ Fintype.card F.R.Slot = 9 ∧
    (∀ s, (∃ a < F.most, F.nonceSlot a = s) ∧ ∃ a < F.most, F.kitSlot a = s) ∧
    ∀ (C : Finset large.Party) (C' : Sets large.Party large.f), C ⊆ C'.1 → ∀ read, ∃ layout,
      Joined (F := F) (C := C) (C' := C') ⟨layout, read⟩ (2 ^ 256) (bits 256) ∧ ∀ o : F.Order, let P := o.program (layout o)
        (∀ x, o.Has x.item → P.Checked x ∧ (P.bundle x).isSome) ∧
        ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V, ∀ x b, P.bundle x = some b →
          ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize (frame 8 g) t a) := ⟨_, _, roomy_resize _⟩
  let F := resize (frame 8 g) t a
  let n := Fintype.card (Tag F) + F.depth + 1
  have hit (s : Fin 9) : ∃ a < 128, Fin.ofNat 9 a = s := ⟨s, by omega, Fin.ext (Nat.mod_eq_of_lt s.2)⟩
  have z := sized 8 g t a
  have room' : Roomy (nine g t a n) := ⟨room.pairs, room.levels⟩
  refine ⟨nine g t a n, ⟨rfl, rfl, rfl⟩, ⟨z.most, z.hash, z.fields, z.strings⟩, Fintype.card_fin 9, fun (s : Fin 9) => ⟨hit s, hit s⟩,
    fun C C' h read => ?_⟩
  obtain ⟨e⟩ := exists_pairs room' C C'
  refine ⟨fun o => packed e (bundles o), ⟨rows_ok.1, rings_ok 8, nine_ok g t a n,
    packed_ok e (nine_ok g t a n).preparers room' bundles read fun o x b hx =>
      ⟨spare _ _ _ _ _ rfl, (checked_iff x).2 (bundle_spec hx).1, round_bundle hx⟩,
    ⟨(by decide : 1 ≤ 8), h⟩, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩,
    fun o => ⟨fun x hx => ⟨(checked_iff x).2 hx, all_packed (F := F) g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega)
      ((checked_iff x).2 hx)⟩,
    reads_back (bits_packs g t a).choose_spec fun m => (tower.packs (small 8) fifteen card_small m).choose_spec⟩⟩

end MoulinTables.Run.Witness
