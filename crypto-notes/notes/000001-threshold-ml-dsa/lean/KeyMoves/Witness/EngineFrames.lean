import KeyMoves.Statement.EngineClaim
import KeyMoves.Witness.Rule
import MoulinTables.Witness.Engine.Counted
import SeedEngine.Keyed.Statement.Keys

/-! # Teams exist for each whole set-up at 4 to 25 lines

The rings are those of the row 17 of 25 on one slot, for any number of holders up to 25. No set has a key for covers, and each message has a string. -/
noncomputable section
namespace KeyMoves.Witness.Engine
open Common Finset Function Classical SeedEngine SeedEngine.Witness
open MoulinCores (bits)
open MoulinCores.Run (Words)
open MoulinCores.Run.Witness.Nine (Small Big card_small card_big embed fifteen)
open MoulinCores.Wire.Witness (first first_up)
open MoulinTables (Profile prime Wire.Rings)
open MoulinTables.Wire.Witness (inv_card)
open MoulinTables.Run MoulinTables.Run.Witness
open KeyMoves.OnEngine (Team)

variable {p : Profile} (h : p.N ≤ 25 ∧ p.T ≤ 25)
include h in
theorem exists_few : ∃ s : Spots p.Party (Fin 1) Small, s.x (.inr 0) = 0 := exists_spots Small (by rw [card_small]; simp; omega) 0
def few : Spots p.Party (Fin 1) Small := (exists_few h).choose
@[reducible] def words : Words p.Party (Fin 1) 21 := tower.words (few h) fifteen
def cut (m : ℕ) : Spots p.Party (Fin 1) (Cut (words h) m) := (tower.low.spots (few h)).map (down (words h) m)
def atQ : Spots p.Party (Fin (p.T - p.f + 1)) Fq := primeSpots Common.q p.N _ (by rw [show Common.q = 8380417 from rfl]; omega)
def atL : Spots p.Party (Fin 1) (GaloisField prime 6) :=
  (primeSpots prime p.N 1 (by rw [show prime = 506115506930881 by norm_num]; omega)).map (algebraMap _ _)
theorem zeroQ : (atQ h).slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod Common.q))
theorem zeroL : (atL h).slots.a 0 = 0 :=
  (congrArg (algebraMap (ZMod prime) _) ((congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod prime)))).trans (map_zero _)
theorem zeroK : ((few h).map embed).slots.a 0 = 0 := (congrArg embed (exists_few h).choose_spec).trans (map_zero _)
@[reducible] def rings : Wire.Rings p where
  K := Big
  L := GaloisField prime 6
  R₁ := Cut (words h) 17
  R₂ := Cut (words h) 16
  Slot := Fin 1
  slots := ⟨0⟩
  ptsK := ((few h).map embed).points
  ptsL := (atL h).points
  ptsQ := (atQ h).points
  pts₁ := (cut h 17).points
  pts₂ := (cut h 16).points
  slotK := ((few h).map embed).slots.a
  slot₁ := (cut h 17).slots.a
  slot₂ := (cut h 16).slots.a
  lanes := ⟨fun t => (atQ h).slots.a t.succ, fun _ _ e => (atQ h).slots.apart _ _ ((Fin.succ_injective _).ne e)⟩
  up₁ := upCut _ 17
  pr₁ := prCut _ (by norm_num)
  up₂ := upCut _ 16
  pr₂ := prCut _ (by norm_num)
  up := algebraMap _ _
  pr := first prime 6
  enc := enc
theorem apart : ((rings h).ptsK.Slot 0 ∧ (rings h).ptsL.Slot 0 ∧ (rings h).ptsQ.Slot 0) ∧ (∀ s, (rings h).ptsK.Slot ((rings h).slotK s)) ∧
    ∀ s, (rings h).ptsQ.Slot ((rings h).lanes.x s) :=
  ⟨⟨zeroK h ▸ ((few h).map embed).slots.slot 0, zeroL h ▸ (atL h).slots.slot 0, zeroQ h ▸ (atQ h).slots.slot 0⟩, ((few h).map embed).slots.slot,
    fun t => (atQ h).slots.slot t.succ⟩
theorem rings_ok (many : 2 * p.f + 1 ≤ p.T) : (rings h).Ok (bits 256) :=
  ⟨many, (apart h).1, fun t => ⟨((few h).map embed).slots.slot t, (cut h 17).slots.slot t, (cut h 16).slots.slot t⟩, (apart h).2.2,
    ⟨prCut_linear (words h) (m := 17) (by norm_num), prCut_one (words h) (m := 17) (by norm_num), prCut_linear (words h) (m := 16) (by norm_num),
      prCut_one (words h) (m := 16) (by norm_num)⟩, first_up prime 6, enc.injective, inv_card cardK.ge, inv_card (cardL ▸ by norm_num)⟩
@[reducible] def frame : Frame p where
  wide := counted.wide
  narrow := counted.narrow
  kit := counted.kit
  most := 512
  R := rings h
  slots := inferInstanceAs (Fintype (Fin 1))
  nonceSlot _ := 0
  kitSlot _ := 0
  apart := apart h
  back := first_up prime 6
  node := (exists_nodes Big nodes).choose
  nodes := (exists_nodes Big nodes).choose_spec.1
  E := Small
  ptsE := (few h).points
  slotE := (few h).slots.a
  isSlotE := (few h).slots.slot
  prE := first 2 8
  oneE := by simpa using first_up 2 8 1
  embE := embed
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  words := words h
  down₁ := down _ 17
  down₂ := down _ 16
  Bundle := Empty
  carrier := nofun
  family := ∅
  top := 0
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Str := ℕ
  A := Unit
  B := Unit

/-- The data of a whole set-up: `N`, `f`, its lines, the corrupt ones among them and `C⁺`. -/
abbrev Data := ℕ × ℕ × Finset ℕ × Finset ℕ × Finset ℕ
def Data.Ok (d : Data) : Prop := d.1 = 3 * d.2.1 + 1 ∧ 1 ≤ d.2.1 ∧ d.1 ≤ 25 ∧ d.2.2.1 ⊆ Icc 1 d.1 ∧ 2 * d.2.1 + 1 ≤ #d.2.2.1 ∧ d.2.2.2.1 ⊆ d.2.2.2.2 ∧
  d.2.2.2.2 ⊆ Icc 1 d.1 ∧ #d.2.2.2.2 = d.2.1
/-- Batches of up to 512 items, the most kits that specs/frazil.md admits in a request, digests of 64 bytes, MACs of 32 and residue fields of `2^256` elements. -/
structure Sizes {p : Profile} (F : Frame p) : Prop where
  most : F.most = 512
  hash : Fintype.card F.Dg = 2 ^ 512 ∧ Fintype.card F.Mac = 2 ^ 256
  fields : Fintype.card F.R.K = 2 ^ 256 ∧ residues F.words.check.Λ = 2 ^ 256 ∧ Fintype.card F.R.L = prime ^ 6 ∧ residues F.small.check.Λ = 2 ^ 256
  strings : Nonempty (F.Str ≃ ℕ)
theorem frame_sized (a b : ℕ) : Sizes (resize (frame h) a b) := by
  refine ⟨rfl, ⟨Nat.card_eq_fintype_card.symm.trans ?_, Nat.card_eq_fintype_card.symm.trans ?_⟩,
    ⟨cardK, tower.high.residues_eq.trans card_big, cardL, tower.high.residues_eq.trans card_big⟩, ⟨.refl _⟩⟩
  · change Nat.card (Fin 512 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · change Nat.card (Fin 256 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
/-- The team fits the set-up, each message has a string that reads as it, and the sizes are those of proofs/frazil.md and of its engine. -/
def Fits (t : Team) (d : Data) : Prop :=
  (Joined t.X (2 ^ 256) (bits 256) ∧ t.p.rank = Moulin.ranked ∧ t.p.N = d.1 ∧ t.p.f = d.2.1 ∧ t.F.family = ∅ ∧ t.F.most ≤ 512 ∧
    (∀ j ∈ t.p.preparers, j.val + 1 ∈ d.2.2.1) ∧ (∀ j, j ∈ t.C ↔ j.val + 1 ∈ d.2.2.2.1) ∧ t.lines t.C' = d.2.2.2.2) ∧
  (∀ P r m, ∃ s, t.X.read P r s = some m) ∧ Sizes t.F ∧ t.p.N ≤ 25 ∧ t.p.T = 2 * t.p.f + 1
theorem exists_team (d : Data) (ok : d.Ok) : ∃ t : Team, Fits t d := by
  obtain ⟨N, f, L, B, P⟩ := d
  obtain ⟨eN, f1, h25, sub, hL, BP, PN, cP⟩ := ok
  dsimp only at *
  let p := profile N f (N.choose f) L
  have h : p.N ≤ 25 ∧ p.T ≤ 25 := ⟨h25, by change 2 * f + 1 ≤ 25; omega⟩
  obtain ⟨a, b, room⟩ : ∃ a b, Roomy (resize (frame h) a b) := ⟨_, _, roomy_resize _⟩
  let F := resize (frame h) a b
  let C' : Sets p.Party p.f := ⟨parties N P, (card_parties PN).trans cP⟩
  have many : 2 * p.f + 1 ≤ #p.preparers := hL.trans (card_parties sub).ge
  have panel {m} : parties N (least m L) ⊆ parties N L := fun j hj => mem_filter.2 ⟨mem_univ _, least_subset _ _ (mem_filter.1 hj).2⟩
  have okF : F.Ok := ⟨counted.ok, many, Nat.sub_add_cancel (Nat.choose_pos (by omega)), fun _ => ⟨fun _ => panel, fun _ => panel⟩,
    ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩, ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩, enc.bijective⟩
  have : Finite (F.setting (parties N B) C').Msg := inferInstance
  obtain ⟨r, hr⟩ : ∃ r : ℕ → Option (F.setting (parties N B) C').Msg, Surjective r := exists_surjective_nat _
  obtain ⟨layout, okX⟩ := layouts_exist many room (parties N B) C' fun _ _ s => r s
  have k := tower.high.residues_eq.trans card_big
  refine ⟨⟨p, F, parties N B, C', layout, fun _ _ s => r s⟩, ⟨⟨profile_ok f1 eN.le h25 sub hL le_rfl, rings_ok h le_rfl, okF, okX,
    ⟨f1, fun j hj => mem_filter.2 ⟨mem_univ _, BP (mem_filter.1 hj).2⟩⟩, Nat.one_le_two_pow, cardK.ge, k.ge, k.ge⟩, rfl, rfl, rfl, rfl, le_rfl,
    fun j hj => (mem_filter.1 hj).2, fun j => mem_filter.trans (and_iff_right (mem_univ _)), ?_⟩, fun _ _ m => hr (some m), frame_sized h a b, h25, rfl⟩
  ext i
  refine mem_image.trans ⟨by rintro ⟨j, a, rfl⟩; exact (mem_filter.1 a).2, fun a => ?_⟩
  have := mem_Icc.1 (PN a)
  exact ⟨⟨i - 1, by change _ < N; omega⟩, mem_filter.2 ⟨mem_univ _, by rwa [Nat.sub_add_cancel this.1]⟩, Nat.sub_add_cancel this.1⟩

end KeyMoves.Witness.Engine
