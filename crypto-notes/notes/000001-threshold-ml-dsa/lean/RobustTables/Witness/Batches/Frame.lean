import MoulinTables.Witness.Engine.Sizes

/-! # Rings and a frame for each number of holders up to 200

Bits have points in the field with 256 elements, and values modulo powers of 2 in a Galois ring of degree 8 modulo `2^22`. Both checks run in degree 256. There are
`f + 1` slots, and each set of `f + 2` holders has a key for covers. -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding Rules
open MoulinTables.Run.Witness (Cut down two_pow upCut prCut prCut_linear prCut_one tower cardK enc cardL Gates nodes Sized resize repack Roomy rows products)
open MoulinCores (bits)
open MoulinCores.Run (Words)
open MoulinCores.Run.Witness (Packer)
open MoulinCores.Run.Witness.Nine (Small Big card_small card_big embed fifteen)
open MoulinCores.Wire.Witness (first first_up)
open MoulinTables.Wire.Witness (inv_card AsInText)

/-- The numbers of holders and signers are small enough. -/
class Few (p : Profile) : Prop where (holders : p.N + p.f ≤ 200) (signers : 2 * p.f + 1 ≤ p.T ∧ p.T ≤ 200)
variable (p : Profile) [few : Few p]

theorem exists_small : ∃ s : Spots p.Party (Fin (p.f + 1)) Small, s.x (.inr 0) = 0 :=
  exists_spots Small (by have := few.holders; rw [card_small]; simp; omega) 0
/-- Points and slots of bits. The first slot is 0. -/
def small : Spots p.Party (Fin (p.f + 1)) Small := (exists_small p).choose
@[reducible] def words : Words p.Party (Fin (p.f + 1)) 21 := tower.words (small p) fifteen
/-- The points of this ring, modulo `2^m`. -/
def cut (m : ℕ) : Spots p.Party (Fin (p.f + 1)) (Cut (words p) m) := (tower.low.spots (small p)).map (down (words p) m)
/-- Modulo `q` and `P` holder `j` stands at `j + 1`, and lane `s` at `-(s + 1)`. -/
def spotsQ : Spots p.Party (Fin (p.T - p.f + 1)) Fq :=
  primeSpots Common.q p.N _ (by have := few.holders; have := few.signers; rw [show Common.q = 8380417 from rfl]; omega)
def spotsL : Spots p.Party (Fin 1) (GaloisField prime 6) :=
  (primeSpots prime p.N 1 (by have := few.holders; rw [show prime = 506115506930881 by norm_num]; omega)).map (algebraMap _ _)
theorem zeroQ : (spotsQ p).slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod Common.q))
theorem zeroL : (spotsL p).slots.a 0 = 0 :=
  (congrArg (algebraMap (ZMod prime) _) ((congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod prime)))).trans (map_zero _)
theorem zeroK : ((small p).map embed).slots.a 0 = 0 := (congrArg embed (exists_small p).choose_spec).trans (map_zero _)
@[reducible] def rings : Wire.Rings p where
  K := Big
  L := GaloisField prime 6
  R₁ := Cut (words p) 17
  R₂ := Cut (words p) 16
  Slot := Fin (p.f + 1)
  slots := ⟨0⟩
  ptsK := ((small p).map embed).points
  ptsL := (spotsL p).points
  ptsQ := (spotsQ p).points
  pts₁ := (cut p 17).points
  pts₂ := (cut p 16).points
  slotK := ((small p).map embed).slots.a
  slot₁ := (cut p 17).slots.a
  slot₂ := (cut p 16).slots.a
  lanes := ⟨fun t => (spotsQ p).slots.a t.succ, fun _ _ h => (spotsQ p).slots.apart _ _ ((Fin.succ_injective _).ne h)⟩
  up₁ := upCut _ 17
  pr₁ := prCut _ (by norm_num)
  up₂ := upCut _ 16
  pr₂ := prCut _ (by norm_num)
  up := algebraMap _ _
  pr := first prime 6
  enc := enc
theorem rings_ok : (rings p).Ok (bits 256) :=
  ⟨few.signers.1, ⟨zeroK p ▸ ((small p).map embed).slots.slot 0, zeroL p ▸ (spotsL p).slots.slot 0, zeroQ p ▸ (spotsQ p).slots.slot 0⟩,
    fun t => ⟨((small p).map embed).slots.slot t, (cut p 17).slots.slot t, (cut p 16).slots.slot t⟩, fun t => (spotsQ p).slots.slot t.succ,
    ⟨prCut_linear (words p) (m := 17) (by norm_num), prCut_one (words p) (m := 17) (by norm_num), prCut_linear (words p) (m := 16) (by norm_num),
      prCut_one (words p) (m := 16) (by norm_num)⟩, first_up prime 6, enc.injective, inv_card cardK.ge, inv_card (cardL ▸ by norm_num)⟩
theorem rings_text : AsInText (rings p) 256 (p.f + 1) := by
  have z (m) : (cut p m).slots.a 0 = 0 :=
    (congrArg (down (words p) m) ((congrArg tower.low.lift (exists_small p).choose_spec).trans (sub_self _))).trans (map_zero _)
  refine ⟨⟨cardK, cardL⟩, ⟨by simp, fun a b h => ⟨((small p).map embed).slots.apart a b h, (cut p 17).slots.apart a b h, (cut p 16).slots.apart a b h⟩⟩,
    ⟨zeroK p, z 17, z 16⟩, fun t h => ?_, iff_of_true enc.surjective rfl⟩
  exact ((spotsQ p).slots.apart t.succ 0 t.succ_ne_zero).ne_zero (by rw [zeroQ, sub_zero]; exact h)

/-- The frame, with 13 levels and 5,900 weights a side, before bundles are named. -/
@[reducible] def frame (g : Gates) : Frame p where
  wide := g.wide
  narrow := g.narrow
  kit := g.kit
  most := 128
  R := rings p
  slots := inferInstanceAs (Fintype (Fin (p.f + 1)))
  nonceSlot a := Fin.ofNat (p.f + 1) a
  kitSlot a := Fin.ofNat (p.f + 1) a
  apart := ⟨(rings_ok p).zero, fun s => ((rings_ok p).slots s).1, (rings_ok p).lanes⟩
  back := (rings_ok p).back
  node := (exists_nodes Big nodes).choose
  nodes := (exists_nodes Big nodes).choose_spec.1
  E := Small
  ptsE := (small p).points
  slotE := (small p).slots.a
  isSlotE := (small p).slots.slot
  prE := first 2 8
  oneE := by simpa using first_up 2 8 1
  embE := embed
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  words := words p
  down₁ := down _ 17
  down₂ := down _ 16
  Bundle := Empty
  carrier := nofun
  family := powersetCard (p.f + 2) univ
  top := 13
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Str := ℕ
  A := Fin 5900
  B := Fin 5900

variable (g : Gates)
/-- Eight bits share a slot, along a basis of the field. -/
theorem bits_packs : ∃ P : Packer (frame p g).bits 8, P.Reads := by
  let θ := Module.finBasisOfFinrankEq (ZMod 2) Small (GaloisField.finrank 2 (by norm_num))
  refine ⟨⟨⟨Small, (small p).points, (small p).slots⟩, fun c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) ?_ (θ c),
    fun c => (θ.coord c).toAddMonoidHom⟩, fun c c' v => ?_⟩
  · rintro _ ⟨v, rfl⟩ h
    rw [show v = 0 from ((frame p g).bits.pr_up v).symm.trans h, map_zero]
    rfl
  · change θ.repr (θ c' * ZMod.castHom (dvd_refl 2) Small v) c = _
    rw [show ZMod.castHom (dvd_refl 2) Small = algebraMap (ZMod 2) Small from Subsingleton.elim _ _, mul_comm, ← Algebra.smul_def, map_smul,
      θ.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases z : c = c'
    · simp [z]
    · simp [z, Ne.symm z]
/-- The ways into bundles. Only bits and values modulo powers of 2 have places. -/
def packer : ∀ s, Packer ((frame p g).kind s) 8
  | .bit => (bits_packs p g).choose
  | .ring m => (tower.packs (small p) fifteen card_small m).choose
  | .zero | .lane _ | .wide | .key | .toss | .guard => ⟨⟨Small, (small p).points, (small p).slots⟩, fun _ => default, 0⟩
theorem packer_reads : (packer p g .bit).Reads ∧ ∀ m, (packer p g (.ring m)).Reads :=
  ⟨(bits_packs p g).choose_spec, fun m => (tower.packs (small p) fifteen card_small m).choose_spec⟩
variable (n : ℕ)
/-- The frame with `n` names for rounds and for numbers of bundles. -/
abbrev sized := repack (frame p g) (packer p g) n
theorem sized_ok (many : 2 * p.f + 1 ≤ #p.preparers) (seeds : p.seeds + 1 = p.N.choose p.f)
    (panels : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers) : (sized p g n).Ok where
  circuits := g.ok
  preparers := many
  seeds := seeds
  panels := panels
  down₁ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
  down₂ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
  coin := enc.bijective
theorem sized_sizes : Sized (sized p g n) := by
  refine ⟨rfl, ⟨Nat.card_eq_fintype_card.symm.trans ?_, Nat.card_eq_fintype_card.symm.trans ?_⟩,
    ⟨cardK, tower.high.residues_eq.trans card_big, cardL, tower.high.residues_eq.trans card_big⟩, ⟨.refl _⟩⟩
  · change Nat.card (Fin 512 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · change Nat.card (Fin 256 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
/-- Preparers that are `3f + 1` or more are enough for all slots. -/
theorem spare {C C'} (P : ((sized p g n).setting C C').Program) (h : 3 * p.f + 1 ≤ #P.preparers) : P.Spare := by
  have κ : Fintype.card ((sized p g n).setting C C').σ = p.f + 1 := Fintype.card_fin _
  refine ⟨by rw [κ]; change 2 * p.f + _ ≤ _; omega, κ.le, fun B hB => (mem_powersetCard.1 hB).2.trans (by rw [κ]), fun A _ hA => ?_⟩
  obtain ⟨O, o₁, o₂⟩ := exists_subset_card_eq (s := A) (n := p.f + 1) (by change _ ≤ _ + p.f at hA; omega)
  exact ⟨O, o₁, o₂.trans κ.symm, fun j _ hj => mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem hj, o₂]⟩⟩

omit few in
/-- With counted circuits, batches of 128 and at most 25 holders, 13 levels and 5,900 weights a side are enough. -/
theorem roomy (F : Frame p) (hN : p.N ≤ 25) (m : F.most = 128) (c : F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted)
    (top : F.top = 13) (hA : Fintype.card F.A = 5900) (hB : Fintype.card F.B = 5900) : Roomy F ∧ F.depth ≤ 72 := by
  obtain ⟨⟨-, ⟨w1, w2, w3⟩, w4⟩, ⟨-, ⟨n1, n2, n3⟩, n4⟩, -, ⟨t1, t2, t3⟩, t4, -, ⟨c1, c2, c3⟩, -⟩ := c
  have r : rows F ≤ 34000000 := by
    simp only [rows, MoulinTables.Run.Witness.Tag, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, m]
    omega
  have s : products F ≤ 3456 := by
    have a1 : (univ.sup fun x => (F.wide.gates.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (w3 x).1
    have a2 : (univ.sup fun x => (F.narrow.gates.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (n3 x).1
    have a3 : (univ.sup fun x => (F.kit.toss.form x).prods.length) ≤ 128 := Finset.sup_le fun x _ => (t3 x).1
    have a4 : (univ.sup fun x => (F.kit.cells.form x).prods.length) ≤ 128 := Finset.sup_le fun x _ => (c3 x).1
    have a5 : (univ.sup fun x => (F.wide.out x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (w4 x).1
    have a6 : (univ.sup fun x => (F.narrow.out x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (n4 x).1
    have a7 : (univ.sup fun x => (F.kit.low x).prods.length) ≤ 128 := Finset.sup_le fun x _ => (t4 x).1
    unfold products; omega
  refine ⟨⟨by rw [hA, hB]; omega, ?_⟩, by unfold Frame.depth; omega⟩
  rw [top]
  calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul r s
    _ < 8 ^ 13 := by norm_num

end RobustTables.Batch.Witness
