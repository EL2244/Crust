import MoulinCores.Witness.Engine.Row
import MoulinCores.Witness.Engine.Packing
import SeedEngine.Witness.Covers

/-! # The row 17 of 25 beside 8 on nine slots

Bits have points in the field with 256 elements, and values modulo powers of 2 in Galois rings of degree 8. All binary checks run in degree 256. All
25 holders prepare, and each kept or open place is packed, eight to a slot and 72 to a bundle. -/
noncomputable section
namespace MoulinCores.Run.Witness
namespace Nine
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness Wire.Witness

abbrev Small := GaloisField 2 8
abbrev Big := GaloisField 2 256
theorem card_small : Nat.card Small = 2 ^ 8 := GaloisField.card 2 8 (by norm_num)
theorem card_big : Nat.card Big = 2 ^ 256 := GaloisField.card 2 256 (by norm_num)
theorem exists_small : ∃ s : Spots (Fin 25) (Fin 9) Small, s.x (.inr 0) = 0 := exists_spots Small (by rw [card_small]; simp) 0
/-- Points and slots of bits. The first slot is 0. -/
def small : Spots (Fin 25) (Fin 9) Small := exists_small.choose
/-- Holder `j` stands at `j + 1` and slot `s` at `-s`, modulo a prime. -/
def counted (r : ℕ) [Fact r.Prime] (h : 34 ≤ r) : Spots (Fin 25) (Fin 9) (ZMod r) := primeSpots r 25 9 h
def embed : Small →+* Big := (exists_embedding 2 8 256 (by norm_num)).some
theorem pow_le {m : ℕ} (h : m ≤ 256) : 2 ^ m ≤ 2 ^ 256 := Nat.pow_le_pow_right two_pos h
theorem fifteen : 15 ≤ Nat.card Big := le_trans (by norm_num) ((pow_le (m := 4) (by norm_num)).trans card_big.ge)
def tower (n : ℕ) : Tower n Small Big := (exists_tower embed n).some

/-- The frame, before bundles, levels and pairs are sized. It has the circuits, roles and names of the row on one slot. -/
@[reducible] def frame : Frame seventeen := { Witness.frame with
  wait := Bool.toNat
  Position := Fin 9
  positions := inferInstance
  firstPosition := inferInstance
  groupSlot a g := .ofNat 9 (a + g)
  nonceSlot a := .ofNat 9 a
  kitSlot a := .ofNat 9 a
  carrier := nofun
  family := (wideCover ∅).family
  E := Small
  ringE := inferInstance
  charE := inferInstance
  ptsE := small.points
  slotE := small.slots.a
  isSlotE := small.slots.slot
  prE := first 2 8
  oneE := by simpa using first_up 2 8 1
  K := checkOf (small.map embed) (fifteen.trans (card_big.trans (residues_galoisField 2 256).symm).le)
  F := checkOf ((counted Common.q (by norm_num)).map (algebraMap _ (GaloisField Common.q 11))) (by rw [residues_galoisField]; norm_num)
  embE := embed
  prK := first 2 256
  proper := inferInstanceAs (Nontrivial Big)
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  ptsQ := (counted Common.q (by norm_num)).points
  slotQ := (counted Common.q (by norm_num)).slots.a
  isSlotQ := (counted Common.q (by norm_num)).slots.slot
  embQ := algebraMap _ _
  prF := first Common.q 11
  ptsP := (counted prime (by norm_num)).points
  slotP := (counted prime (by norm_num)).slots.a
  isSlotP := (counted prime (by norm_num)).slots.slot
  ptsL := ((counted prime (by norm_num)).map (algebraMap _ _)).points
  slotL := ((counted prime (by norm_num)).map (algebraMap _ _)).slots.a
  short := (tower 16).words small fifteen
  long := (tower 40).words small fifteen
  Weights := (Place × Fin 4 → Big) × (Place → GaloisField Common.q 11)
  weights := inferInstance
  weights' := inferInstance
  weighTop := (·.1)
  weighLow := (·.2)
  keyLow := 0
  keyTop := 0
  sumLow := 0
  sumTop := 0
  pointsQ := ⟨fun _ => rfl, fun _ => rfl⟩
  θ t := basisQ (t.castLE (by decide : 9 ≤ 11))
  w := (exists_generator 256).choose
  star := units 256
  starPos := inferInstance }

/-- Eight bits share a slot, along a basis of the field. -/
theorem bits_packs : ∃ P : Packer frame.bits 8, P.Reads := by
  let θ := Module.finBasisOfFinrankEq (ZMod 2) Small (GaloisField.finrank 2 (by norm_num))
  refine ⟨⟨⟨Small, small.points, small.slots⟩, fun c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) ?_ (θ c),
    fun c => (θ.coord c).toAddMonoidHom⟩, fun c c' v => ?_⟩
  · rintro _ ⟨v, rfl⟩ h
    rw [show v = 0 from (frame.bits.pr_up v).symm.trans h, map_zero]
    rfl
  · change θ.repr (θ c' * ZMod.castHom (dvd_refl 2) Small v) c = _
    rw [show ZMod.castHom (dvd_refl 2) Small = algebraMap (ZMod 2) Small from Subsingleton.elim _ _, mul_comm, ← Algebra.smul_def, map_smul,
      θ.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases z : c = c'
    · simp [z]
    · simp [z, Ne.symm z]
variable (t a n : ℕ)
/-- The ways into bundles. Residues are not packed. -/
def packer : ∀ s, Packer ((resize frame t a).kind s) 8
  | .bit => bits_packs.choose
  | .short m => ((tower 16).packs small fifteen card_small m).choose
  | .long m => ((tower 40).packs small fifteen card_small m).choose
  | .residue | .terms | .wide | .low | .high => ⟨⟨Small, small.points, small.slots⟩, fun _ => default, 0⟩
theorem packer_reads : ∀ s, s ≠ .terms → s ≠ .residue → s ≠ .wide → s ≠ .low → s ≠ .high → (packer t a s).Reads
  | .bit, _, _, _, _, _ => bits_packs.choose_spec
  | .short m, _, _, _, _, _ => ((tower 16).packs small fifteen card_small m).choose_spec
  | .long m, _, _, _, _, _ => ((tower 40).packs small fifteen card_small m).choose_spec
  | .terms, h, _, _, _, _ | .residue, _, h, _, _, _ | .wide, _, _, h, _, _ | .low, _, _, _, h, _ | .high, _, _, _, _, h => (h rfl).elim
/-- The frame with its sizes. -/
abbrev sized := repack (resize frame t a) (packer t a) n

theorem frame_ok : (sized t a n).Ok :=
  have h := Witness.frame_ok t a
  { engine := h.engine, circuits := h.circuits, coins := h.coins, lift := h.lift, roles := h.roles, holders := h.holders
    points := ⟨fun _ => rfl, fun _ => rfl⟩, slots := ⟨fun _ => rfl, fun _ => rfl⟩, sizes := h.sizes }
instance (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f) : ((sized t a n).setting C C').Chosen := ⟨C'⟩
theorem setting_ok {C : Finset seventeen.Party} {C' : Sets seventeen.Party seventeen.f} (h : C ⊆ C'.1) : ((sized t a n).setting C C').Ok where
  one := (by norm_num : 1 ≤ 8)
  within := h
  field := Field.toIsField Big
  char := inferInstanceAs (CharP Big 2)
  order := (exists_generator 256).choose_spec
  pointE _ := rfl
  slotE _ := rfl
  pointQ _ _ := rfl
  slotQ _ _ := rfl
  sizes _ := Proof.largeFits _
  free := (Witness.setting_ok t a h).free
theorem rings_ok : (sized t a n).rings.Ok (bits 252) := by
  have big := large_field 2 256 (Nat.pow_le_pow_right two_pos (by norm_num))
  have back (d : ZMod 2) : first 2 256 (d.val : Big) = d := by
    rw [← map_natCast (algebraMap (ZMod 2) Big), ZMod.natCast_zmod_val, first_up]
  exact {
    majority := (by norm_num : 2 * 8 + 1 ≤ 17)
    keepers := (Witness.rings_ok t a).keepers
    slots := fun
      | .top | .pass => frame.K.isSlot | .low => frame.F.isSlot
      | .mask => ((counted prime (by norm_num)).map (algebraMap _ (GaloisField prime 6))).slots.slot
    split := (Witness.rings_ok t a).split
    back := ⟨back, first_up Common.q 11, first_up prime 6⟩
    large := fun
      | .top | .pass => big | .low => large_field Common.q 11 (by norm_num) | .mask => large_field prime 6 (by norm_num)
    one := fun | .top | .low | .mask | .pass => one_ne_zero
    top := fun (d d' : Place × Fin 4 → ZMod 2) ne => by
      obtain ⟨e, he⟩ : ∃ e, d e ≠ d' e := by by_contra! z; exact ne (funext z)
      have z : ((d e).val : Big) - (d' e).val ≠ 0 := sub_ne_zero.2 fun x => he (by rw [← back (d e), x, back])
      have := big.beside (B := Place → GaloisField Common.q 11) (δ := fun e => ((d e).val : Big) - (d' e).val) (e := e) z
      exact this
    low := fun δ ne => by
      obtain ⟨i, hi⟩ : ∃ i, δ i ≠ 0 := by by_contra! z; exact ne (funext z)
      have := behind (B := Place × Fin 4 → Big) (large_field Common.q 11 (by norm_num))
        (δ := fun i => algebraMap Fq (GaloisField Common.q 11) (δ i)) (e := i) ((map_ne_zero _).2 hi)
      exact this }
theorem sizes (C C') : ((sized t a n).setting C C').Sized 256 ∧ ∀ b, residues (((sized t a n).setting C C').more b).Λ = 2 ^ 256 := by
  refine ⟨⟨residues_galoisField 2 256, ⟨(), ⟨rfl, residues_galoisField Common.q 11⟩, fun _ => rfl⟩, rfl, (Witness.sized t a C C').1.digest,
    (Witness.sized t a C C').1.mac⟩, fun b => ?_⟩
  cases b
  exacts [(tower 16).high.residues_eq.trans card_big, (tower 40).high.residues_eq.trans card_big]
/-- The 25 preparers are enough for nine slots, and each set of 17 or more holds an anchor. -/
theorem spare {C C'} (P : ((sized t a n).setting C C').Program) (h : P.preparers = univ) : P.Spare := by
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
theorem roomy {t a : ℕ} (h : Roomy (resize frame t a)) : Roomy (sized t a n) := by
  have c : Nat.card (sized t a n).Spot = Nat.card (resize frame t a).Spot :=
    (Nat.card_congr (proxy_equiv% (sized t a n).Spot).symm).trans (Nat.card_congr (proxy_equiv% (resize frame t a).Spot))
  have r : rows (sized t a n) = rows (resize frame t a) := by simp only [rows, ← Nat.card_eq_fintype_card, c]
  exact ⟨h.layers, r.le.trans h.pairs, (congrArg (· * products (resize frame t a)) r).trans_lt h.levels⟩
end Nine
open Common Finset Function SeedEngine SeedEngine.Setting SeedEngine.Witness Frame Nine

/-- **The premises of the joined claims hold together on nine slots,** on the row 17 of 25 beside 8 with batches of up to 128, at the sizes of the engine's
figures for degree 256. The terms leave in round 2 if a block is new and in round 1 if none is. Groups, nonces and kits use all slots. Each kept or open place is packed, and its value reads back from the element of its slot. -/
theorem joined_nine : ∃ F : Frame seventeen, F.most = 128 ∧ (F.wait true = 1 ∧ F.wait false = 0 ∧ F.tagged = false) ∧ Fintype.card F.Position = 9 ∧ F.rings.Ok (bits 252) ∧ Nonempty (F.Str ≃ ℕ) ∧
    (∀ s, (∀ g, ∃ a < F.most, F.groupSlot a g = s) ∧ (∃ a < F.most, F.nonceSlot a = s) ∧ ∃ a < F.most, F.kitSlot a = s) ∧
    ∀ (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f), C ⊆ C'.1 → (F.setting C C').Sized 256 ∧
      (∀ b, residues ((F.setting C C').more b).Λ = 2 ^ 256) ∧ ∀ read, ∃ layout,
        Joined (F := F) (C := C) (C' := C') ⟨layout, read⟩ (Common.q ^ 11) ∧ ∀ o : F.Order, let P := o.program' (layout o)
          (∀ x, P.Checked x → (P.bundle x).isSome) ∧ (∀ a i, o.Has .nonces a → P.Checked (.sign a i)) ∧
          ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V, ∀ x b, P.bundle x = some b →
            ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize Nine.frame t a) := ⟨_, _, roomy_resize Nine.frame (by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20)⟩
  let F := resize Nine.frame t a
  let n := Fintype.card F.Spot + (F.core.make.depth + F.core.carry.depth + F.nonce.gates.depth + F.kit.toss.depth + F.kit.add.depth + 3) + 1
  have small : Common.q ^ 11 ≤ 2 ^ 256 := le_trans (by norm_num) (Nine.pow_le (m := 253) (by norm_num))
  have hit (s : Fin 9) : ∃ a < 128, Fin.ofNat 9 a = s := ⟨s, by omega, Fin.ext (Nat.mod_eq_of_lt s.2)⟩
  refine ⟨Nine.sized t a n, rfl, ⟨rfl, rfl, rfl⟩, Fintype.card_fin 9, Nine.rings_ok _ _ _, ⟨.refl _⟩, fun (s : Fin 9) => ⟨fun g => ?_, hit s, hit s⟩,
    fun C C' h => ⟨(sizes _ _ _ C C').1, (sizes _ _ _ C C').2, fun read => ?_⟩⟩
  · exact ⟨(s.val + 8 * g.val) % 9, by show _ < 128; omega, Fin.ext (by show ((s.val + 8 * g.val) % 9 + g.val) % 9 = s.val; omega)⟩
  obtain ⟨e⟩ := exists_pairs (roomy n room) C C'
  refine ⟨fun o => packed e (bundles e o) o, ⟨seventeen_ok, Nine.frame_ok _ _ _, Nine.setting_ok _ _ _ h,
    packed_ok e (Nine.frame_ok _ _ _) (roomy n room) (bundles e) read fun o x b hx => ⟨spare _ _ _ _ rfl, (bundle_spec hx).1, round_bundle hx⟩,
    by norm_num, fun c => ?_⟩, fun o => ⟨fun x hx => all_packed (F := F) ⟨(Nine.frame_ok t a n).engine, (Nine.frame_ok t a n).circuits,
      (Nine.frame_ok t a n).coins, (Nine.frame_ok t a n).lift, (Nine.frame_ok t a n).roles, (Nine.frame_ok t a n).holders, (Nine.frame_ok t a n).points,
      (Nine.frame_ok t a n).slots, (Nine.frame_ok t a n).sizes, nofun⟩ (by omega) (by omega) Bool.toNat_le hx,
      fun a i ha => .inr ⟨_, _, _, if_pos ha⟩, reads_back (packer_reads t a)⟩⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small (sizes _ _ _ C C').1.two.symm
  · exact (residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small ((sizes _ _ _ C C').2 b).symm

end MoulinCores.Run.Witness
