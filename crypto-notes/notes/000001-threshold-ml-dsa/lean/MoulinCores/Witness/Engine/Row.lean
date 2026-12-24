import SeedEngine.Proof.Moduli
import MoulinCores.Witness.Engine.Layouts
import MoulinCores.Witness.Engine.Words
import MoulinCores.Witness.Engine
import MoulinCores.Witness.Wire.Rings
import MoulinCores.Proof.Engine.LateFits
import MoulinCores.Proof.Engine.Counted
import MoulinCores.Proof.Engine.NonceKitCircuits
import SeedEngine.Statement.Figures

/-! # The premises of the joined claims are met on the row 17 of 25 beside 8

All 25 holders prepare, 21 of them deal in turn, and nine signers hold dithers. The frame of the proofs has one slot, at 0. Bits have points in the field with 32 elements, all binary checks run in
degree 260, residues are checked in the fields with `q^11` and `P^6` elements, and a batch has up to 128 entries. -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness

/-- **Circuits that meet the premises exist.** -/
theorem circuitsExist : CircuitsExist := ⟨nonceCircuit_exists, kitCircuit_exists, coreCircuit_exists⟩

namespace Witness
open Wire.Witness
/-- The row, with the engine's rule for the lift, on six lines and 21 dealers. The specification has five lines on 20 dealers. -/
abbrev seventeen : Profile := ontoLate eight inRuns
theorem seventeen_ok : seventeen.Ok := lateFits _ _ engines_ok.2 inRuns_ok
abbrev Small := GaloisField 2 5
abbrev Big := GaloisField 2 260
/-- Holder `j` stands at `j + 1` modulo a prime, and the one slot at 0. -/
def counted (r : ℕ) [Fact r.Prime] (h : 26 ≤ r) : Spots (Fin 25) (Fin 1) (ZMod r) := primeSpots r 25 1 h
theorem exists_small : ∃ s : Spots (Fin 25) (Fin 1) Small, s.x (.inr 0) = 0 :=
  exists_spots Small (by rw [GaloisField.card 2 5 (by norm_num)]; simp) 0
/-- The number of units of a field of characteristic 2, and an element of this order. -/
def units (l : ℕ) : ℕ := 2 ^ l - 1
theorem exists_generator (l : ℕ) [NeZero l] : ∃ w : GaloisField 2 l, orderOf w = units l := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 l)ˣ)
  rw [Nat.card_units, GaloisField.card 2 l (NeZero.ne l), ← orderOf_units] at hg
  exact ⟨_, hg⟩
instance (l : ℕ) [NeZero l] : NeZero (units l) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (NeZero.ne l))⟩
def embed : Small →+* Big := (exists_embedding 2 5 260 (by norm_num)).some
theorem card_big : Nat.card Big = 2 ^ 260 := GaloisField.card 2 260 (by norm_num)
theorem pow_le {m : ℕ} (h : m ≤ 260) : 2 ^ m ≤ 2 ^ 260 := Nat.pow_le_pow_right two_pos h
theorem fifteen : 15 ≤ Nat.card Big := le_trans (by norm_num) ((pow_le (m := 4) (by norm_num)).trans card_big.ge)
def words (n : ℕ) : Words (Fin 25) (Fin 1) n := (exists_words exists_small.choose embed fifteen n).choose
theorem words_residues (n : ℕ) : residues (words n).check.Λ = 2 ^ 260 :=
  (exists_words exists_small.choose embed fifteen n).choose_spec.1.trans card_big
def basisQ : Module.Basis (Fin 11) Fq (GaloisField Common.q 11) := Module.finBasisOfFinrankEq _ _ (GaloisField.finrank Common.q (by norm_num))
/-- Counted circuits with nine holders of dithers. -/
theorem exists_core : ∃ c : CoreCircuit eight, c.holders = 9 ∧ c.Ok 11 10 ∧ c.Counted := circuitsCounted.2.2 eight 11 10 9 engines_ok.2 (by decide)
def core : CoreCircuit eight := exists_core.choose
theorem core_holders : core.holders = 9 := exists_core.choose_spec.1

/-- The frame, before levels and pairs are sized. -/
@[reducible] def frame : Frame seventeen where
  e := eight
  core := core
  nonce := nonceCircuit_small.choose
  kit := (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose
  most := 128
  turns := 0
  wait _ := 0
  named := id
  coins := id
  home g := ⟨g.val / 8, by have : g.val < 272 := g.2; show _ < 34; omega⟩
  preparers _ := univ
  dealer _ t a g := (Fin.castLEEmb (by decide : 21 ≤ 25)).trans (Equiv.addRight (Fin.ofNat 25 (t + a + g))).toEmbedding
  holder c _ := (Fin.castLEEmb core_holders.le).trans (firstSigners seventeen_ok c)
  Position := Fin 1
  groupSlot _ _ := 0
  nonceSlot _ := 0
  kitSlot _ := 0
  Bundle := Empty
  carrier := nofun
  family := ∅
  E := Small
  ptsE := exists_small.choose.points
  slotE := exists_small.choose.slots.a
  isSlotE := exists_small.choose.slots.slot
  prE := first 2 5
  oneE := by simpa using first_up 2 5 1
  K := checkOf (exists_small.choose.map embed) (fifteen.trans (card_big.trans (residues_galoisField 2 260).symm).le)
  F := checkOf ((counted Common.q (by norm_num)).map (algebraMap _ (GaloisField Common.q 11))) (by rw [residues_galoisField]; norm_num)
  embE := embed
  prK := first 2 260
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  ptsQ := (counted Common.q (by norm_num)).points
  slotQ := (counted Common.q (by norm_num)).slots.a
  isSlotQ := (counted Common.q (by norm_num)).slots.slot
  embQ := algebraMap _ _
  prF := first Common.q 11
  ptsP := (counted prime (by norm_num)).points
  slotP := (counted prime (by norm_num)).slots.a
  isSlotP := (counted prime (by norm_num)).slots.slot
  L := GaloisField prime 6
  embP := algebraMap _ _
  prL := first prime 6
  ptsL := ((counted prime (by norm_num)).map (algebraMap _ _)).points
  slotL := ((counted prime (by norm_num)).map (algebraMap _ _)).slots.a
  short := words 16
  long := words 40
  Weights := (Place × Fin 4 → Big) × (Place → GaloisField Common.q 11)
  weighTop := (·.1)
  weighLow := (·.2)
  keeper := firstSigners seventeen_ok
  sums := 9
  θ t := basisQ (t.castLE (by decide : 9 ≤ 11))
  w := (exists_generator 260).choose
  star := units 260
  deep := 20
  top := 0
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Str := ℕ
  A := Unit
  B := Unit

theorem behind {Λ ι B : Type} [CommRing Λ] [Fintype Λ] [Fintype ι] [DecidableEq ι] [Fintype B] [Nonempty B] {ε : ENNReal}
    (h : Large Λ ε) {δ : ι → Λ} {e : ι} (he : δ e ≠ 0) : mean (unif (B × (ι → Λ))) (fun χ => ind (∑ i, χ.2 i * δ i = 0)) ≤ ε :=
  (mean_unif_prod _).trans_le (mean_le _ fun _ _ => h.weights he)
theorem seeds : (25 : ℕ).choose 8 ≤ 2 ^ 23 := by decide +kernel

variable (t a : ℕ)
theorem frame_ok : (resize frame t a).Ok where
  engine := ⟨engines_ok.2, le_rfl, fun i => Fin.ext (by
    show (slotAt i).val = ((slotAt i).val * 8 + i.val % 768 / 17 % 8) / 8
    omega)⟩
  circuits := ⟨exists_core.choose_spec.2.1, nonceCircuit_small.choose_spec.1, (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose_spec.1⟩
  coins v ξ := (PMF.map_id _).symm
  lift := ontoLate_lift eight inRuns
  roles c := ⟨subset_univ _, (by decide : 2 * 8 + 1 ≤ #(univ : Finset (Fin 25))), fun _ _ _ _ => mem_univ _, fun _ _ => (seventeen.signers c).orderEmbOfFin_mem (seventeen_ok.sizes.2.2 c) _⟩
  holders := core_holders.ge
  points := ⟨fun _ => rfl, fun _ => rfl⟩
  slots := ⟨fun _ => rfl, fun _ => rfl⟩
  sizes := ⟨seeds, (by norm_num : 128 * 272 ≤ 2 ^ 20)⟩

instance (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f) : ((resize frame t a).setting C C').Chosen := ⟨C'⟩

theorem setting_ok {C : Finset seventeen.Party} {C' : Sets seventeen.Party seventeen.f} (h : C ⊆ C'.1) : ((resize frame t a).setting C C').Ok where
  one := (by norm_num : 1 ≤ 8)
  within := h
  field := Field.toIsField Big
  char := inferInstanceAs (CharP Big 2)
  order := (exists_generator 260).choose_spec
  pointE _ := rfl
  slotE _ := rfl
  pointQ _ _ := rfl
  slotQ _ _ := rfl
  sizes _ := Proof.largeFits _
  free _ d h := by
    have li := basisQ.linearIndependent.comp (Fin.castLE (by norm_num : 9 ≤ 11)) (Fin.castLE_injective _)
    refine funext (Fintype.linearIndependent_iff.1 li d (Eq.trans (sum_congr rfl fun t _ => ?_) h))
    rw [Algebra.smul_def, mul_comm]
    rfl

theorem rings_ok : (resize frame t a).rings.Ok (bits 252) := by
  have big := large_field 2 260 (Nat.pow_le_pow_right two_pos (by norm_num))
  have back (d : ZMod 2) : first 2 260 (d.val : Big) = d := by
    rw [← map_natCast (algebraMap (ZMod 2) Big), ZMod.natCast_zmod_val, first_up]
  exact {
    majority := (by norm_num : 2 * 8 + 1 ≤ 17)
    keepers := fun c n => (seventeen.signers c).orderEmbOfFin_mem (seventeen_ok.sizes.2.2 c) _
    slots := fun
      | .top | .pass => frame.K.isSlot | .low => frame.F.isSlot
      | .mask => ((counted prime (by norm_num)).map (algebraMap _ (GaloisField prime 6))).slots.slot
    split := (by decide : Injective fun (v : ZMod 16) (i : Fin 4) => Circuits.bitAt v.val i)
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

theorem sized (C C') : ((resize frame t a).setting C C').Sized 260 ∧ ∀ b, residues (((resize frame t a).setting C C').more b).Λ = 2 ^ 260 := by
  refine ⟨⟨residues_galoisField 2 260, ⟨(), ⟨rfl, residues_galoisField Common.q 11⟩, fun _ => rfl⟩, rfl, ?_, ?_⟩, fun b => ?_⟩
  · refine Nat.card_eq_fintype_card.symm.trans ?_
    change Nat.card (Fin 512 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · refine Nat.card_eq_fintype_card.symm.trans ?_
    change Nat.card (Fin 256 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · cases b
    exacts [words_residues 16, words_residues 40]

/-- **The premises of the joined claims hold together** on the row 17 of 25 beside 8, with batches of up to 128, for each corrupt set inside a
set of eight holders and each way to read replies from numbers. The terms leave in round 1, beside the inputs. The sizes are those of the engine's figures at degree 260. -/
theorem joined_row : ∃ F : Frame seventeen, F.most = 128 ∧ F.deep = 20 ∧ (F.wait = 0 ∧ F.tagged = false) ∧ F.rings.Ok (bits 252) ∧ Nonempty (F.Str ≃ ℕ) ∧
    ∀ (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f), C ⊆ C'.1 → (F.setting C C').Sized 260 ∧
      (∀ b, residues ((F.setting C C').more b).Λ = 2 ^ 260) ∧ ∀ read, ∃ layout, Joined (F := F) (C := C) (C' := C') ⟨layout, read⟩ (Common.q ^ 11) := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize frame t a) := ⟨_, _, roomy_resize frame (by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20)⟩
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  refine ⟨resize frame t a, rfl, rfl, ⟨rfl, rfl⟩, rings_ok _ _, ⟨.refl _⟩, fun C C' h => ⟨(sized _ _ C C').1, (sized _ _ C C').2, fun read => ?_⟩⟩
  obtain ⟨layout, ok⟩ := layouts_exist (frame_ok _ _) room C C' read
  refine ⟨layout, seventeen_ok, frame_ok _ _, setting_ok _ _ h, ok, by norm_num, fun c => ?_⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small (sized _ _ C C').1.two.symm
  · exact (residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small ((sized _ _ C C').2 b).symm
/-- Numbers can name all messages. -/
theorem readable {p : Profile} (F : Frame p) (e : F.Str ≃ ℕ) (C C') : ∃ (read : (F.setting C C').Program → ℕ → F.Str → Option (F.setting C C').Msg)
    (write : (F.setting C C').Msg → F.Str), ∀ P r m, read P r (write m) = some m :=
  ⟨fun _ _ s => if h : e s < Fintype.card (F.setting C C').Msg then some ((Fintype.equivFin _).symm ⟨e s, h⟩) else none,
    fun m => e.symm (Fintype.equivFin _ m), fun _ _ m => by
      simp only [Equiv.apply_symm_apply, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]⟩
end Witness

end MoulinCores.Run
