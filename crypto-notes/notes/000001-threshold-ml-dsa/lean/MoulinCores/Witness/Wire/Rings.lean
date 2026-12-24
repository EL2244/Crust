import MoulinCores.Statement.Wire.Rings
import MoulinCores.Statement.Test
import MoulinCores.Witness.Wire.Prime
import MoulinCores.Witness.Rows
import SeedEngine.Witness.Rings

/-! # The rings of proofs/serac.md and proofs/cores.md meet the premises

The low part is checked in the field with `q^11` elements, the masked number in the field with `P^6` elements, and the verdict in the field
with `2^l` elements. The top is held in bits of that field, or modulo 16 in a Galois ring of degree `l`. The proof takes one uniform weight for each entry.
Modulo `q` and `P` holder `j` stands at `j + 1`, binary points lie in the subfield with `2^m` elements, and the first slot is 0. -/
noncomputable section
namespace MoulinCores.Wire.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Witness
open scoped ENNReal

/-- A nonzero wire times a uniform blind takes no value with a chance over `ε`. -/
def Large (Λ : Type) [CommRing Λ] [Fintype Λ] (ε : ℝ≥0∞) : Prop := ∀ w y : Λ, w ≠ 0 → mean (unif Λ) (fun b => ind (b * w = y)) ≤ ε

theorem large_of_red {Λ K : Type} [CommRing Λ] [Fintype Λ] [Field K] [Fintype K] (red : Λ →+* K) (onto : Surjective red)
    (unit : ∀ b, red b ≠ 0 → IsUnit b) : Large Λ (Fintype.card K : ℝ≥0∞)⁻¹ := fun w y hw => by
  by_cases h : ∃ b₀, b₀ * w = y
  swap
  · exact (mean_le _ fun b _ => (ind_neg fun e => h ⟨b, e⟩).le).trans zero_le
  obtain ⟨b₀, rfl⟩ := h
  let m (z : K) := mean (unif Λ) fun b => ind (red b = z)
  have same : ∀ z, m z = m (red b₀) := fun z => by
    obtain ⟨c, rfl⟩ := onto z
    rw [show m (red c) = _ from (mean_unif_equiv (Equiv.addRight (c - b₀)) fun b => ind (red b = red c)).symm]
    refine mean_congr _ fun b _ => ind_congr ?_
    simp only [Equiv.coe_addRight, map_add, map_sub]
    constructor <;> intro e <;> linear_combination e
  have total : (Fintype.card K : ℝ≥0∞) * m (red b₀) = 1 := by
    rw [← mean_const (unif Λ) 1, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_congr rfl fun z _ => same z, ← mean_sum]
    exact mean_congr _ fun b _ => by simp [ind]
  refine (mean_mono _ fun b _ => ind_mono fun e => ?_).trans (ENNReal.le_inv_iff_mul_le.2 (by rw [mul_comm]; exact total.le))
  by_contra ne
  have u := unit (b - b₀) (by rwa [map_sub, sub_ne_zero])
  exact hw (u.mul_right_eq_zero.1 (by rw [sub_mul, e, sub_self]))

theorem Large.mono {Λ : Type} [CommRing Λ] [Fintype Λ] {ε ε' : ℝ≥0∞} (h : Large Λ ε) (le : ε ≤ ε') : Large Λ ε' :=
  fun w y hw => (h w y hw).trans le

/-- One uniform weight for each entry keeps a nonzero vector from zero. -/
theorem Large.weights {Λ ι : Type} [CommRing Λ] [Fintype Λ] [Fintype ι] [DecidableEq ι] {ε : ℝ≥0∞} (h : Large Λ ε) {δ : ι → Λ} {e : ι} (he : δ e ≠ 0)
    (y : Λ := 0) : mean (unif (ι → Λ)) (fun χ => ind (∑ i, χ i * δ i = y)) ≤ ε := by
  have swap := mean_unif_equiv (Involutive.toPerm (fun x : (ι → Λ) × Λ => (update x.1 e x.2, x.1 e)) fun x => by simp)
    fun x => ind (∑ i, x.1 i * δ i = y)
  rw [mean_unif_prod, mean_unif_prod] at swap
  simp only [mean_const, Involutive.coe_toPerm] at swap
  rw [← swap]
  refine mean_le _ fun χ _ => (mean_mono _ fun b _ => ind_mono fun z => ?_).trans (h (δ e) (y - ∑ i ∈ univ.erase e, χ i * δ i) he)
  change ∑ i, update χ e b i * δ i = y at z
  rw [← add_sum_erase _ _ (mem_univ e), update_self,
    sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]] at z
  exact eq_sub_of_add_eq z

theorem Large.beside {Λ ι B : Type} [CommRing Λ] [Fintype Λ] [Fintype ι] [DecidableEq ι] [Fintype B] [Nonempty B] {ε : ℝ≥0∞}
    (h : Large Λ ε) {δ : ι → Λ} {e : ι} (he : δ e ≠ 0) (y : Λ := 0) :
    mean (unif ((ι → Λ) × B)) (fun χ => ind (∑ i, χ.1 i * δ i = y)) ≤ ε := by
  rw [mean_unif_prod]
  simpa only [mean_const] using h.weights he y

theorem inv_le_bits {n : ℕ} (h : 2 ^ 252 ≤ n) : (n : ℝ≥0∞)⁻¹ ≤ .ofReal (bits 252) := by
  have : ENNReal.ofReal (bits 252) = ((2 ^ 252 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [bits, Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity), show (252 : ℝ) = (252 : ℕ) by norm_num,
      Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num), Nat.cast_pow, ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  rw [this]
  exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 h)

theorem large_field (r n : ℕ) [Fact r.Prime] [NeZero n] (h : 2 ^ 252 ≤ r ^ n) : Large (GaloisField r n) (.ofReal (bits 252)) :=
  (large_of_red (.id _) surjective_id fun _ hb => IsUnit.mk0 _ hb).mono (inv_le_bits (by
    rwa [← Nat.card_eq_fintype_card, GaloisField.card r n (NeZero.ne n)]))

theorem large_galois {l : ℕ} [NeZero l] (G : Galois l) (h : 252 ≤ l) : Large G.R (.ofReal (bits 252)) :=
  (large_of_red G.red G.onto fun b hb => (G.isUnit_iff b).2 hb).mono (inv_le_bits (by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 l (NeZero.ne l)]; exact Nat.pow_le_pow_right two_pos h))

/-- Coordinate 0 on a basis that begins with 1. -/
def first (r n : ℕ) [Fact r.Prime] : GaloisField r n →+ ZMod r :=
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod r) (GaloisField r n)
  (b.basis.coord ⟨0, b.dim_pos⟩).toAddMonoidHom
theorem first_up (r n : ℕ) [Fact r.Prime] (v : ZMod r) : first r n (algebraMap _ _ v) = v :=
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod r) (GaloisField r n)
  repr_algebraMap b.basis (i := ⟨0, b.dim_pos⟩) (by simp) v

variable {p : Profile}
/-- The first `f + 1` signers. -/
def firstSigners (hp : p.Ok) (c : p.Crew) : Fin (p.f + 1) ↪ p.Party :=
  (Fin.castLEEmb hp.sizes.1).trans ((p.signers c).orderEmbOfFin (hp.sizes.2.2 c)).toEmbedding

/-- A form of the top: its digits, its ring and its points. -/
structure Form (H σ : Type) where
  (Top Digit : Type) (digits : ℕ)
  [ring : CommRing Top] [fin : Fintype Top] [group : AddCommGroup Digit] [few : Fintype Digit]
  spots : Spots H σ Top
  split : ZMod 16 → Fin digits → Digit
  (up : Digit → Top) (pr : Top →+ Digit)
attribute [instance] Form.ring Form.fin Form.group Form.few

/-- The rings of proofs/serac.md and proofs/cores.md on `κ + 1` slots, for a form of the top and points `s` for the cell bits. -/
@[reducible] def rings (hp : p.Ok) {κ l : ℕ} (hN : p.N + (κ + 1) ≤ q) (F : Form p.Party (Fin (κ + 1)))
    (s : Spots p.Party (Fin (κ + 1)) (GaloisField 2 l)) : Rings p where
  Slot := Fin (κ + 1)
  Digit := F.Digit
  Weights := (Place × Fin F.digits → F.Top) × (Place → GaloisField q 11)
  digits := F.digits
  Λ | .top => F.Top | .low => GaloisField q 11 | .mask => GaloisField prime 6 | .pass => GaloisField 2 l
  ring | .top | .low | .mask | .pass => inferInstance
  fin | .top | .low | .mask | .pass => inferInstance
  pts
    | .top => F.spots.points
    | .low => ((primeSpots q p.N (κ + 1) hN).map (algebraMap _ (GaloisField q 11))).points
    | .mask => ((primeSpots prime p.N (κ + 1) (hN.trans (by norm_num))).map (algebraMap _ (GaloisField prime 6))).points
    | .pass => s.points
  slot
    | .top => F.spots.slots.a
    | .low => ((primeSpots q p.N (κ + 1) hN).map (algebraMap _ (GaloisField q 11))).slots.a
    | .mask => ((primeSpots prime p.N (κ + 1) (hN.trans (by norm_num))).map (algebraMap _ (GaloisField prime 6))).slots.a
    | .pass => s.slots.a
  split := F.split
  upTop := F.up
  prTop := F.pr
  upLow := algebraMap _ _
  prLow := first q 11
  upMask := algebraMap _ _
  prMask := first prime 6
  weighTop := (·.1)
  weighLow := (·.2)
  keeper := firstSigners hp

theorem rings_ok (hp : p.Ok) (h2 : 2 * p.f + 1 ≤ p.T) {κ l : ℕ} [NeZero l] (hl : 252 ≤ l) (hN : p.N + (κ + 1) ≤ q)
    (F : Form p.Party (Fin (κ + 1))) (s : Spots p.Party (Fin (κ + 1)) (GaloisField 2 l)) (split : Injective F.split)
    (back : ∀ d, F.pr (F.up d) = d) (large : Large F.Top (.ofReal (bits 252))) [Nontrivial F.Top] : (rings hp hN F s).Ok (bits 252) where
  majority := h2
  keepers c n := (p.signers c).orderEmbOfFin_mem (hp.sizes.2.2 c) _
  slots
    | .top, a => F.spots.slots.slot a
    | .low, a => (Spots.slots _).slot a
    | .mask, a => (Spots.slots _).slot a
    | .pass, a => s.slots.slot a
  split := split
  back := ⟨back, first_up q 11, first_up prime 6⟩
  large
    | .top => large
    | .low => large_field q 11 (by norm_num)
    | .mask => large_field prime 6 (by norm_num)
    | .pass => large_field 2 l (Nat.pow_le_pow_right two_pos hl)
  one | .top | .low | .mask | .pass => one_ne_zero
  top d d' ne := by
    obtain ⟨e, he⟩ := ne_iff.1 ne
    exact large.beside (δ := fun e => F.up (d e) - F.up (d' e)) (e := e)
      (sub_ne_zero.2 fun x => he (by simpa only [back] using congrArg F.pr x))
  low δ ne := by
    obtain ⟨i, hi⟩ := ne_iff.1 ne
    refine (mean_unif_prod _).trans_le ?_
    exact mean_le _ fun _ _ => (large_field q 11 (by norm_num)).weights (δ := fun i => algebraMap _ _ (δ i)) (e := i)
      ((map_ne_zero _).2 hi)

/-- The binary form: four bits a place. -/
@[reducible] def binary {H σ : Type} {l : ℕ} (s : Spots H σ (GaloisField 2 l)) : Form H σ where
  Top := GaloisField 2 l
  Digit := ZMod 2
  digits := 4
  spots := s
  split v i := (v.val / 2 ^ i.val : ℕ)
  up := algebraMap _ _
  pr := first 2 l
/-- The ring form: one value modulo 16 a place. -/
@[reducible] def cyclic {H σ : Type} {l : ℕ} [NeZero l] (G : Galois l) (t : Spots H σ G.R) : Form H σ where
  Top := G.R
  Digit := ZMod 16
  digits := 1
  spots := t
  split v _ := v
  up := algebraMap _ _
  pr := (G.basis.coord 0).toAddMonoidHom

/-- What both forms share: `κ` slots with unit differences and the first at 0, the three fields, holder `j` at `j + 1` modulo `q` and `P`, the points of cell bits in the
subfield with `2^m` elements, and the first `f + 1` signers as keepers. -/
structure AsInText (R : Rings p) (κ m l : ℕ) : Prop where
  slots : Nat.card R.Slot = κ ∧ (∀ t a b, a ≠ b → IsUnit (R.slot t a - R.slot t b)) ∧ ∀ t, R.slot t default = 0
  fields : Nonempty (R.Λ .low ≃+* GaloisField q 11) ∧ Nonempty (R.Λ .mask ≃+* GaloisField prime 6) ∧ Nonempty (R.Λ .pass ≃+* GaloisField 2 l)
  points : ∀ j : p.Party, (R.pts .low).x j = (j.val + 1 : ℕ) ∧ (R.pts .mask).x j = (j.val + 1 : ℕ) ∧ (R.pts .pass).x j ^ 2 ^ m = (R.pts .pass).x j
  keepers : ∀ c n, ∀ j ∈ p.signers c, j < R.keeper c n → ∃ n', R.keeper c n' = j

theorem rings_asInText (hp : p.Ok) {κ m l : ℕ} [NeZero m] (hN : p.N + (κ + 1) ≤ q) (F : Form p.Party (Fin (κ + 1)))
    (s : Spots p.Party (Fin (κ + 1)) (GaloisField 2 m)) (ι : GaloisField 2 m →+* GaloisField 2 l) (hs : s.x (.inr 0) = 0)
    (hF : F.spots.x (.inr 0) = 0) : AsInText (rings hp hN F (s.map ι)) (κ + 1) m l where
  slots := ⟨by simp, fun
    | .top => F.spots.slots.apart
    | .low => ((primeSpots q p.N (κ + 1) hN).map (algebraMap _ (GaloisField q 11))).slots.apart
    | .mask => ((primeSpots prime p.N (κ + 1) (hN.trans (by norm_num))).map (algebraMap _ (GaloisField prime 6))).slots.apart
    | .pass => (s.map ι).slots.apart, fun
    | .top => hF
    | .low => by change algebraMap (ZMod q) (GaloisField q 11) (-((0 : ℕ) : ZMod q)) = 0; simp
    | .mask => by change algebraMap (ZMod prime) (GaloisField prime 6) (-((0 : ℕ) : ZMod prime)) = 0; simp
    | .pass => (congrArg ι hs).trans (map_zero ι)⟩
  fields := ⟨⟨.refl _⟩, ⟨.refl _⟩, ⟨.refl _⟩⟩
  points j := ⟨by change algebraMap (ZMod q) (GaloisField q 11) ((j.val : ZMod q) + 1) = _; simp,
    by change algebraMap (ZMod prime) (GaloisField prime 6) ((j.val : ZMod prime) + 1) = _; simp, by
    change ι _ ^ 2 ^ m = ι _
    rw [← map_pow, ← GaloisField.card 2 m (NeZero.ne m), Nat.card_eq_fintype_card, FiniteField.pow_card]⟩
  keepers c n j hj lt := by
    obtain ⟨i, rfl⟩ : j ∈ Set.range ((p.signers c).orderEmbOfFin (hp.sizes.2.2 c)) := by rw [range_orderEmbOfFin]; exact hj
    have : i < n.castLE hp.sizes.1 := ((p.signers c).orderEmbOfFin (hp.sizes.2.2 c)).lt_iff_lt.1 lt
    exact ⟨⟨i, lt_trans this n.2⟩, rfl⟩

/-- Both forms meet the premises, if holders and slots number at most `2^m` and `m` divides `l ≥ 252`. -/
theorem both_forms (hp : p.Ok) (h2 : 2 * p.f + 1 ≤ p.T) (κ m l : ℕ) [NeZero m] [NeZero l] (hN : p.N + (κ + 1) ≤ 2 ^ m) (hm : m ≤ 8)
    (hd : m ∣ l) (hl : 252 ≤ l) :
    (∃ R : Rings p, R.Ok (bits 252) ∧ AsInText R (κ + 1) m l ∧ R.digits = 4 ∧ Nat.card R.Digit = 2 ∧ Nonempty (R.Λ .top ≃+* GaloisField 2 l)) ∧
    ∃ R : Rings p, R.Ok (bits 252) ∧ AsInText R (κ + 1) m l ∧ R.digits = 1 ∧ Nat.card R.Digit = 16 ∧ ∃ G : Galois l, Nonempty (R.Λ .top ≃+* G.R) := by
  have hq : p.N + (κ + 1) ≤ q := hN.trans ((Nat.pow_le_pow_right two_pos hm).trans (by norm_num))
  obtain ⟨s, hs⟩ := exists_spots (H := p.Party) (GaloisField 2 m) (by rw [GaloisField.card 2 m (NeZero.ne m)]; simpa using hN) (0 : Fin (κ + 1))
  obtain ⟨ι⟩ := exists_embedding 2 m l hd
  obtain ⟨G⟩ := exists_galois l
  have z : (s.map ι).x (.inr 0) = 0 := (congrArg ι hs).trans (map_zero ι)
  refine ⟨⟨rings hp hq (binary (s.map ι)) (s.map ι), rings_ok hp h2 hl hq _ _
      (by decide : Injective fun (v : ZMod 16) (i : Fin 4) => ((v.val / 2 ^ i.val : ℕ) : ZMod 2)) (first_up 2 l)
      (large_field 2 l (Nat.pow_le_pow_right two_pos hl)), rings_asInText hp hq _ s ι hs z, rfl, by simp, ⟨.refl _⟩⟩,
    rings hp hq (cyclic G ((s.map ι).lift G)) (s.map ι), rings_ok hp h2 hl hq _ _ (fun _ _ e => congrFun e 0) (repr_algebraMap _ G.first)
      (large_galois G hl), rings_asInText hp hq _ s ι hs ((congrArg G.lift z).trans (sub_self _)), rfl, by simp, G, ⟨.refl _⟩⟩

/-- The premises of the claims on messages of the second kind hold together for a row. -/
def Meets (p : Profile) (κ m l : ℕ) [NeZero l] : Prop := p.Ok ∧
  (∃ R : Rings p, R.Ok (bits 252) ∧ AsInText R κ m l ∧ R.digits = 4 ∧ Nat.card R.Digit = 2 ∧ Nonempty (R.Λ .top ≃+* GaloisField 2 l)) ∧
  ∃ R : Rings p, R.Ok (bits 252) ∧ AsInText R κ m l ∧ R.digits = 1 ∧ Nat.card R.Digit = 16 ∧ ∃ G : Galois l, Nonempty (R.Λ .top ≃+* G.R)

/-- **The row 17 of 25 beside 8 has rings in bounds,** in both forms of the top: with one slot, points in degree 5 and checks in degree 260, and
with nine slots, points in degree 8 and checks in degree 256. -/
theorem inRuns_rings : Meets MoulinCores.Witness.inRuns 1 5 260 ∧ Meets MoulinCores.Witness.inRuns 9 8 256 :=
  ⟨⟨MoulinCores.Witness.inRuns_ok, both_forms MoulinCores.Witness.inRuns_ok (by norm_num) 0 5 260 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    MoulinCores.Witness.inRuns_ok, both_forms MoulinCores.Witness.inRuns_ok (by norm_num) 8 8 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end MoulinCores.Wire.Witness
