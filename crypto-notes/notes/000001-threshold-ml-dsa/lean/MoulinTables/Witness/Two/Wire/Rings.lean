import MoulinTables.Statement.Two.Wire.Rings
import MoulinTables.Witness.Wire.Rings

/-! # The rings and roles of proofs/frazil.md meet the premises in two rounds

Bits, keys and seeds lie in a field with `2^l` elements, and the points of a nonce in Galois rings. Modulo `q` and each small prime, holder `j` stands at
`j + 1`. A label has the least length at which it takes `2^256` values. -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Witness
open MoulinTables.Wire.Witness (coord_linear coord_one inv_card)
variable {p : Profile}

/-- The sizes, places and roles of proofs/frazil.md: a field of `2^l` elements, `κ` slots with unit differences of which the first is 0, lanes apart from 0, labels of
`⌈256/log₂ p⌉` residues, and `f + 1` garblers in a panel of `2f + 1` preparers. The coin covers all of `K²` exactly at `l = 256`. -/
structure AsInText (R : Rings p) (l κ : ℕ) : Prop where
  field : Fintype.card R.K = 2 ^ l
  slots : Nat.card R.Slot = κ ∧ ∀ s t, s ≠ t → IsUnit (R.slotK s - R.slotK t) ∧ IsUnit (R.slot₁ s - R.slot₁ t) ∧ IsUnit (R.slot₂ s - R.slot₂ t)
  first : R.slotK default = 0 ∧ R.slot₁ default = 0 ∧ R.slot₂ default = 0
  lanes : ∀ s, R.lanes.x s ≠ 0
  coin : Surjective R.enc ↔ l = 256
  labels : (∀ i, R.len i = Nat.clog (primes p.seeds i) (2 ^ 256)) ∧ R.len' = Nat.clog p.digit (2 ^ 256)
  roles : ∀ a, #(R.garblers a) = p.f + 1 ∧ #(R.panel a) = 2 * p.f + 1 ∧ R.panel a ⊆ p.preparers

theorem primes_facts (m : ℕ) (i : Fin 5) : (primes m i).Prime ∧ 31 ≤ primes m i := by
  unfold primes; split <;> fin_cases i <;> norm_num
/-- Points and slots lift to a ring over `Z/2^n`. -/
theorem lifted {H σ E : Type} [Field E] [Finite E] [CharP E 2] (s : Spots H σ E) {z : σ} (s0 : s.slots.a z = 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (t : Spots H σ A) (up : ZMod (2 ^ n) →+* A) (pr : A →+ ZMod (2 ^ n)),
      (∀ c y, pr (up c * y) = c * pr y) ∧ pr 1 = 1 ∧ t.slots.a z = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨G, -⟩ := (MoulinCores.Run.Witness.Cover.base n).exists_over E (ZMod.castHom (dvd_refl 2) _)
  exact ⟨G.R, inferInstance, G.spots s, algebraMap _ _, (G.basis.coord G.first).toAddMonoidHom, coord_linear G, coord_one G,
    (congrArg G.lift s0).trans (sub_self _)⟩
theorem inv_clog {b : ℕ} (h : 1 < b) : 1 / (b : ℝ) ^ Nat.clog b (2 ^ 256) ≤ MoulinCores.bits 256 := by
  rw [← Nat.cast_pow]; exact inv_card (Nat.le_pow_clog h _)

/-- **The rings and roles exist** for each profile with `2f + 1 ≤ T ≤ 256`, `2f + 1` or more preparers, at most 30 holders, a prime `p'` and at most `2^m` holders
and slots together. -/
theorem rings_exist (p : Profile) (m l κ : ℕ) [NeZero m] [NeZero l] (hm : m ∣ l) (hl : 256 ≤ l) (h2 : 2 * p.f + 1 ≤ p.T) (hT : p.T ≤ 256)
    (hM : 2 * p.f + 1 ≤ #p.preparers) (hN' : p.N ≤ 30) (hd : p.digit.Prime) (hN : p.N + (κ + 1) ≤ 2 ^ m) :
    ∃ R : Rings p, R.Ok (MoulinCores.bits 256) ∧ AsInText R l (κ + 1) := by
  have c8 : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m (NeZero.ne m)
  have cK : Fintype.card (GaloisField 2 l) = 2 ^ l := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 l (NeZero.ne l)]
  obtain ⟨s, s0⟩ := exists_spots (H := p.Party) (σ := Fin (κ + 1)) (GaloisField 2 m) (by rw [c8]; simpa using hN) 0
  obtain ⟨ι⟩ : Nonempty (GaloisField 2 m →ₐ[ZMod 2] GaloisField 2 l) := FiniteField.nonempty_algHom_of_finrank_dvd (by
    rwa [GaloisField.finrank 2 (NeZero.ne m), GaloisField.finrank 2 (NeZero.ne l)])
  obtain ⟨A₁, _, t₁, up₁, pr₁, a₁, b₁, z₁⟩ := lifted s s0 (n := p.row.n) (by cases p.row <;> decide)
  obtain ⟨A₂, _, t₂, up₂, pr₂, a₂, b₂, z₂⟩ := lifted s s0 (n := p.row.n - 1) (by cases p.row <;> decide)
  have cT : Fintype.card Toss = 2 ^ (256 + 256) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (pow_mul 2 8 64).symm
  have cP : Fintype.card (GaloisField 2 l × GaloisField 2 l) = 2 ^ (l + l) := by rw [Fintype.card_prod, cK, pow_add]
  obtain ⟨e⟩ : Nonempty (Toss ↪ GaloisField 2 l × GaloisField 2 l) :=
    Embedding.nonempty_of_card_le (by rw [cT, cP]; exact Nat.pow_le_pow_right two_pos (by omega))
  have onto : Surjective e ↔ l = 256 := ⟨fun h => by
      have := Fintype.card_le_of_surjective _ h
      rw [cT, cP, Nat.pow_le_pow_iff_right one_lt_two] at this; omega,
    fun h => ((Fintype.bijective_iff_injective_and_card _).2 ⟨e.injective, by rw [cT, cP, h]⟩).2⟩
  have hq : p.N + (p.T - p.f + 1) ≤ Common.q := by rw [show Common.q = 8380417 from rfl]; omega
  obtain ⟨panel, p₁, p₂⟩ := exists_subset_card_eq hM
  obtain ⟨garb, g₁, g₂⟩ := exists_subset_card_eq (s := panel) (n := p.f + 1) (by omega)
  have fact (i : Fin 5) : Fact (primes p.seeds i).Prime := ⟨(primes_facts _ i).1⟩
  let sQ := primeSpots Common.q p.N (p.T - p.f + 1) hq
  let sP (i : Fin 5) := primeSpots (primes p.seeds i) p.N 1 (by have := (primes_facts p.seeds i).2; omega)
  let sK := s.map ι.toRingHom
  have zQ : sQ.slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod Common.q))
  have zP (i) : (sP i).slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod (primes p.seeds i)))
  have zK : sK.slots.a 0 = 0 := (congrArg ι s0).trans (map_zero _)
  refine ⟨{ K := GaloisField 2 l, R₁ := A₁, R₂ := A₂, Slot := Fin (κ + 1), slots := ⟨0⟩, digit := ⟨hd.ne_zero⟩
            ptsK := sK.points, ptsQ := sQ.points, pts₁ := t₁.points, pts₂ := t₂.points, pts := fun i => (sP i).points
            slotK := sK.slots.a, slot₁ := t₁.slots.a, slot₂ := t₂.slots.a
            lanes := ⟨fun t => sQ.slots.a t.succ, fun _ _ h => sQ.slots.apart _ _ ((Fin.succ_injective _).ne h)⟩
            up₁, pr₁, up₂, pr₂, enc := e, len := fun i => Nat.clog (primes p.seeds i) (2 ^ 256), len' := Nat.clog p.digit (2 ^ 256)
            batch := (· / 36), garblers := fun _ => garb, panel := fun _ => panel },
    ⟨h2, fun _ => ⟨g₂.ge, g₁, p₂.ge⟩, ⟨zK ▸ sK.slots.slot 0, zQ ▸ sQ.slots.slot 0, fun i => zP i ▸ (sP i).slots.slot 0⟩,
      fun t => ⟨sK.slots.slot t, t₁.slots.slot t, t₂.slots.slot t⟩, fun t => sQ.slots.slot t.succ, ⟨a₁, b₁, a₂, b₂⟩, e.injective, hd,
      inv_card (cK ▸ Nat.pow_le_pow_right two_pos hl), fun i => inv_clog (fact i).out.one_lt, inv_clog hd.one_lt⟩,
    cK, ⟨by simp, fun a b h => ⟨sK.slots.apart a b h, t₁.slots.apart a b h, t₂.slots.apart a b h⟩⟩, ⟨zK, z₁, z₂⟩, fun t h => ?_, onto,
    ⟨fun _ => rfl, rfl⟩, fun _ => ⟨g₂, p₂, p₁⟩⟩
  exact (sQ.slots.apart t.succ 0 t.succ_ne_zero).ne_zero (by rw [zQ, sub_zero]; exact h)

end MoulinTables.Two.Wire.Witness
