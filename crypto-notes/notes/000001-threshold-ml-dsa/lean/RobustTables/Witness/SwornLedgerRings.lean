import RobustTables.Statement.Sworn.Game
import MoulinTables.Witness.Wire.Rings

/-! # Rings in which both parts of a nonce enter one ring of words

The points modulo `2^16` are the reductions of the points modulo `2^17`. Twice a point modulo `2^16` is then a value modulo `2^17`, and both parts enter a Galois ring with
`2^l` residues. -/
noncomputable section
namespace RobustTables.Witness
open Common MoulinTables MoulinTables.Wire Finset Function Classical SeedEngine SeedEngine.Witness
open MoulinTables.Wire.Witness (AsInText Ring' coord_linear coord_one inv_card)
open MoulinCores.Wire.Witness (first first_up)
namespace Ledgers

/-- An additive map that kills the kernel of a map onto `B` passes to `B`. -/
theorem exists_descent {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] (ρ : A →+ B) (onto : Surjective ρ) (φ : A →+ D)
    (h : ∀ a, ρ a = 0 → φ a = 0) : ∃ ψ : B →+ D, ∀ a, ψ (ρ a) = φ a := by
  have e {a a'} (u : ρ a = ρ a') : φ a = φ a' := sub_eq_zero.1 (by rw [← map_sub]; exact h _ (by rw [map_sub, u, sub_self]))
  refine ⟨.mk' (fun b => φ (surjInv onto b)) fun b b' => ?_, fun a => e (surjInv_eq onto _)⟩
  rw [← map_add]
  exact e (by simp only [map_add, surjInv_eq])

variable {E : Type} [Field E] (G : Ring' 16 E)
theorem top_zero : (2 : G.R) ^ 17 = 0 := by
  have := congrArg (algebraMap (ZMod (2 ^ (16 + 1))) G.R) (ZMod.natCast_self (2 ^ (16 + 1)))
  rwa [map_natCast, map_zero, Nat.cast_pow, Nat.cast_ofNat] at this
theorem half_dvd (c : ZMod (2 ^ 17)) (h : 2 * c = 0) : 2 ^ 16 ∣ c := by
  rw [← ZMod.natCast_zmod_val c] at h ⊢
  have : 2 ^ 17 ∣ 2 * c.val := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact h)
  obtain ⟨k, hk⟩ : 2 ^ 16 ∣ c.val := by omega
  exact ⟨k, by rw [hk]; push_cast; rfl⟩
/-- Twice an element is zero only if `2^16` divides it. -/
theorem dvd_of_twice {y : G.R} (h : 2 * y = 0) : 2 ^ 16 ∣ y := by
  have e : (2 : ZMod (2 ^ (16 + 1))) • y = 0 := by rw [Algebra.smul_def, map_ofNat]; exact h
  rw [← G.basis.sum_repr y]
  refine dvd_sum fun i _ => ?_
  obtain ⟨k, hk⟩ := half_dvd (G.basis.repr y i) (by simpa using congrArg (G.basis.repr · i) e)
  exact ⟨k • G.basis i, by rw [hk, mul_smul, Algebra.smul_def, map_pow, map_ofNat]⟩
/-- The ring modulo `2^16`. -/
abbrev Half := G.R ⧸ Ideal.span {(2 : G.R) ^ 16}
def half : G.R →+* Half G := Ideal.Quotient.mk _
theorem half_onto : Surjective (half G) := Ideal.Quotient.mk_surjective
theorem half_zero {y : G.R} : half G y = 0 ↔ 2 ^ 16 ∣ y := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
/-- Values modulo `2^16` enter it, and the first coordinate reads them back. -/
theorem exists_values : ∃ (up : Narrow →+* Half G) (pr : Half G →+ Narrow), (∀ c y, pr (up c * y) = c * pr y) ∧ pr 1 = 1 := by
  have z : ((2 ^ 16 : ℕ) : Half G) = 0 := by
    rw [← map_natCast (half G)]; exact (half_zero G).2 (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have := ringChar.charP (Half G)
  let cast : ZMod (2 ^ (16 + 1)) →+* Narrow := ZMod.castHom (pow_dvd_pow 2 (by norm_num)) _
  have lin (n : ℕ) (y : G.R) : cast (G.basis.coord G.first (n * y)) = n * cast (G.basis.coord G.first y) := by
    rw [← map_natCast (algebraMap (ZMod (2 ^ (16 + 1))) G.R), coord_linear, map_mul, map_natCast]
  obtain ⟨pr, hp⟩ := exists_descent (half G).toAddMonoidHom (half_onto G) (cast.toAddMonoidHom.comp (G.basis.coord G.first).toAddMonoidHom) fun a h => by
    obtain ⟨k, rfl⟩ := (half_zero G).1 h
    have := lin (2 ^ 16) k
    rw [ZMod.natCast_self, zero_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  have hp' (a) : pr (half G a) = cast (G.basis.coord G.first a) := hp a
  refine ⟨ZMod.castHom (ringChar.dvd z) _, pr, fun c y => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := half_onto G y
    rw [← ZMod.natCast_zmod_val c, map_natCast, ← map_natCast (half G), ← map_mul, hp', hp', lin]
  · rw [← map_one (half G), hp', coord_one, map_one]
/-- Twice a point modulo `2^16`, in a ring over the points modulo `2^17`. -/
theorem exists_twice {Λ : Type} [CommRing Λ] (φ : G.R →+* Λ) (inj : Injective φ) :
    ∃ ψ : Half G →+ Λ, Injective ψ ∧ (∀ y, ψ (half G y) = φ (2 * y)) ∧ ∀ x y, ψ (half G x * y) = φ x * ψ y := by
  obtain ⟨ψ, h⟩ := exists_descent (half G).toAddMonoidHom (half_onto G) (φ.toAddMonoidHom.comp (AddMonoidHom.mulLeft 2)) fun a h => by
    obtain ⟨k, rfl⟩ := (half_zero G).1 h
    show φ (2 * (2 ^ 16 * k)) = 0
    rw [← mul_assoc, ← pow_succ', top_zero, zero_mul, map_zero]
  have h' (y) : ψ (half G y) = φ (2 * y) := h y
  refine ⟨ψ, (injective_iff_map_eq_zero _).2 fun y e => ?_, h', fun x y => ?_⟩
  · obtain ⟨y, rfl⟩ := half_onto G y
    exact (half_zero G).2 (dvd_of_twice G (inj (by rw [← h', e, map_zero])))
  · obtain ⟨y, rfl⟩ := half_onto G y
    rw [← map_mul, h', h', ← map_mul, mul_left_comm]

/-- A ring of words over the rings `R`, with `2^l` residues. -/
structure Over {p : Profile} (R : Rings p) (l : ℕ) where
  (Λ : Type) [ring : CommRing Λ] [isLocal : IsLocalRing Λ] [fin : Fintype Λ]
  (pts : Points p.Party Λ) (slot : Λ) (in₁ : R.R₁ →+* Λ) (in₂ : R.R₂ →+ Λ)
  isSlot : pts.Slot slot
  words : (∀ j, in₁ (R.pts₁.x j) = pts.x j) ∧ (∀ j y, in₂ (R.pts₂.x j * y) = pts.x j * in₂ y) ∧ Injective in₁ ∧ Injective in₂
  twice : in₂ 1 = 2
  large : residues Λ = 2 ^ l

/-- **The rings exist,** with a ring of words and with points modulo `P` that are residues. -/
theorem rings_over (p : Profile) (m l κ : ℕ) [NeZero m] [NeZero l] (hm : m ∣ l) (hl : 256 ≤ l) (h2 : 2 * p.f + 1 ≤ p.T) (hT : p.T ≤ 256) (hN' : p.N ≤ 256)
    (hN : p.N + (κ + 1) ≤ 2 ^ m) : ∃ R : Rings p, R.Ok (MoulinCores.bits 256) ∧ AsInText R l (κ + 1) ∧ (∀ j, R.ptsL.x j ∈ R.up.range) ∧ Nonempty (Over R l) := by
  have c8 : Nat.card (GaloisField 2 m) = 2 ^ m := GaloisField.card 2 m (NeZero.ne m)
  have cK : Fintype.card (GaloisField 2 l) = 2 ^ l := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 l (NeZero.ne l)]
  have cL : Fintype.card (GaloisField prime 6) = prime ^ 6 := by rw [← Nat.card_eq_fintype_card, GaloisField.card prime 6 (by norm_num)]
  obtain ⟨s, s0⟩ := exists_spots (H := p.Party) (σ := Fin (κ + 1)) (GaloisField 2 m) (by rw [c8]; simpa using hN) 0
  obtain ⟨ι⟩ : Nonempty (GaloisField 2 m →ₐ[ZMod 2] GaloisField 2 l) := FiniteField.nonempty_algHom_of_finrank_dvd (by
    rwa [GaloisField.finrank 2 (NeZero.ne m), GaloisField.finrank 2 (NeZero.ne l)])
  obtain ⟨G₁, -⟩ := (MoulinCores.Run.Witness.Cover.base 16).exists_over (GaloisField 2 m) (ZMod.castHom (dvd_refl 2) _)
  obtain ⟨G', φ, inj, -⟩ := G₁.exists_over (GaloisField 2 l) ι.toRingHom
  obtain ⟨up₂, pr₂, lin, one⟩ := exists_values G₁
  obtain ⟨ψ, injψ, two, pt⟩ := exists_twice G₁ φ inj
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
  have hP : p.N + 1 ≤ prime := by rw [show prime = 506115506930881 by norm_num]; omega
  let sQ := primeSpots Common.q p.N (p.T - p.f + 1) hq
  let sL := (primeSpots prime p.N 1 hP).map (algebraMap _ (GaloisField prime 6))
  let sK := s.map ι.toRingHom
  let s₁ := G₁.spots s
  let s₂ := s₁.map (half G₁)
  let sΛ := s₁.map φ
  have zQ : sQ.slots.a 0 = 0 := (congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod Common.q))
  have zL : sL.slots.a 0 = 0 := (congrArg (algebraMap (ZMod prime) _) ((congrArg Neg.neg Nat.cast_zero).trans (neg_zero (G := ZMod prime)))).trans (map_zero _)
  have zK : sK.slots.a 0 = 0 := (congrArg ι s0).trans (map_zero _)
  have z₁ : s₁.slots.a 0 = 0 := (congrArg G₁.lift s0).trans (sub_self _)
  refine ⟨{ K := GaloisField 2 l, L := GaloisField prime 6, R₁ := G₁.R, R₂ := Half G₁, Slot := Fin (κ + 1), slots := ⟨0⟩
            ptsK := sK.points, ptsL := sL.points, ptsQ := sQ.points, pts₁ := s₁.points, pts₂ := s₂.points
            slotK := sK.slots.a, slot₁ := s₁.slots.a, slot₂ := s₂.slots.a
            lanes := ⟨fun t => sQ.slots.a t.succ, fun _ _ h => sQ.slots.apart _ _ ((Fin.succ_injective _).ne h)⟩
            up₁ := algebraMap _ _, pr₁ := (G₁.basis.coord G₁.first).toAddMonoidHom
            up₂ := up₂, pr₂ := pr₂
            up := algebraMap _ _, pr := first prime 6, enc := e },
    ⟨h2, ⟨zK ▸ sK.slots.slot 0, zL ▸ sL.slots.slot 0, zQ ▸ sQ.slots.slot 0⟩,
      fun t => ⟨sK.slots.slot t, s₁.slots.slot t, s₂.slots.slot t⟩, fun t => sQ.slots.slot t.succ,
      ⟨coord_linear G₁, coord_one G₁, lin, one⟩, first_up prime 6, e.injective,
      inv_card (cK ▸ Nat.pow_le_pow_right two_pos hl), inv_card (cL ▸ by norm_num)⟩,
    ⟨⟨cK, cL⟩, ⟨by simp, fun a b h => ⟨sK.slots.apart a b h, s₁.slots.apart a b h, s₂.slots.apart a b h⟩⟩,
      ⟨zK, z₁, (congrArg (half G₁) z₁).trans (map_zero _)⟩, fun t h => ?_, onto⟩, fun j => ⟨_, rfl⟩,
    ⟨{ Λ := G'.R, pts := sΛ.points, slot := sΛ.slots.a 0, in₁ := φ, in₂ := ψ, isSlot := sΛ.slots.slot 0
       words := ⟨fun _ => rfl, fun j y => pt _ y, inj, injψ⟩
       twice := (congrArg ψ (map_one (half G₁)).symm).trans ((two 1).trans (by rw [mul_one, map_ofNat]))
       large := G'.residues_eq.trans (GaloisField.card 2 l (NeZero.ne l)) }⟩⟩
  exact (sQ.slots.apart t.succ 0 t.succ_ne_zero).ne_zero (by rw [zQ, sub_zero]; exact h)
end Ledgers

end RobustTables.Witness
