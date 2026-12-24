import KeyMoves.Statement.Sizes
import LargeTables.Proof.Rings.Check

/-! # Galois rings: residues, quotients, extensions and points -/
noncomputable section
namespace KeyMoves
open Finset Function Classical Module

theorem faithful_of_basis {A Λ : Type} [CommRing A] [CommRing Λ] [Algebra A Λ] {d : ℕ} [NeZero d] (b : Basis (Fin d) A Λ) : Injective (algebraMap A Λ) :=
  (injective_iff_map_eq_zero _).2 fun a z => by
    have : a • b 0 = 0 := by rw [Algebra.smul_def, z, zero_mul]
    simpa using congrArg (b.repr · 0) this

namespace IsGalois
variable {A : Type} [CommRing A] {p n w : ℕ} (h : IsGalois A p n w)
include h
theorem nil : (p : A) ^ n = 0 := by have := h.char; exact_mod_cast CharP.cast_eq_zero A (p ^ n)
theorem nontrivial : Nontrivial A := not_subsingleton_iff_nontrivial.1 fun _ => (h.units 0).1 (isUnit_of_subsingleton 0) (dvd_zero _)
theorem isLocal : IsLocalRing A :=
  have := h.nontrivial
  .of_isUnit_or_isUnit_one_sub_self fun a => by_contra fun z => by
    rw [not_or, h.units, h.units, not_not, not_not] at z
    exact (h.units 1).1 isUnit_one (by simpa using z.1.add z.2)
theorem maximal [IsLocalRing A] : IsLocalRing.maximalIdeal A = Ideal.span {(p : A)} := Ideal.ext fun x => by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h.units, not_not, Ideal.mem_span_singleton]
theorem card_residues [IsLocalRing A] : Nat.card (IsLocalRing.ResidueField A) = p ^ w :=
  (Nat.card_congr (Ideal.quotEquivOfEq h.maximal).toEquiv).trans h.residues
/-- What `p^(n - e)` kills is a multiple of `p^e`. -/
theorem dvd_of_mul (hp : p.Prime) {e : ℕ} (he : e ≤ n) {a : A} (z : (p : A) ^ (n - e) * a = 0) : (p : A) ^ e ∣ a := by
  induction e with
  | zero => simp
  | succ e ih =>
    obtain ⟨b, rfl⟩ := ih (by omega) (by rw [show n - e = 1 + (n - (e + 1)) by omega, pow_add, mul_assoc, z, mul_zero])
    rw [pow_succ]
    refine mul_dvd_mul_left _ (by_contra fun u => ?_)
    rw [← mul_assoc, ← pow_add, ((h.units b).2 u).mul_left_eq_zero, ← Nat.cast_pow] at z
    have := h.char
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 ((CharP.cast_eq_zero_iff A (p ^ n) _).1 z)
    omega
/-- The ring modulo a smaller power of `p`. -/
theorem quot (hp : p.Prime) {e : ℕ} (he : e ≤ n) (pos : e ≠ 0) : IsGalois (A ⧸ Ideal.span {(p : A) ^ e}) p e w := by
  have le : Ideal.span {(p : A) ^ e} ≤ Ideal.span {(p : A)} := Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self _ pos)
  refine ⟨⟨fun k => ?_⟩, fun x => ?_, ?_⟩
  · rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨fun ⟨t, z⟩ => ?_, fun z => by exact_mod_cast Nat.cast_dvd_cast (α := A) z⟩
    have := h.char
    have : p ^ n ∣ p ^ (n - e) * k := (CharP.cast_eq_zero_iff A (p ^ n) _).1 (by
      push_cast; rw [z, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he, h.nil, zero_mul])
    rwa [← Nat.sub_add_cancel he, pow_add, Nat.add_sub_cancel, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at this
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have dvd : (p : A ⧸ Ideal.span {(p : A) ^ e}) ∣ Ideal.Quotient.mk _ x ↔ (p : A) ∣ x := by
      refine ⟨fun ⟨t, z⟩ => ?_, fun z => by simpa using map_dvd (Ideal.Quotient.mk (Ideal.span {(p : A) ^ e})) z⟩
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq] at z
      simpa using (Ideal.mem_span_singleton.1 (le z)).add (dvd_mul_right (p : A) t)
    rw [dvd, ← h.units]
    refine ⟨fun u => by_contra fun z => ?_, fun u => u.map _⟩
    rw [h.units, not_not, ← dvd] at z
    have u := (isUnit_of_dvd_unit z u).pow e
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), isUnit_zero_iff,
      eq_comm, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem] at u
    exact (h.units 1).1 isUnit_one (Ideal.mem_span_singleton.1 (le u))
  · rw [← h.residues, ← Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE le).toEquiv, Ideal.map_span]
    simp
/-- **An extension of each degree.** -/
theorem step (hp : p.Prime) (d : ℕ) [NeZero d] : ∃ (Λ : Type) (_ : CommRing Λ) (_ : Algebra A Λ) (_ : Basis (Fin d) A Λ), IsGalois Λ p n (w * d) := by
  have := h.isLocal; have := Fact.mk hp; have := h.char
  let K := IsLocalRing.ResidueField A
  have : Finite K := Nat.finite_of_card_ne_zero (h.card_residues ▸ (pow_pos hp.pos _).ne')
  have ker (y : A) : IsLocalRing.residue A y = 0 ↔ (p : A) ∣ y := by rw [IsLocalRing.residue_eq_zero_iff, h.maximal, Ideal.mem_span_singleton]
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue A), ker])
  obtain ⟨g, red, hm, hd, onto, ker'⟩ := LargeTables.Proof.exists_step (p := p) (IsLocalRing.residue A) IsLocalRing.residue_surjective
    (fun y => (ker y).1) (FiniteField.Extension K p d)
  rw [FiniteField.finrank_extension] at hd
  let b : Basis (Fin d) A (AdjoinRoot g) := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hd]))
  have char : CharP (AdjoinRoot g) (p ^ n) := charP_of_injective_algebraMap (R := A) (faithful_of_basis b) _
  have nil : IsNilpotent (p : AdjoinRoot g) := ⟨n, by exact_mod_cast CharP.cast_eq_zero (AdjoinRoot g) (p ^ n)⟩
  have small := LargeTables.Proof.small_of_red red onto ker' nil
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, b, char, fun x => by rw [← small, not_not], ?_⟩
  have e : Ideal.span {(p : AdjoinRoot g)} = RingHom.ker red := Ideal.ext fun y => by
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    exact ⟨fun ⟨t, z⟩ => by rw [z, map_mul, (nil.map red).eq_zero, zero_mul], ker' y⟩
  rw [e, Nat.card_congr (RingHom.quotientKerEquivOfSurjective onto).toEquiv, FiniteField.natCard_extension, h.card_residues, pow_mul]
/-- **Points with unit differences,** as many as there are residues. -/
theorem points (hp : p.Prime) {room : ℕ} (hr : room < p ^ w) : ∃ pt : ℕ → A, pt 0 = 0 ∧ ∀ i ≤ room, ∀ j ≤ room, i ≠ j → IsUnit (pt i - pt j) := by
  have := h.isLocal
  have : Finite (IsLocalRing.ResidueField A) := Nat.finite_of_card_ne_zero (h.card_residues ▸ (pow_pos hp.pos _).ne')
  have := Fintype.ofFinite (IsLocalRing.ResidueField A)
  obtain ⟨e⟩ : Nonempty (Fin (room + 1) ↪ IsLocalRing.ResidueField A) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, h.card_residues]; exact hr)
  choose up hup using IsLocalRing.residue_surjective (R := A)
  refine ⟨fun m => up (e (Fin.ofNat _ m)) - up (e 0), by simp, fun i hi j hj ne => ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, sub_sub_sub_cancel_right, map_sub, hup, hup, sub_ne_zero]
  intro x
  have := congrArg Fin.val (e.injective x)
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact ne this
end IsGalois

theorem isGalois_zmod {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) : IsGalois (ZMod (p ^ n)) p n 1 := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos _).ne'⟩
  let red := ZMod.castHom (dvd_pow_self p hn) (ZMod p)
  have ker (y : ZMod (p ^ n)) : red y = 0 ↔ (p : ZMod (p ^ n)) ∣ y := by
    refine ⟨fun z => ?_, fun ⟨t, z⟩ => by rw [z, map_mul, map_natCast, ZMod.natCast_self, zero_mul]⟩
    rw [← ZMod.natCast_zmod_val y] at z ⊢
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at z
    exact Nat.cast_dvd_cast z
  have := Fact.mk hp
  refine ⟨inferInstance, fun x => ?_, ?_⟩
  · rw [← LargeTables.Proof.small_of_red red (ZMod.castHom_surjective _) (fun y => (ker y).1) ⟨n, by exact_mod_cast ZMod.natCast_self (p ^ n)⟩, not_not]
  · rw [show Ideal.span {(p : ZMod (p ^ n))} = RingHom.ker red from Ideal.ext fun y => by rw [Ideal.mem_span_singleton, RingHom.mem_ker, ker],
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective _)).toEquiv, Nat.card_zmod, pow_one]
/-- **Galois rings exist.** -/
theorem exists_isGalois {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (w : ℕ) [NeZero w] : ∃ (A : Type) (_ : CommRing A) (_ : Finite A), IsGalois A p n w := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨A, _, _, b, h⟩ := (isGalois_zmod hp hn).step hp w
  exact ⟨A, _, .of_equiv _ b.equivFun.symm.toEquiv, one_mul w ▸ h⟩

end KeyMoves
