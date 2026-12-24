import MoulinCores.Witness.Engine.Packing
import MoulinTables.Witness.Engine.Smaller.Tools

/-! # The ring of a bundle has a power of 2 as its size -/
noncomputable section
namespace MoulinTables.Opened.Lanes
open Finset Function Classical SeedEngine SeedEngine.Witness MoulinCores.Run MoulinCores.Run.Witness
variable {H σ E K : Type} [Field E] [Field K] {n : ℕ}
/-- Values modulo `2^(m + 1)` travel in the ring of points modulo `2^(m + 1)`, along its basis. -/
theorem words_pack [CharP E 2] (T : Tower n E K) (s : Spots H σ E) (h : 15 ≤ Nat.card K) {w : ℕ} (hw : Nat.card E = 2 ^ w) (m : Fin (n + 1)) :
    ∃ P : Packer ((T.words s h).kind m) w, P.Reads ∧ ∃ v, Nat.card P.carrier.T = 2 ^ v := by
  let G := T.low
  have e : Fin w ≃ G.ι := (Fintype.equivFinOfCardEq (Nat.pow_right_injective le_rfl (G.rank.trans hw))).symm
  let I : Ideal G.R := Ideal.span {(2 : G.R) ^ (m.val + 1)}
  let π := ZMod.castHom (pow_dvd_pow 2 (by omega : m.val + 1 ≤ n + 1)) (ZMod (2 ^ (m.val + 1)))
  let ρ : G.R →+* G.R ⧸ I := Ideal.Quotient.mk I
  let f (c : Fin w) : G.R →+ ZMod (2 ^ (m.val + 1)) := π.toAddMonoidHom.comp (G.basis.coord (e c)).toAddMonoidHom
  have kill (c) : ∀ y ∈ I.toAddSubgroup, f c y = 0 := fun y hy => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (show y ∈ I from hy)
    change π (G.basis.repr _ (e c)) = 0
    rw [show (2 : G.R) ^ (m.val + 1) * z = ((2 : ZMod (2 ^ (n + 1))) ^ (m.val + 1)) • z by rw [Algebra.smul_def, map_pow, map_ofNat], map_smul,
      Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
    exact mul_eq_zero_of_left (by exact_mod_cast ZMod.natCast_self (2 ^ (m.val + 1))) _
  have fin : Fintype (G.R ⧸ I) := Fintype.ofFinite _
  let t := (G.spots s).map ρ
  refine ⟨⟨⟨G.R ⧸ I, t.points, t.slots⟩, fun c => packOfHom ρ (fun _ => rfl) (fun _ => rfl) ?_ (ρ (G.basis (e c))),
    fun c => QuotientAddGroup.lift I.toAddSubgroup (f c) (kill c)⟩, fun c c' v => ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩ z
    change π ((T.words s h).pr ((T.words s h).alg c)) = 0 at z
    rw [Words.pr_alg, ← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_eq_zero_iff] at z
    obtain ⟨d, hd⟩ := z
    refine (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 (Ideal.mem_span_singleton.2 ⟨d, ?_⟩)
    rw [← ZMod.natCast_zmod_val c, hd, map_natCast]; push_cast; rfl
  · change f c (G.basis (e c') * algebraMap (ZMod (2 ^ (n + 1))) G.R (v.val : ℕ)) = _
    change π (G.basis.repr _ (e c)) = _
    rw [mul_comm, ← Algebra.smul_def, map_smul, G.basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases z : c = c'
    · simp [z]
    · simp [z, Ne.symm z]
  · have d : Nat.card (G.R ⧸ I) ∣ Nat.card G.R := AddSubgroup.card_dvd_of_surjective ρ.toAddMonoidHom Ideal.Quotient.mk_surjective
    rw [Run.Witness.card_ring, ← pow_mul] at d
    exact ((Nat.dvd_prime_pow Nat.prime_two).1 d).imp fun _ z => z.2

end MoulinTables.Opened.Lanes
