import RobustTables.Witness.Batches.Frame
import RobustTables.Witness.Run.Rings

/-! # The check ring of the run over the rings of batches

Points modulo `2^17` and `2^16` are the reductions of the points modulo `2^22`. The check ring of the run is the check ring of a batch, taken modulo `2^17`. Both ways into it are injective. -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Witness MoulinTables
open MoulinTables.Run.Witness (Cut down two_pow upCut prCut prCut_linear prCut_one tower)
open MoulinCores.Run.Witness (Cover Tower)
open MoulinCores.Run.Witness.Nine (Small Big card_big)
open RobustTables.Witness.Run (Checked)
open RobustTables.Batch.Witness (Few words cut rings)

section Powers
variable {E : Type} [Field E] (G : Cover 21 E)
theorem top_zero : (2 : G.R) ^ 22 = 0 := by
  have := congrArg (algebraMap (ZMod (2 ^ (21 + 1))) G.R) (ZMod.natCast_self (2 ^ (21 + 1)))
  rwa [map_natCast, map_zero, Nat.cast_pow, Nat.cast_ofNat] at this
theorem dvd_value {k m : ℕ} (e : k + m = 22) (c : ZMod (2 ^ 22)) (h : 2 ^ k * c = 0) : 2 ^ m ∣ c := by
  rw [← ZMod.natCast_zmod_val c] at h ⊢
  have : 2 ^ 22 ∣ 2 ^ k * c.val := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact h)
  obtain ⟨t, ht⟩ : 2 ^ m ∣ c.val := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) (by rwa [← pow_add, e])
  exact ⟨t, by rw [ht]; push_cast; rfl⟩
/-- If `2^k y` is zero, then `2^(22 - k)` divides `y`. -/
theorem dvd_of_pow {k m : ℕ} (e : k + m = 22) {y : G.R} (h : 2 ^ k * y = 0) : 2 ^ m ∣ y := by
  have z : ((2 : ZMod (2 ^ (21 + 1))) ^ k) • y = 0 := by rw [Algebra.smul_def, map_pow, map_ofNat]; exact h
  rw [← G.basis.sum_repr y]
  refine dvd_sum fun i _ => ?_
  obtain ⟨t, ht⟩ := dvd_value e (G.basis.repr y i) (by simpa using congrArg (G.basis.repr · i) z)
  exact ⟨t • G.basis i, by rw [ht, mul_smul, Algebra.smul_def, map_pow, map_ofNat]⟩
/-- The ring modulo `2^m`. -/
abbrev Mod (m : ℕ) := G.R ⧸ Ideal.span {(2 : G.R) ^ m}
theorem mod_zero {m : ℕ} {y : G.R} : Ideal.Quotient.mk (Ideal.span {(2 : G.R) ^ m}) y = 0 ↔ 2 ^ m ∣ y := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
/-- Twice any lift. -/
def double : Mod G 16 →+ Mod G 17 :=
  QuotientAddGroup.lift (Ideal.span {(2 : G.R) ^ 16}).toAddSubgroup ((Ideal.Quotient.mk _).toAddMonoidHom.comp (AddMonoidHom.mulLeft 2)) fun y h => by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 (show y ∈ Ideal.span {(2 : G.R) ^ 16} from h)
    exact (mod_zero G).2 ⟨t, by rw [AddMonoidHom.coe_mulLeft, ← mul_assoc, ← pow_succ']⟩
theorem double_mk (y : G.R) : double G (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (2 * y) := rfl
theorem double_mul (x : G.R) (y : Mod G 16) : double G (Ideal.Quotient.mk _ x * y) = Ideal.Quotient.mk _ x * double G y := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, double_mk, double_mk, ← map_mul, mul_left_comm]
theorem double_int (n : ℤ) : double G n = 2 * n := by
  rw [← map_intCast (Ideal.Quotient.mk (Ideal.span {(2 : G.R) ^ 16})) n, double_mk, map_mul, map_ofNat, map_intCast]
theorem double_injective : Injective (double G) := (injective_iff_map_eq_zero _).2 fun y e => by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t, ht⟩ : 2 ^ 17 ∣ 2 * y := (mod_zero G).1 e
  obtain ⟨u, hu⟩ := dvd_of_pow G (k := 1) (m := 21) rfl (y := y - 2 ^ 16 * t) (by rw [pow_one, mul_sub, ht]; ring)
  exact (mod_zero G).2 ⟨t + 2 ^ 5 * u, by rw [eq_add_of_sub_eq hu]; ring⟩
variable [CharP E 2]
/-- The way onto the residue field. -/
def residue : Mod G 17 →+* E := Ideal.Quotient.lift _ G.red fun y h => by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 h
  rw [map_mul, map_pow, map_ofNat, CharTwo.two_eq_zero, zero_pow (by norm_num), zero_mul]
theorem residue_onto : Surjective (residue G) := fun z => let ⟨y, h⟩ := G.onto z; ⟨Ideal.Quotient.mk _ y, h⟩
theorem mod_local : IsLocalRing (Mod G 17) :=
  haveI := (residue G).domain_nontrivial
  .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
end Powers

section Up
variable {E K : Type} [Field E] [Field K] (T : Tower 21 E K)
/-- The way into the larger ring, modulo `2^17`. -/
def into : Mod T.low 17 →+* Mod T.high 17 := Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp T.emb) fun y h => by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 h
  exact (mod_zero _).2 ⟨T.emb t, by rw [map_mul, map_pow, map_ofNat]⟩
theorem into_injective : Injective (into T) := (injective_iff_map_eq_zero _).2 fun y e => by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t, ht⟩ : 2 ^ 17 ∣ T.emb y := (mod_zero _).1 e
  refine (mod_zero _).2 (dvd_of_pow T.low (k := 5) rfl (T.inj ?_))
  rw [map_mul, map_pow, map_ofNat, ht, ← mul_assoc, ← pow_add, top_zero, zero_mul, map_zero]
end Up

/-- **The rings of batches have the data of the run,** and both ways into its check ring are injective. -/
theorem rings_checked (p : Profile) [Few p] : ∃ D : Checked (rings p), Injective D.emb ∧ Injective D.twice := by
  have := mod_local tower.high
  have large : residues (Mod tower.high 17) = 2 ^ 256 := (residues_of_onto _ (residue_onto tower.high)).trans card_big
  let _ : Fintype (Mod tower.high 17) := Fintype.ofFinite _
  obtain ⟨ν, hν, -⟩ := exists_nodes (Mod tower.high 17) (by rw [large]; norm_num)
  have up : Injective (upCut (words p) 17) := LeftInverse.injective (g := prCut (words p) (m := 17) (by norm_num)) fun c => by
    rw [← mul_one (upCut _ _ c), prCut_linear, prCut_one, mul_one]
  exact ⟨{ slots := inferInstanceAs (Fintype (Fin (p.f + 1))), points := (Fintype.ofFinite (Mod tower.low 17) :), twice := double tower.low
           doubles := ⟨fun _ => double_mul _ _, fun _ => double_mul _ _, double_int _⟩
           Λ := Mod tower.high 17, emb := into tower, node := ν, faithful := (into_injective tower).comp up, nodes := hν, residues := large },
    into_injective _, double_injective _⟩

end RobustTables.Chain.Witness
