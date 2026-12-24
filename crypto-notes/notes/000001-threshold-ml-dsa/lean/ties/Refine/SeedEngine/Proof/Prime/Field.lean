import Refine.SeedEngine.Statement.Prime
import Refine.SeedEngine.Proof.Fields
import Refine.SeedEngine.Proof.Fq.Base
import Mathlib.FieldTheory.KummerExtension
/-! # P is prime, Six is a field, and six words fix an element -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Rust Finset Polynomial _root_.SeedEngine Rings IntermediateField

theorem wideP_eq : wideP = 362484545617921 := by decide
theorem wideP_prime : wideP.Prime := by
  rw [wideP_eq]
  exact pratt _ 7 ([8380417, 11, 5, 3] ++ List.replicate 18 2)
    (by simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_replicate]; norm_num) (by decide +kernel)
instance primeWide : Fact wideP.Prime := ⟨wideP_prime⟩
theorem wideP_pos : 0 < wideP := wideP_prime.pos

theorem cast_P_inj {a b : ℕ} (ha : a < wideP) (hb : b < wideP) (e : (a : Fp) = b) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
theorem isUnit_sub_P {a b : ℕ} (ha : a < wideP) (hb : b < wideP) (h : a ≠ b) : IsUnit ((a : Fp) - b) :=
  (sub_ne_zero.2 fun e => h (cast_P_inj ha hb e)).isUnit

/-- 7 is no d-th power if 7 ^ ((P - 1) / d) is not 1. -/
theorem seven_no_power (d e : ℕ) (hd : d ≠ 0) (he : d * e = wideP - 1) (h : powMod wideP 7 e % wideP ≠ 1 % wideP) (b : Fp) : b ^ d ≠ 7 := by
  intro c
  have seven : ((7 : ℕ) : Fp) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; decide
  have hb : b ≠ 0 := by rintro rfl; exact seven (by simpa [hd] using c.symm)
  refine h ?_
  rw [← ZMod.natCast_eq_natCast_iff', cast_powMod, Nat.cast_ofNat, ← c, ← pow_mul, he, Nat.cast_one]
  exact ZMod.pow_card_sub_one_eq_one hb

theorem irreducible_Six : Irreducible (X ^ 6 - C 7 : Fp[X]) := by
  refine X_pow_mul_sub_C_irreducible (n := 2) (m := 3)
    (X_pow_sub_C_irreducible_of_prime Nat.prime_three (seven_no_power 3 120828181872640 (by norm_num) (by decide) (by decide +kernel))) ?_
  intro E _ _ x hx
  have : IsIntegral Fp x := not_not.mp fun h =>
    (monic_X_pow_sub_C (7 : Fp) (show 3 ≠ 0 by norm_num)).ne_zero (hx.symm.trans (dif_neg h))
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  refine seven_no_power 2 181242272808960 (by norm_num) (by decide) (by decide +kernel) (Algebra.norm _ b) ?_
  rw [← map_pow, hb, ← adjoin.powerBasis_gen this, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen, hx, (show Odd 3 by decide).neg_pow]

theorem monic_Six : (X ^ 6 - C 7 : Fp[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
theorem degree_Six : (X ^ 6 - C 7 : Fp[X]).natDegree = 6 := natDegree_X_pow_sub_C
theorem card_Six : Nat.card Six = wideP ^ 6 := by rw [card_adjoin monic_Six, degree_Six, Nat.card_zmod]
theorem isField_Six : IsField Six :=
  haveI := Fact.mk irreducible_Six
  Field.toIsField (AdjoinRoot (X ^ 6 - C 7 : Fp[X]))
theorem genS_pow : genS ^ 6 = 7 := by
  have root := AdjoinRoot.eval₂_root (X ^ 6 - C 7 : Fp[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at root
  exact root.trans (map_ofNat _ 7)

theorem inSix_nat (x : ℕ) : inSix (x : Fp) = (x : Six) := map_natCast _ _
theorem inSix_resP (x : U64) : inSix (resP x) = (x.val : Six) := map_natCast _ _
theorem inSix_add (x y : Fp) : inSix (x + y) = inSix x + inSix y := map_add _ _ _
theorem inSix_sub (x y : Fp) : inSix (x - y) = inSix x - inSix y := map_sub _ _ _
theorem inSix_mul (x y : Fp) : inSix (x * y) = inSix x * inSix y := map_mul _ _ _
theorem inSix_zero : inSix 0 = 0 := map_zero _
theorem inSix_one : inSix 1 = 1 := map_one _
theorem nodes_Six : Nodes nodeSix := fun m hm m' hm' h => by
  have p : 15 < wideP := by decide
  have := (isUnit_sub_P (hm.trans p) (hm'.trans p) h).map (AdjoinRoot.of (X ^ 6 - C 7))
  rwa [map_sub, map_natCast, map_natCast] at this

theorem sixFrom_inj {a b : List ℕ} (ha : a.length = 6) (hb : b.length = 6) (ra : ∀ x ∈ a, x < wideP) (rb : ∀ x ∈ b, x < wideP)
    (h : sixFrom a = sixFrom b) : a = b := by
  have z := coeffs_zero monic_Six degree_Six (fun i => ((a[i]! : ℕ) : Fp) - (b[i]! : ℕ)) (by
    rw [sixFrom, sixFrom, ← sub_eq_zero, ← sum_sub_distrib] at h
    rw [← h]
    exact sum_congr rfl fun i _ => by rw [map_sub, map_natCast, map_natCast, sub_mul]; rfl)
  refine List.ext_getElem (ha.trans hb.symm) fun i h1 h2 => ?_
  have e := sub_eq_zero.1 (z i (ha ▸ h1))
  rw [getElem!_pos a i h1, getElem!_pos b i h2] at e
  exact cast_P_inj (ra _ (List.getElem_mem h1)) (rb _ (List.getElem_mem h2)) e
theorem sixFrom_onto (y : Six) : ∃ l : List ℕ, l.length = 6 ∧ (∀ x ∈ l, x < wideP) ∧ sixFrom l = y := by
  let b := AdjoinRoot.powerBasis' monic_Six
  have d : b.dim = 6 := degree_Six
  refine ⟨List.ofFn fun i : Fin 6 => (b.basis.repr y (i.cast d.symm)).val, by simp, fun x hx => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ZMod.val_lt _
  · conv_rhs => rw [← b.basis.sum_repr y, ← Fin.sum_congr' _ d.symm]
    rw [sixFrom, sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [getElem!_pos _ i.val (by simp), List.getElem_ofFn, PowerBasis.basis_eq_pow, Algebra.smul_def, ← inSix_nat, ZMod.natCast_zmod_val]
    rfl
theorem sixCoeffs_spec (y : Six) : (sixCoeffs y).length = 6 ∧ (∀ x ∈ sixCoeffs y, x < wideP) ∧ sixFrom (sixCoeffs y) = y :=
  Classical.epsilon_spec (sixFrom_onto y)
theorem sixCoeffs_sixFrom {l : List ℕ} (hl : l.length = 6) (h : ∀ x ∈ l, x < wideP) : sixCoeffs (sixFrom l) = l :=
  have s := sixCoeffs_spec (sixFrom l)
  sixFrom_inj s.1 hl s.2.1 h s.2.2
theorem elSix_eq (a : Array U64 6#usize) : elSix a = sixFrom (nats a.val) :=
  sum_congr rfl fun i _ => by rw [inSix_resP, Residue.nats_get]
theorem natsP_lt {l : List U64} (h : RedP l) : ∀ x ∈ nats l, x < wideP := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h y hy
theorem redP_of_nats {l : List U64} (h : ∀ x ∈ nats l, x < wideP) : RedP l := fun x hx => h _ (List.mem_map.2 ⟨x, hx, rfl⟩)
theorem nats_length_Six (a : Array U64 6#usize) : (nats a.val).length = 6 := (nats_length _).trans a.property
theorem sixCoeffs_elSix (a : Array U64 6#usize) (h : RedP a.val) : sixCoeffs (elSix a) = nats a.val := by
  rw [elSix_eq]; exact sixCoeffs_sixFrom (nats_length_Six a) (natsP_lt h)
theorem elSix_inj (a b : Array U64 6#usize) (ha : RedP a.val) (hb : RedP b.val) (e : elSix a = elSix b) : a = b := by
  have e : nats a.val = nats b.val := by rw [← sixCoeffs_elSix a ha, e, sixCoeffs_elSix b hb]
  exact Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) e)
theorem redP_get {l : List U64} (h : RedP l) (i : ℕ) : (l[i]!).val < wideP := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; exact wideP_pos
theorem redP_of {l : List U64} (h : ∀ i < l.length, (l[i]!).val < wideP) : RedP l := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [getElem!_pos l i hi] at this
theorem isSix_of {r : Array U64 6#usize} {y : Six} (c : ℕ → Fp) (h : ∀ i < 6, IsP r.val[i]! (c i))
    (e : ∑ i ∈ range 6, inSix (c i) * genS ^ i = y) : IsSix r y :=
  ⟨redP_of fun i hi => (h i (by simpa using hi)).1, e ▸ sum_congr rfl fun i hi => by rw [(h i (mem_range.1 hi)).2]⟩
theorem isP_self {a : U64} (h : a.val < wideP) : IsP a (resP a) := ⟨h, rfl⟩
theorem isP_of_val {a : U64} {n : ℕ} (h : a.val = n) (hn : n < wideP) : IsP a (n : Fp) := ⟨h ▸ hn, by rw [resP, h]⟩
theorem isP_mod {a : U64} {n : ℕ} (h : a.val = n % wideP) : IsP a (n : Fp) :=
  ⟨h ▸ Nat.mod_lt _ wideP_pos, by rw [resP, h, ZMod.natCast_mod]⟩
theorem _root_.Refine.SeedEngine.IsP.val {a : U64} {y : Fp} (h : IsP a y) : a.val = y.val := by rw [← h.2, resP, ZMod.val_natCast, Nat.mod_eq_of_lt h.1]
theorem isSix_self {a : Array U64 6#usize} (h : RedP a.val) : IsSix a (elSix a) := ⟨h, rfl⟩

theorem primeFields_holds : PrimeFields := by
  refine ⟨wideP_prime, by decide, by decide, isField_Six, card_Six, genS_pow, nodes_Six, fun n hn => ?_, sixCoeffs_spec, elSix_eq,
    sixCoeffs_elSix, elSix_inj⟩
  have p : 33 < wideP := by decide
  exact ⟨⟨fun j => pointP j, fun j l ne => isUnit_sub_P (by omega) (by omega) fun e => ne (Fin.ext (Nat.succ_injective e))⟩, fun _ => rfl⟩

end Refine.SeedEngine.Proof
