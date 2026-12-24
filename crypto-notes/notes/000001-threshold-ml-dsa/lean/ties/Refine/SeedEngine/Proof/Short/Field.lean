import Refine.SeedEngine.Statement.ShortRing
import Refine.SeedEngine.Proof.Fields
import Refine.SeedEngine.Proof.Short.FieldCalc
import Mathlib.FieldTheory.Finite.Extension
/-! # The check ring modulo p is a field -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Finset Polynomial _root_.SeedEngine

instance primeS : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
theorem Rabin.monic_P : (X ^ 26 - X - C 9 : Fs[X]).Monic := by monicity!
theorem Rabin.degree_P : (X ^ 26 - X - C 9 : Fs[X]).natDegree = 26 := by compute_degree!
theorem Rabin.card_P26 : Nat.card P26 = 1021 ^ 26 := by rw [Rings.card_adjoin Rabin.monic_P, Rabin.degree_P, Nat.card_zmod]
theorem genP_pow : genP ^ 26 = genP + 9 := by
  have root := AdjoinRoot.eval₂_root (X ^ 26 - X - C 9 : Fs[X])
  rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, map_ofNat] at root
  exact sub_eq_iff_eq_add'.1 (sub_eq_zero.1 root)
theorem Rabin.inP_nat (n : ℕ) : inP (n : Fs) = (n : P26) := map_natCast _ _
theorem Rabin.cast_p_zero : ((1021 : ℕ) : P26) = 0 := by rw [← Rabin.inP_nat, ZMod.natCast_self]; exact map_zero _
theorem Rabin.cast_p_inj {a b : ℕ} (ha : a < 1021) (hb : b < 1021) (e : (a : Fs) = b) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
theorem Rabin.isUnit_sub_p {a b : ℕ} (ha : a < 1021) (hb : b < 1021) (h : a ≠ b) : IsUnit ((a : Fs) - b) :=
  (sub_ne_zero.2 fun e => h (Rabin.cast_p_inj ha hb e)).isUnit
theorem pOf_eq (l : List ℕ) : pOf l = ∑ i ∈ range l.length, ((l[i]! : ℕ) : P26) * genP ^ i := by
  rw [pOf, List.mapIdx_eq_ofFn, List.sum_ofFn, sum_range]
  exact sum_congr rfl fun i _ => by simp
theorem pOf_inj {a b : List ℕ} (ha : a.length = 26) (hb : b.length = 26) (ra : ∀ x ∈ a, x < 1021) (rb : ∀ x ∈ b, x < 1021)
    (h : pOf a = pOf b) : a = b := by
  have z := Rings.coeffs_zero Rabin.monic_P Rabin.degree_P (fun i => ((a[i]! : ℕ) : Fs) - (b[i]! : ℕ)) (by
    rw [pOf_eq, pOf_eq, ha, hb, ← sub_eq_zero, ← sum_sub_distrib] at h
    rw [← h]
    exact sum_congr rfl fun i _ => by rw [map_sub, map_natCast, map_natCast, sub_mul]; rfl)
  refine List.ext_getElem (ha.trans hb.symm) fun i h1 h2 => ?_
  have e := sub_eq_zero.1 (z i (ha ▸ h1))
  rw [getElem!_pos a i h1, getElem!_pos b i h2] at e
  exact Rabin.cast_p_inj (ra _ (List.getElem_mem h1)) (rb _ (List.getElem_mem h2)) e
/-- Each element has 26 coefficients. -/
theorem pCoeffs_spec (y : P26) : (pCoeffs y).length = 26 ∧ (∀ x ∈ pCoeffs y, x < 1021) ∧ pOf (pCoeffs y) = y := by
  refine Classical.epsilon_spec (p := fun l : List ℕ => l.length = 26 ∧ (∀ x ∈ l, x < 1021) ∧ pOf l = y) ?_
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  have hd : (g %ₘ (X ^ 26 - X - C 9)).natDegree < 26 := by
    have := natDegree_modByMonic_lt g Rabin.monic_P (fun e => by have := Rabin.degree_P; rw [e, natDegree_one] at this; omega)
    rwa [Rabin.degree_P] at this
  refine ⟨(List.range 26).map fun i => ((g %ₘ (X ^ 26 - X - C 9)).coeff i).val, by simp, fun x hx => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ZMod.val_lt _
  · have e : AdjoinRoot.mk (X ^ 26 - X - C 9) g = AdjoinRoot.mk (X ^ 26 - X - C 9 : Fs[X]) (g %ₘ (X ^ 26 - X - C 9)) := by
      conv_lhs => rw [← modByMonic_add_div g (X ^ 26 - X - C 9)]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [e, ← AdjoinRoot.aeval_eq, aeval_eq_sum_range' hd, pOf_eq, List.length_map, List.length_range]
    refine sum_congr rfl fun i hi => ?_
    rw [getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range, ← Rabin.inP_nat, ZMod.natCast_zmod_val, Algebra.smul_def]
    rfl
theorem Rabin.nats_ltP {l : List Aeneas.Std.U32} (h : RedS l) : ∀ x ∈ Rust.nats l, x < 1021 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h y hy
theorem elP_inj {a b : Aeneas.Std.Array Aeneas.Std.U32 26#usize} (ha : RedS a.val) (hb : RedS b.val) (h : elP a = elP b) : a = b := by
  have e : Rust.nats a.val = Rust.nats b.val :=
    pOf_inj ((Rust.nats_length _).trans a.property) ((Rust.nats_length _).trans b.property) (Rabin.nats_ltP ha) (Rabin.nats_ltP hb) h
  exact Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ => Aeneas.Std.UScalar.eq_of_val_eq) e)

/-- An irreducible factor has a degree that divides 26 and neither 13 nor 2. -/
theorem Rabin.irreducible_P : Irreducible (X ^ 26 - X - C 9 : Fs[X]) := by
  obtain ⟨all, h13, h2⟩ := Rabin.rabin Rabin.cast_p_zero genP_pow
  obtain ⟨g, hg, gf⟩ := exists_irreducible_of_natDegree_pos (f := (X ^ 26 - X - C 9 : Fs[X])) (by rw [Rabin.degree_P]; norm_num)
  have mk : ∀ n : ℕ, AdjoinRoot.mk (X ^ 26 - X - C 9 : Fs[X]) (X ^ Nat.card Fs ^ n - X) = genP ^ 1021 ^ n - genP := fun n => by
    rw [Nat.card_zmod, map_sub, map_pow, AdjoinRoot.mk_X]; rfl
  have no : ∀ n : ℕ, IsUnit (genP ^ 1021 ^ n - genP) → ¬ g.natDegree ∣ n := fun n u d => by
    obtain ⟨v, hv⟩ := u.exists_right_inv
    obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective v
    rw [← mk, ← map_mul, ← map_one (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk] at hv
    have d1 := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 d).mul_right w
    exact hg.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub d1 (gf.trans hv)))
  have d : g.natDegree ∣ 26 :=
    hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (gf.trans (AdjoinRoot.mk_eq_zero.1 (by rw [mk, all, sub_self])))
  have e : g.natDegree = 26 := by
    have n13 := no 13 h13
    have n2 := no 2 h2
    have := Nat.le_of_dvd (by norm_num) d
    generalize g.natDegree = k at *
    interval_cases k <;> simp_all
  exact (associated_of_dvd_of_natDegree_le gf Rabin.monic_P.ne_zero (by rw [e, Rabin.degree_P])).irreducible hg
theorem isField_P26 : IsField P26 :=
  haveI := Fact.mk Rabin.irreducible_P
  Field.toIsField (AdjoinRoot (X ^ 26 - X - C 9 : Fs[X]))
theorem Rabin.nodes_P : Nodes nodeP := fun m hm m' hm' h => by
  have := (Rabin.isUnit_sub_p (hm.trans (by norm_num)) (hm'.trans (by norm_num)) h).map (AdjoinRoot.of (X ^ 26 - X - C 9 : Fs[X]))
  rwa [map_sub, map_natCast, map_natCast] at this
theorem Rabin.pCoeffs_pOf {l : List ℕ} (hl : l.length = 26) (h : ∀ x ∈ l, x < 1021) : pCoeffs (pOf l) = l :=
  have := pCoeffs_spec (pOf l)
  pOf_inj this.1 hl this.2.1 h this.2.2
theorem faithfulP_holds : FaithfulP := fun a h => Rabin.pCoeffs_pOf ((Rust.nats_length _).trans a.property) (Rabin.nats_ltP h)
theorem fieldP_holds : FieldP := ⟨isField_P26, Rabin.card_P26, Rabin.nodes_P, fun n hn =>
  ⟨⟨fun j => pointS j, fun j l ne => Rabin.isUnit_sub_p (by omega) (by omega) fun e => ne (Fin.ext (Nat.succ_injective e))⟩, fun _ => rfl⟩⟩

end Refine.SeedEngine.Proof
