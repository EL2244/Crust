import Refine.NunatakCores.Statement.Import
import Refine.NunatakCores.Proof.Keys.Write
import Mathlib.LinearAlgebra.Lagrange
/-! # The points of f + 1 holders give the values back -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

open Keys Polynomial in
theorem rebuild {R : Type} [CommRing R] (hR : IsField R) (x : ℕ → R) (z a : R) (c : ℕ → R) {S f : ℕ} (hx : Set.InjOn x (members S))
    (hf : f < (members S).card) : ∑ j ∈ members S, weight x z S j * valueAt f a c (x j - z) = a := by
  let _ := hR.toField
  let P : R[X] := C a + ∑ d ∈ Finset.range f, C (c d) * (X - C z) ^ (f - d)
  have ev (y : R) : P.eval y = valueAt f a c (y - z) := by simp [P, valueAt, eval_finsetSum]
  have deg : P.degree < (members S).card := by
    refine lt_of_le_of_lt (b := (f : WithBot ℕ)) ?_ (by exact_mod_cast hf)
    refine (degree_add_le ..).trans (max_le (degree_C_le.trans (by simp)) ((degree_sum_le ..).trans (Finset.sup_le fun d _ => ?_)))
    refine (degree_mul_le ..).trans ((add_le_add degree_C_le (degree_pow_le ..)).trans ?_)
    rw [degree_X_sub_C, zero_add, nsmul_one]
    exact_mod_cast Nat.sub_le f d
  have e := congrArg (eval z) (Lagrange.eq_interpolate hx deg)
  rw [ev, sub_self, valueAt, Finset.sum_eq_zero fun d hd => by rw [zero_pow (by have := Finset.mem_range.1 hd; omega), mul_zero], add_zero] at e
  refine Eq.trans ?_ e.symm
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, ev, mul_comm, weight, Lagrange.basis, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  simp [Lagrange.basisDivisor, mul_comm]

open Keys in
theorem rebuilds_holds : Rebuilds := by
  refine ⟨fun p h S hS hf => ?_, fun owner setup sk t D j sh h => ?_⟩
  · obtain ⟨-, n31, s1, -, dg, -⟩ := sizes h
    have lt {j : ℕ} (hj : j ∈ members S) : j < p.n.val := by
      by_contra c
      have := Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
      simp [(mem_members.1 hj).2] at this
    refine ⟨fun a c => ?_, fun s a c => rebuild isField_K _ _ a c (fun j hj l hl e => ?_) hf⟩
    · have := rebuild (Field.toIsField Fq) pointQ 0 a c (S := S) (fun j hj l hl e => ?_) hf
      · simpa only [sub_zero] using this
      · have a := lt hj
        have b := lt hl
        have := (ZMod.natCast_eq_natCast_iff' ..).1 e
        rw [Nat.mod_eq_of_lt (by show _ < 8380417; omega), Nat.mod_eq_of_lt (by show _ < 8380417; omega)] at this
        omega
    · have a := lt hj
      have b := lt hl
      have := inE_inj h.degree.1 (a := j + 1) (b := l + 1) (by omega) (by omega) e
      omega
  · have cut : bodyOf (sentString sh (read t 0 64)) = dealtString sh (read t 0 64) := ended_cut ..
    rw [Untorn, cut]
    refine ⟨rfl, ?_⟩
    have lg := groupBytes_length h.fit.group
    have lt : (read t 0 64).length = 64 := by simp [Mldsa.read]
    have me : sh.me.val < 256 := by have := h.fit.me; have := (sizes h.fit.group.row).2.1; omega
    have e : ((dealtString sh (read t 0 64)).drop 4581).take 64 = read t 0 64 := by
      rw [dealtString, List.append_assoc, List.drop_left' (by simp [lg]), List.take_left' lt]
    refine ⟨h.fit, h.me, ⟨rfl, rfl, ?_, by rw [e]; exact h.kid⟩, by simp [dealtString, lg, lt]; omega, by rw [e]⟩
    rw [dealtString, List.append_assoc, List.append_assoc, List.getElem!_eq_getElem?_getD, List.getElem?_append_right lg.le, lg, ← h.me]
    simp [le, Fin.ofNat, Nat.mod_eq_of_lt me]

end Refine.NunatakCores.Proof
