import Aggregate.Inner.Proof.RingCheckBase.Words
import Aggregate.Inner.Proof.Verifier.Step

open Finset Polynomial
open scoped Classical

namespace Aggregate.Iop.Inner.Prog

open Aggregate.Iop.Inner.Step

theorem root_nine (π : Fin 2) : (AdjoinRoot.root (X ^ 9 - C 2 : (ZMod (prime π))[X])) ^ 9 = 2 := by
  have h := AdjoinRoot.eval₂_root (X ^ 9 - C 2 : (ZMod (prime π))[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  rw [h]
  exact map_ofNat _ 2

theorem inF_inj (π : Fin 2) {u v : ℕ → ℕ} (h : inF π u = inF π v) {t : ℕ} (ht : t < 9) :
    u t ≡ v t [MOD prime π] := by
  let f : (ZMod (prime π))[X] := ∑ i ∈ range 9, C ((u i : ZMod (prime π)) - v i) * X ^ i
  have h0 : AdjoinRoot.mk (X ^ 9 - C 2 : (ZMod (prime π))[X]) f = 0 := by
    simp only [f, map_sum, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_sub,
      map_natCast, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 h
  have hd : f.natDegree < (X ^ 9 - C 2 : (ZMod (prime π))[X]).natDegree := by
    rw [natDegree_X_pow_sub_C]
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hi))
  have hf : f = 0 := eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.1 h0) hd
  have := congrArg (coeff · t) hf
  simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, ht, if_true,
    coeff_zero] at this
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (sub_eq_zero.1 this)

theorem prime_pos (π : Fin 2) : 0 < prime π := (prime_prime π).pos

theorem exists_small (π : Fin 2) (x : F π) : ∃ c : ℕ → ℕ, (∀ t, c t < prime π) ∧ inF π c = x := by
  obtain ⟨c, -, rfl⟩ := FrontProof.exists_coords π x
  refine ⟨fun t => c t % prime π, fun t => Nat.mod_lt _ (prime_pos π), sum_congr rfl fun t _ => ?_⟩
  congr 1
  conv_rhs => rw [← Nat.mod_add_div (c t) (prime π), Nat.cast_add, Nat.cast_mul, cast_prime,
    zero_mul, add_zero]

noncomputable def coords (π : Fin 2) (x : F π) : ℕ → ℕ := (exists_small π x).choose

theorem coords_lt (π : Fin 2) (x : F π) (t : ℕ) : coords π x t < prime π :=
  (exists_small π x).choose_spec.1 t

theorem inF_coords (π : Fin 2) (x : F π) : inF π (coords π x) = x := (exists_small π x).choose_spec.2

theorem coords_zero (π : Fin 2) {t : ℕ} (ht : t < 9) : coords π 0 t = 0 := by
  have h := inF_inj π ((inF_coords π 0).trans (inF_zero π).symm) ht
  exact Nat.eq_zero_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.1 h) (coords_lt π 0 t)

theorem lift_row (π : Fin 2) {u w τ : ℕ → ℕ} (h : inF π u = inF π τ + inF π w) {t : ℕ} (ht : t < 9)
    (hτ : τ t < prime π) (hw : w t ≤ u t) : u t = τ t + prime π * ((u t - w t) / prime π) + w t := by
  have h1 := inF_inj π (h.trans (inF_add π τ w).symm) ht
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hw
  rw [hd, add_comm (τ t)] at h1
  have h2 : d % prime π = τ t := by
    rw [show d % prime π = τ t % prime π from Nat.ModEq.add_left_cancel' _ h1, Nat.mod_eq_of_lt hτ]
  have h3 := Nat.mod_add_div d (prime π)
  rw [hd, Nat.add_sub_cancel_left, ← h2, h3, add_comm]

theorem shift_ring {R : Type} [CommRing R] (c : ℕ → R) (θ : R) {v : ℕ} (hv : v < 9) :
    ∑ t ∈ range 9, (if v ≤ t then c (t - v) else 2 * c (t + 9 - v)) * θ ^ t =
      θ ^ v * ∑ t ∈ range 9, c t * θ ^ t -
        (∑ t ∈ range v, c (t + 9 - v) * θ ^ t) * (θ ^ 9 - 2) := by
  interval_cases v <;> norm_num [sum_range_succ] <;> ring

theorem inF_shift (π : Fin 2) (τ : ℕ → ℕ) {v : ℕ} (hv : v < 9) :
    inF π (fun t => if v ≤ t then τ (t - v) else 2 * τ (t + 9 - v)) =
      AdjoinRoot.root _ ^ v * inF π τ := by
  have h := shift_ring (fun t => (τ t : F π)) (AdjoinRoot.root _) hv
  rw [root_nine, sub_self, mul_zero, sub_zero] at h
  refine Eq.trans (sum_congr rfl fun t _ => ?_) h
  by_cases hh : v ≤ t <;> simp only [hh, if_true, if_false, Nat.cast_mul, Nat.cast_ofNat]

def hw (le g e w h : ℕ) : ℕ := 16 * (2 ^ le * g + e) + (2 * w + h)

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) (b : Tab K) (π : Fin 2)

theorem limbAt_hw {g e w h : ℕ} (he : e < 2 ^ M.le) (hw' : w < 8) (hh : h < 2) :
    M.limbAt b π (hw M.le g e w h) = limb M.β (M.c3 b π g e w) h := by
  have e1 : hw M.le g e w h / 16 = 2 ^ M.le * g + e := by unfold hw; omega
  have e2 : hw M.le g e w h / 2 % 8 = w := by unfold hw; omega
  have e3 : hw M.le g e w h % 2 = h := by unfold hw; omega
  unfold Rm.limbAt
  rw [e1, e2, e3, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt he, Nat.mul_add_mod,
    Nat.mod_eq_of_lt he, add_zero]

theorem base_row {a : ℕ} (ha : a < 2 ^ M.lr) : inF π (M.baseVec b π a) = M.value b π a := by
  unfold Rm.baseVec Rm.value
  simp only [if_pos ha]

variable {M}

theorem lt_none {ρ : ℕ} (h : ∀ i < 32, M.gamma (32 * ρ + i) = none) :
    M.ltVec b π ρ = fun _ => 0 := by
  funext t
  exact sum_eq_zero fun i hi => by rw [h i (mem_range.1 hi)]

theorem limb_lt (β : Module.Basis (Fin 64) (ZMod 2) K) (w : K) (h : ℕ) : limb β w h < 2 ^ 23 :=
  Nat.mod_lt _ (by norm_num)

theorem cell_le (hM : M.Ok) (c t : ℕ) : M.cellVec b π c t ≤ 16 * 2 ^ 47 := by
  unfold Rm.cellVec
  refine (sum_le_card_nsmul _ _ (2 ^ 47) fun j _ => ?_).trans (by simp)
  split
  · rename_i x y hx _
    have h1 := (limb_lt M.β (M.c3 b π (y / 16 / 2 ^ M.le) (y / 16 % 2 ^ M.le) (y / 2 % 8)) (y % 2)).le
    have h2 : M.baseVec b π x t ≤ 2 ^ 24 := by
      have hτ : ∀ a u, M.tau b π a u < 2 ^ 23 := fun _ _ => limb_lt _ _ _
      have hn := (hM.ranges.2.2 _ _ hx).2
      unfold Rm.baseVec
      simp only
      split_ifs with p1 p2
      · exact (hτ _ _).le.trans (by norm_num)
      · exact absurd ⟨not_lt.1 p1, by rwa [pow_succ, mul_two] at p2⟩ hn
      · exact (hτ _ _).le.trans (by norm_num)
      · have := hτ (M.mult + x % 2 ^ M.lm) (t + 9 - (x / 2 ^ M.lm + 1 - 2 ^ (M.hb + 1))); omega
      · exact Nat.zero_le _
    exact (Nat.mul_le_mul h1 h2).trans (by norm_num)
  · exact Nat.zero_le _

theorem lt_le (hM : M.Ok) (ρ t : ℕ) : M.ltVec b π ρ t ≤ 2 ^ 56 := by
  unfold Rm.ltVec
  refine (sum_le_card_nsmul _ _ (16 * 2 ^ 47) fun j _ => ?_).trans (by simp)
  split
  · exact cell_le b π hM _ _
  · exact Nat.zero_le _

theorem factors_le (r : ℕ → ℕ) (m : ℕ) : ((factors 1 m).map fun f => 2 ^ f.2 * r f.1).sum ≤
    ((factors 0 m).map fun f => 2 ^ f.2 * r f.1).sum := by
  rcases lt_or_ge m 28 with h | h
  · interval_cases m <;> simp [factors, List.range_succ] <;> omega
  · simp [factors_none h]

theorem list_le (r : ℕ → ℕ) {B : ℕ} (h : ∀ x, r x ≤ B) : ∀ L : List (ℕ × ℕ),
    (L.map fun f => 2 ^ f.2 * r f.1).sum ≤ (L.map fun f => 2 ^ f.2).sum * B
  | [] => by simp
  | f :: L => by
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (Nat.mul_le_mul_left _ (h _)) (list_le r h L)

variable (a : Tab K)

theorem link_le (ρ t : ℕ) : M.linkVec a b π 1 ρ t ≤ M.linkVec a b π 0 ρ t :=
  factors_le (fun x => M.rootVec a b π x (ρ % 64) t) _

end Aggregate.Iop.Inner.Prog
