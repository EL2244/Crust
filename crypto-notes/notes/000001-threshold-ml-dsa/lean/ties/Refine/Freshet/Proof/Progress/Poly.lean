import Refine.Freshet.Statement.Progress
import Refine.Freshet.Proof.Base
/-! # Interpolation in the lock's field -/
noncomputable section
namespace Refine.Freshet.Progress
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut lagrange points)
variable [Lock] {O : Oracles} {s : Setting}

/-- Values mod q, carried into the lock's field by a map of rings. -/
def intoF : Fq →+* F := haveI : CharP F q := Lock.root.char; ZMod.castHom (dvd_refl q) F
theorem intoF_eq (a : Fq) : (a.val : F) = intoF a := by
  conv_rhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
theorem party_inj {a b : ℕ} (ha : a ≤ 128) (hb : b ≤ 128) (e : (a : F) = b) : a = b := by
  haveI : CharP F 8380417 := Lock.root.char
  exact CharP.natCast_injOn_Iio F 8380417 (show a < _ by omega) (show b < _ by omega) e

/-- The polynomial with the coefficients u. -/
def coefs {n : ℕ} (u : Fin n → F) : F[X] := ∑ l, C (u l) * X ^ l.val
theorem coefs_degree {n : ℕ} (u : Fin n → F) : (coefs u).degree < n := degree_sum_fin_lt u
theorem coefs_eval {n : ℕ} (u : Fin n → F) (a : F) : (coefs u).eval a = ∑ l, u l * a ^ l.val := by
  simp only [coefs, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

/-- The weights carry the values of a polynomial of low degree from the points B to any point. -/
theorem carry_sum {B : List ℕ} (hB : B.Nodup) (hb : ∀ i ∈ B, i ≤ 128) {n : ℕ} (u : Fin n → F) (hn : n ≤ B.length) (v : List F)
    (hv : ∀ k < B.length, v[k]! = ∑ l, u l * (B[k]! : F) ^ l.val) (a : ℕ) :
    carry v (lagrange (points B) a) = ∑ l, u l * (a : F) ^ l.val := by
  have hp : ∀ i < B.length, (points B)[i]! = (B[i]! : Fq) := fun i hi => by simp [points, hi]
  have hl : (points B).length = B.length := List.length_map _
  have inj : Set.InjOn (fun k : ℕ => (B[k]! : F)) (Finset.range B.length) := fun i hi j hj e => by
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have := party_inj (hb _ (Refine.QuorumLock.get_mem hi)) (hb _ (Refine.QuorumLock.get_mem hj)) e
    rwa [getElem!_pos B i hi, getElem!_pos B j hj, hB.getElem_inj_iff] at this
  have e := Lagrange.eq_interpolate (f := coefs u) inj ((coefs_degree u).trans_le (by simpa using hn))
  rw [← coefs_eval, e, Lagrange.interpolate_apply, eval_finsetSum, carry, Refine.RangeKeys.lagrange_length, hl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [eval_mul, eval_C, coefs_eval, hv j hj, intoF_eq, lagrange, hl, Refine.RangeKeys.range_map_get _ hj, map_mul, map_inv₀,
    map_prod, map_prod, Lagrange.basis, eval_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun k hk => ?_)
  have hk := Finset.mem_range.1 (Finset.mem_erase.1 hk).2
  rw [hp j hj, hp k hk, map_sub, map_sub, map_natCast, map_natCast, map_natCast, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub,
    eval_X, eval_C, mul_comm]

/-- Two polynomials with n coefficients that agree at n parties agree at each number. -/
theorem sums_agree {n : ℕ} (u w : Fin n → F) {S : List ℕ} (hS : S.Nodup) (hb : ∀ i ∈ S, i ≤ 128) (hn : n ≤ S.length)
    (h : ∀ i ∈ S, ∑ l, u l * (i : F) ^ l.val = ∑ l, w l * (i : F) ^ l.val) (a : ℕ) :
    ∑ l, u l * (a : F) ^ l.val = ∑ l, w l * (a : F) ^ l.val := by
  have m := fun k (hk : k < S.length) => Refine.QuorumLock.get_mem hk
  rw [← carry_sum hS hb u hn (S.map fun i : ℕ => ∑ l, u l * (i : F) ^ l.val) (fun k hk => by simp [hk]),
    carry_sum hS hb w hn _ fun k hk => by rw [← h _ (m k hk)]; simp [hk]]

theorem valueAt_sum {p : List F} {n : ℕ} (h : p.length = n) (i : ℕ) : valueAt p i = ∑ e : Fin n, p[e.val]! * (i : F) ^ e.val := by
  rw [valueAt, h, Finset.sum_range]
theorem lockAt_row (c : Fin s.t → Fin (s.f + 1) → F) (a b : ℕ) :
    lockAt s c a b = ∑ e, (∑ l, c l e * (a : F) ^ l.val) * (b : F) ^ e.val := by
  rw [lockAt, Finset.sum_comm]; simp only [Finset.sum_mul]
theorem lockAt_column (c : Fin s.t → Fin (s.f + 1) → F) (a b : ℕ) :
    lockAt s c a b = ∑ l, (∑ e, c l e * (b : F) ^ e.val) * (a : F) ^ l.val := by
  simp only [lockAt, Finset.sum_mul, mul_right_comm]
theorem valueAt_row (c : Fin s.t → Fin (s.f + 1) → F) (a b : ℕ) :
    valueAt (.ofFn fun e => ∑ l, c l e * (a : F) ^ l.val) b = lockAt s c a b := by
  rw [valueAt_sum List.length_ofFn, lockAt_row]
  exact Finset.sum_congr rfl fun e _ => by rw [getElem!_pos _ _ (by simpa using e.isLt), List.getElem_ofFn]

theorem guess_length (x : Tally) (J : List ℕ) : (x.guess s J).length = s.f + 1 := by simp [Tally.guess]
/-- T true rows give the polynomial at zero. -/
theorem guess_true (hs : s.Ok) {x : Tally} {c : Fin s.t → Fin (s.f + 1) → F} {J : List ℕ} (hJ : J.Nodup) (hp : J ⊆ s.parties)
    (ht : s.t ≤ J.length) (h : ∀ j ∈ J, TrueRow s x c j) (i : ℕ) : valueAt (x.guess s J) i = lockAt s c 0 i := by
  rw [valueAt_sum (guess_length x J), lockAt_row]
  refine Finset.sum_congr rfl fun e _ => congrArg (· * _) ?_
  rw [Tally.guess, Refine.RangeKeys.range_map_get _ e.isLt, ← Nat.cast_zero]
  refine carry_sum hJ (fun j hj => (mem_parties.1 (hp hj)).2.trans hs.2) _ ht _ (fun k hk => ?_) 0
  obtain ⟨b, hb, r⟩ := h _ (Refine.QuorumLock.get_mem hk)
  rw [getElem!_pos J k hk] at hb r ⊢
  rw [getElem!_pos _ k (by simpa using hk), List.getElem_map, Option.mem_def.1 hb, Option.map_some, Option.getD_some, r,
    getElem!_pos _ _ (by simpa using e.isLt), List.getElem_ofFn]
/-- A polynomial that is true at more than f parties is true at each number. -/
theorem true_of_many (hs : s.Ok) {p : List F} (hp : p.length = s.f + 1) (c : Fin s.t → Fin (s.f + 1) → F) {S : List ℕ}
    (hS : S.Nodup) (sub : S ⊆ s.parties) (hn : s.f < S.length) (h : ∀ i ∈ S, valueAt p i = lockAt s c 0 i) (a : ℕ) :
    valueAt p a = lockAt s c 0 a := by
  simp only [valueAt_sum hp, lockAt_row] at h ⊢
  exact sums_agree _ _ hS (fun j hj => (mem_parties.1 (sub hj)).2.trans hs.2) hn h a

end Refine.Freshet.Progress
