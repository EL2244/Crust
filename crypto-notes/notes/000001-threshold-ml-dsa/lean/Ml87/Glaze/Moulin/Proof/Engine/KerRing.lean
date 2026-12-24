import Ml87.Glaze.Moulin.Proof.Engine.FactsStrandRing
import Moulin.Proof.Engine.KerLat
-- A copy of `Moulin.Proof.Engine.KerRing`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Ker
open Classical Finset Module
variable {d N B : ℕ} (hd : d ∣ 16384)

theorem isDomain_O : IsDomain O := by
  have h (n m : ℕ) (e : m = 2 ^ n) : Prime (cyc m) := by
    have : cyc m = Polynomial.cyclotomic (2 ^ (n + 1)) ℤ := by
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, e]
      simp [cyc, Finset.sum_range_succ, add_comm]
    exact this ▸ (Polynomial.cyclotomic.irreducible (by positivity)).prime
  exact AdjoinRoot.isDomain_of_prime (h 14 _ (by norm_num))
def sub : Subring O where
  carrier := {x | In d x}
  mul_mem' := In.mul hd
  one_mem' := In_one hd
  add_mem' := In.add hd
  zero_mem' := In_zero hd
  neg_mem' := In.neg hd
instance : IsDomain (sub hd) := have := isDomain_O; inferInstance

include hd in
theorem d_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by norm_num)
include hd in
theorem mul_lt (i : Fin (16384 / d)) : d * i < 16384 := by
  have h := Nat.mul_lt_mul_of_pos_left i.2 (d_pos hd)
  rwa [Nat.mul_div_cancel' hd] at h
include hd in
theorem co_off {x : O} (hx : In d x) {i : ℕ} (h : ¬ (d ∣ i ∧ i < 16384)) : co x i = 0 := by
  by_cases hi : i < 16384
  · exact (In_iff hd).1 hx i fun h' => h ⟨h', hi⟩
  · exact co_eq_zero x (not_lt.1 hi)
include hd in
theorem exists_of {i : ℕ} (h : d ∣ i ∧ i < 16384) : ∃ j : Fin (16384 / d), i = d * j := by
  obtain ⟨⟨k, rfl⟩, hk⟩ := h
  refine ⟨⟨k, ?_⟩, rfl⟩
  rw [Nat.lt_div_iff_mul_lt' hd]; exact hk
include hd in
theorem forall_co {x : O} (hx : In d x) (P : ℤ → Prop) (h0 : P 0) :
    (∀ i, P (co x i)) ↔ ∀ j : Fin (16384 / d), P (co x (d * j)) := by
  refine ⟨fun h j => h _, fun h i => ?_⟩
  by_cases hi : d ∣ i ∧ i < 16384
  · obtain ⟨j, rfl⟩ := exists_of hd hi; exact h j
  · rw [co_off hd hx hi]; exact h0
include hd in
theorem sum_co {x : O} (hx : In d x) (f : ℤ → ℤ) (h0 : f 0 = 0) :
    ∑ i ∈ range 16384, f (co x i) = ∑ j : Fin (16384 / d), f (co x (d * j)) := by
  have hd0 := d_pos hd
  rw [Fin.sum_univ_eq_sum_range (fun j => f (co x (d * j)))]
  refine .trans (.symm ?_) (Finset.sum_map (range (16384 / d)) ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩
    fun i => f (co x i))
  refine Finset.sum_subset (fun i hi => ?_) (fun i hi hn => ?_)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    rw [Finset.mem_range] at hj ⊢
    simpa using mul_lt hd ⟨j, hj⟩
  · rw [co_off hd hx fun h => hn ?_, h0]
    obtain ⟨j, rfl⟩ := exists_of hd h
    exact Finset.mem_map.2 ⟨j, Finset.mem_range.2 j.2, rfl⟩

def coords : sub hd ≃ₗ[ℤ] (Fin (16384 / d) → ℤ) where
  toFun x j := co x (d * j)
  invFun v := ⟨poly d (nth v), In_poly hd _⟩
  map_add' x y := by ext j; simp [co_add]
  map_smul' a x := by ext j; exact co_smul a x _
  left_inv x := by
    apply Subtype.ext
    refine ext_co fun i _ => ?_
    simp only [co_poly]
    split_ifs with h
    · obtain ⟨j, hj⟩ := exists_of hd ⟨h.1, by omega⟩
      subst hj
      simp [nth, Nat.mul_div_cancel_left _ (d_pos hd), j.2]
    · exact (co_off hd x.2 fun h' => h ⟨h'.1, (Nat.div_lt_div_of_lt_of_dvd hd h'.2)⟩).symm
  right_inv v := by
    ext j
    simp [co_poly, nth, Nat.mul_div_cancel_left _ (d_pos hd), j.2]
def basis : Basis (Fin (16384 / d)) ℤ (sub hd) := Basis.ofEquivFun (coords hd)
theorem basis_repr (x : sub hd) (i : Fin (16384 / d)) : (basis hd).repr x i = co x (d * i) := by
  simp [basis, coords]
theorem basis_val (i : Fin (16384 / d)) : (basis hd i : O) = Z ^ (d * i) := by
  rw [basis, Basis.coe_ofEquivFun]
  refine ext_co fun k hk => ?_
  change co (poly d (nth (Pi.single i 1))) k = _
  rw [co_poly, co_Z_pow (mul_lt hd i)]
  split_ifs with h h' h'
  · subst h'
    simp [nth, Nat.mul_div_cancel_left _ (d_pos hd), i.2]
  · obtain ⟨j, rfl⟩ := exists_of hd ⟨h.1, hk⟩
    have hj : j ≠ i := fun e => h' (by rw [e])
    simp [nth, Nat.mul_div_cancel_left _ (d_pos hd), j.2, hj]
  · exact absurd ⟨Dvd.intro _ h'.symm, by rw [h', Nat.mul_div_cancel_left _ (d_pos hd)]; exact i.2⟩ h
  · rfl
theorem sqLen_eq (x : sub hd) : sqLen (basis hd) x = lenSq x := by
  rw [sqLen, lenSq, sum_co hd x.2 (· ^ 2) (by simp)]
  simp [basis_repr]
theorem lenSq_Z_pow_mul {k : ℕ} (hk : k < 16384) (x : O) : lenSq (Z ^ k * x) = lenSq x := by
  unfold lenSq
  rw [Finset.sum_range (fun i => co (Z ^ k * x) i ^ 2), Finset.sum_range (fun i => co x i ^ 2),
    ← Equiv.sum_comp (Equiv.addRight (⟨k, hk⟩ : Fin 16384))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight]
  rw [co_Z_pow_mul hk.le x (Fin.is_lt _), Fin.val_add]
  have hi := i.2
  dsimp only
  split_ifs with h
  · congr 2; omega
  · rw [neg_sq]; congr 2; omega
theorem turns : Turns (basis hd) := by
  intro y j
  rw [sqLen_eq, sqLen_eq, Subring.coe_mul, basis_val, mul_comm, lenSq_Z_pow_mul (mul_lt hd j)]
theorem box_iff (x : sub hd) : Box (basis hd) B x ↔ size x ≤ B := by
  rw [size_le_iff, forall_co hd x.2 (fun c => c.natAbs ≤ B) (by simp)]
  simp [Box, basis_repr]
theorem null_iff (x : sub hd) : Null (basis hd) N x ↔ cen N x = 0 := by
  have : cen N x = 0 ↔ ∀ i, (N : ℤ) ∣ co x i := by
    constructor
    · intro h i
      by_cases hi : i < 16384
      · have := congrArg (co · i) h
        simp only [cen, co_onCo, if_pos hi, co_zero, ZMod.valMinAbs_eq_zero] at this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
      · rw [co_eq_zero x (not_lt.1 hi)]; exact dvd_zero _
    · intro h
      refine ext_co fun i hi => ?_
      simp only [cen, co_onCo, if_pos hi, co_zero, ZMod.valMinAbs_eq_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i)
  rw [this, forall_co hd x.2 (fun c => (N : ℤ) ∣ c) (dvd_zero _)]
  simp [Null, basis_repr]
theorem ofFin_val (a : Fin (16384 / d) → Fin N) :
    ((ofFin (basis hd) a : sub hd) : O) = poly d (nth fun i => ((a i).val : ℤ)) := by
  rw [ofFin, poly, ← Fin.sum_univ_eq_sum_range (fun i => nth (fun i => ((a i).val : ℤ)) i • Z ^ (d * i))]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basis_val]
  simp [nth, i.2]
end Moulin.Engine.Ker
