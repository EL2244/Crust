import Refine.RimeEarned.Proof.Groups.Sets
import Refine.RimeEarned.Proof.Prime
/-! # The weight of a share and the scaled share -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
omit [rime_earned.Ext] in section
theorem prime_prime : Nat.Prime prime := by unfold prime; norm_num
theorem small_cast (u : Usize) (h : u.val ≤ 2 ^ 31) : (UScalar.hcast .I64 u).val = u.val := by
  rw [UScalar.hcast_val_eq]; exact Signed.b64 (by rw [abs_of_nonneg (by positivity)]; omega)
theorem small_cast32 (u : U32) (h : u.val < 2 ^ 31) : (UScalar.hcast .I32 u).val = u.val := by
  rw [UScalar.hcast_val_eq]; exact Signed.b32 (by rw [abs_of_nonneg (by positivity)]; omega)
theorem cast_of {r : ℕ} {a : ℤ} (h : (r : ℤ) = a % prime) : (r : ZMod prime) = a := by
  rw [← Int.cast_natCast, h, ZMod.intCast_mod]
theorem pow_inv (a : ZMod prime) : a ^ (prime - 2) = a⁻¹ := by
  haveI := Fact.mk prime_prime
  by_cases c : a = 0
  · rw [c, inv_zero, zero_pow (by unfold prime; norm_num)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show prime - 2 + 1 = prime - 1 by unfold prime; norm_num, ZMod.pow_card_sub_one_eq_one c]
theorem centred {a : ℕ} (h : a < prime) : ((a : ZMod prime).valMinAbs : ℤ) = ((a + 524286) % prime : ℕ) - 524286 := by
  have e : prime = 1048573 := rfl
  haveI : NeZero prime := ⟨by omega⟩
  rw [ZMod.valMinAbs_def_pos, ZMod.val_natCast, Nat.mod_eq_of_lt h]
  rw [e] at h ⊢
  split_ifs <;> omega
end
theorem sub_small (a b : I64) (h : -2 ^ 40 < a.val - b.val ∧ a.val - b.val < 2 ^ 40) : (a - b : Result I64) ⦃ r => r.val = a.val - b.val ⦄ := by
  step as ⟨r, hr⟩; exact hr
theorem weight_spec (set : Slice Usize) (i x : Usize) (hs : (nats set.val).Nodup ∧ ∀ u ∈ nats set.val, u < 32) (hi : i.val < 32) (hx : x.val ≤ 32) :
    groups.shamir.weight set i x ⦃ r => r.val < prime ∧ (r.val : ZMod prime) =
      (((nats set.val).erase i.val).map fun j : ℕ => ((j : ZMod prime) + 1 - x.val) * ((j : ZMod prime) - i.val)⁻¹).prod ⦄ := by
  haveI := Fact.mk prime_prime
  unfold groups.shamir.weight groups.shamir.weight_loop
  refine spec_bind (index_loop _ (fun k (y : U32 × U32) => (y.1.val : ZMod prime) * (y.2.val : ZMod prime)⁻¹ =
    ((((nats set.val).take k).filter (· != i.val)).map fun j : ℕ => ((j : ZMod prime) + 1 - x.val) * ((j : ZMod prime) - i.val)⁻¹).prod)
    (fun y : U32 × U32 => (y.1.val : ZMod prime) * (y.2.val : ZMod prime)⁻¹ =
    (((nats set.val).erase i.val).map fun j : ℕ => ((j : ZMod prime) + 1 - x.val) * ((j : ZMod prime) - i.val)⁻¹).prod)
    _ _ _ (by simp) (by simp) ?_ ?_) fun ⟨a, b⟩ h => ?_
  · rintro k it it' ⟨a, b⟩ hk en h
    have hk : k.val < set.val.length := by simpa using hk
    simp only [groups.shamir.weight_loop.body, en, bind_tc_ok, lift, uncurry_apply_pair]
    refine spec_bind (slice_index set k hk) fun u hu => ?_
    have eu : (nats set.val)[k.val]! = u.val := by rw [hu, Picks.size_get]
    have u32 : u.val < 32 := eu ▸ hs.2 _ (get_mem (by simpa using hk))
    rw [take_succ_get _ _ (by simpa using hk), eu, List.filter_append, List.map_append, List.prod_append, ← h]
    split_ifs with c
    · have c : u.val ≠ i.val := by scalar_tac
      have cx := small_cast x (by omega); have cu := small_cast u (by omega); have ci := small_cast i (by omega)
      refine spec_bind (slice_index set k hk) fun u' hu' => ?_
      obtain rfl : u' = u := hu'.trans hu.symm
      refine spec_bind (sub_small _ _ (by omega)) fun i5 e5 => spec_bind (sub_small _ _ (by simp; omega)) fun i6 e6 => ?_
      have e6 : i6.val = i5.val - 1 := e6
      refine spec_bind (reduce_signed_spec i6 (by rw [abs_lt]; omega)) fun i7 e7 => spec_bind (prime_mul_spec a i7) fun a' ha => ?_
      refine spec_bind (slice_index set k hk) fun u'' hu'' => ?_
      obtain rfl : u'' = u' := hu''.trans hu.symm
      refine spec_bind (sub_small _ _ (by omega)) fun i11 e11 => ?_
      refine spec_bind (reduce_signed_spec i11 (by rw [abs_lt]; omega)) fun i12 e12 => spec_bind (prime_mul_spec b i12) fun b' hb => ?_
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.filter_cons_of_pos (by simpa using c)]
      simp only [ha, hb, ZMod.natCast_mod, Nat.cast_mul, cast_of e7, cast_of e12, e6, e5, e11, cx, cu, ci, List.filter_nil, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv]
      push_cast
      rw [← neg_sub (u''.val : ZMod prime) i.val, inv_neg]; ring
    · have c : u.val = i.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
  · rintro it it' ⟨a, b⟩ en h
    simp only [groups.shamir.weight_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, List.take_of_length_le (by simp), hs.1.erase_eq_filter]⟩
  refine spec_bind (prime_inverse_spec b) fun v hv => spec_mono (prime_mul_spec a v) fun r hr => ⟨hr ▸ Nat.mod_lt _ prime_prime.pos, ?_⟩
  rw [hr, hv, ← h]
  simp [pow_inv]
theorem scaled_spec (share : Slice Poly) {n y} (h : Words n share.val y) (hn : n ≤ 15) (w : U32) :
    groups.shamir.scaled share w ⦃ r => Holds n r.val fun p => ((w.val : ZMod prime) * y p).valMinAbs ⦄ := by
  have := @usize_big
  have e : prime = 1048573 := rfl
  have ls : share.val.length = n := h.1
  unfold groups.shamir.scaled
  refine spec_bind (Signed.rows_spec _ (fun _ => rfl) _ _) fun v hv => ?_
  have hv : v.val.length = n := by simpa [ls] using hv
  step as ⟨o, ho⟩
  refine spec_bind prime_val fun i1 e1 => ?_
  step as ⟨i2, e2⟩
  step as ⟨half, e3⟩
  step as ⟨i4, e4⟩
  have e4 : i4.val = 256 * n := by simpa [ls] using e4
  have e3 : half.val = 524286 := by omega
  unfold groups.shamir.scaled_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec SignedPoly) => r.val.length = n ∧
    ∀ p < k, ((r.val[p / 256]!).val[p % 256]!).val = ((w.val : ZMod prime) * y p).valMinAbs) _ _ _ _ (by simp) ⟨ho ▸ hv, by simp⟩ ?_ ?_
  · rintro p it it' r hp en ⟨h1, h2⟩
    simp only [groups.shamir.scaled_loop.body, en, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    refine spec_bind (slice_index share a (by omega)) fun s hs => spec_bind (array_index s c (by show _ < 256; omega)) fun u hu => ?_
    have eu : (u.val : ℤ) = y p.val := by rw [hu, hs, ha, hc]; exact h.2 _ (by omega)
    refine spec_bind (prime_mul_spec u w) fun t ht => spec_bind (reduce_spec _) fun z hz => ?_
    have tl : t.val < prime := ht ▸ Nat.mod_lt _ (by omega)
    have hz : z.val = (t.val + 524286) % prime := by
      rw [hz, ← e3]; congr 1
      show (core.num.U32.wrapping_add t half).val = _
      rw [core.num.U32.wrapping_add_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
    have zl : z.val < prime := hz ▸ Nat.mod_lt _ (by omega)
    step as ⟨a', ha'⟩
    refine spec_bind (vec_mut r a' (by omega)) fun ⟨row, back⟩ ⟨hr, hback⟩ => ?_
    step as ⟨c', hc'⟩
    step as ⟨row', hrow⟩
    refine ⟨_, rfl, by rw [hback, List.length_set, h1], fun j hj => ?_⟩
    rw [hback, get_set _ _ _ _ (by omega), ha']
    split_ifs with d
    · rw [hrow, Mldsa.set_get _ _ _ _ (by show _ < 256; omega)]
      split_ifs with d'
      · obtain rfl : j = p.val := by omega
        rw [Signed.sub32 _ _ (by rw [small_cast32 z (by omega), small_cast32 half (by omega), abs_lt]; omega), small_cast32 z (by omega),
          small_cast32 half (by omega), hz, e3, ← eu, Int.cast_natCast, mul_comm, ← Nat.cast_mul, ← ZMod.natCast_mod, ← ht, centred tl]
        rfl
      · rw [← h2 j (by omega), show row = _ from hr, ha', d]
    · exact h2 j (by omega)
  · rintro it it' r en ⟨h1, h2⟩
    simp only [groups.shamir.scaled_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun p hp => h2 p (by omega)⟩
end Refine.RimeEarned.Groups
