import Refine.Yedoma.Proof.Batch.Loops
import Refine.Yedoma.Proof.Batch.Evaluate
import Refine.SeedEngine.Proof.K.Signed
/-! # The one-hot polynomials modulo p -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Polynomial Lagrange
open _root_.ExactSeeds (Fp)
open seed_engine

/-- The word a is the residue x. -/
def IsP (a : U32) (x : Fp) : Prop := a.val < 1021 ∧ (a.val : Fp) = x
theorem IsP.of_mod {a : U32} {n : ℕ} (h : a.val = n % 1021) : IsP a n := ⟨h ▸ Nat.mod_lt _ (by decide), by rw [h, ZMod.natCast_mod]⟩
theorem IsP.val {a : U32} {x : Fp} (h : IsP a x) : a.val = x.val := by rw [← h.2, ZMod.val_cast_of_lt h.1]
theorem isP_zero : IsP 0#u32 0 := ⟨by decide, by simp⟩
theorem isP_one : IsP 1#u32 1 := ⟨by decide, by simp⟩
theorem isP_cast (m : Usize) (h : m.val ≤ 64) : IsP (UScalar.cast .U32 m) m.val := by
  have : (UScalar.cast .U32 m).val = m.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  exact ⟨by omega, by rw [this]⟩
variable (S : OnShort)
include S
theorem p_add {x y} (a b : U32) (ha : IsP a x) (hb : IsP b y) : fp.add a b ⦃ r => IsP r (x + y) ⦄ :=
  spec_mono (S.2.1 a b ha.1 hb.1).1 fun _ h => by simpa [ha.2, hb.2] using IsP.of_mod h
theorem p_sub {x y} (a b : U32) (ha : IsP a x) (hb : IsP b y) : fp.sub a b ⦃ r => IsP r (x - y) ⦄ :=
  spec_mono (S.2.1 a b ha.1 hb.1).2.1 fun _ h => by
    have := IsP.of_mod h
    rwa [Nat.cast_sub (by have := hb.1; omega), Nat.cast_add, show ((1021 : ℕ) : Fp) = 0 from ZMod.natCast_self _, add_zero, ha.2,
      hb.2] at this
theorem p_mul {x y} (a b : U32) (ha : IsP a x) (hb : IsP b y) : fp.mul a b ⦃ r => IsP r (x * y) ⦄ :=
  spec_mono (S.2.1 a b ha.1 hb.1).2.2 fun _ h => by simpa [ha.2, hb.2] using IsP.of_mod h
theorem p_inverse {x} (a : U32) (ha : IsP a x) : fp.inverse a ⦃ r => IsP r x⁻¹ ⦄ := by
  unfold fp.inverse fp.inverse_loop
  have hm : fp.MOD.val = 1021 := by unfold fp.MOD; rfl
  refine SeedEngine.Proof.signed_loop _ 10 (fun k (s : U32 × U32) => IsP s.1 (x ^ (1019 % 2 ^ k)) ∧ IsP s.2 (x ^ 2 ^ k)) _ _ _ _ rfl rfl
    ⟨by simpa using isP_one, by simpa using ha⟩ ?_ ?_
  · rintro k u it it' ⟨out, base⟩ hu hk nx ⟨ho, hb⟩
    simp only [fp.inverse_loop.body, nx, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2, _⟩
    step as ⟨i3, e3, _⟩
    have hbit : i3 = 1#u32 ↔ Nat.testBit 1019 k := by
      rw [UScalar.eq_equiv, e3, UScalar.val_and, e2, e1, hm, hu, Nat.testBit, Nat.and_comm]
      simp [Nat.one_and_eq_mod_two]
    have h1 : (if i3 = 1#u32 then fp.mul out base else ok out) ⦃ r => IsP r (x ^ (1019 % 2 ^ (k + 1))) ⦄ := by
      rw [Nat.mod_pow_succ, ← Nat.toNat_testBit]
      split <;> rename_i c
      · rw [hbit.1 c, pow_add]; simpa using p_mul S _ _ ho hb
      · rw [Bool.eq_false_iff.2 (mt hbit.2 c)]; simpa using ho
    refine spec_bind h1 fun o ho' => spec_bind (p_mul S _ _ hb hb) fun b hb' => (spec_ok _).2 ⟨_, rfl, ho', ?_⟩
    rwa [pow_succ, pow_mul, pow_two]
  · rintro it it' ⟨out, base⟩ nx ⟨ho, -⟩
    simp only [fp.inverse_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show x⁻¹ = x ^ (1019 % 2 ^ 10) by
      by_cases h : x = 0
      · simp [h]
      · exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one h)).symm]

omit S in
/-- The words hold the first coefficients of P. -/
def Coeffs (l : List U32) (P : Fp[X]) : Prop := ∀ t (h : t < l.length), IsP l[t] (P.coeff t)
theorem grow_spec {P : Fp[X]} (all : Slice U32) (m : Usize) (hm : m.val + 1 < all.val.length) (h64 : m.val ≤ 64) (h : Coeffs all.val P)
    (hd : P.natDegree ≤ m.val) : batch.grow all m ⦃ r => r.val.length = all.val.length ∧ Coeffs r.val ((X - C (m.val : Fp)) * P) ⦄ := by
  unfold batch.grow batch.grow_loop
  have up : ∀ t, ((X - C (m.val : Fp)) * P).coeff (t + 1) = P.coeff t - P.coeff (t + 1) * m.val := fun t => by
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, mul_comm]
  step as ⟨n, hn⟩
  refine spec_bind (index_loop _ (fun k (y : Slice U32) => y.val.length = all.val.length ∧ ∀ t (h : t < y.val.length),
    IsP y.val[t] ((if m.val + 1 - k < t then (X - C (m.val : Fp)) * P else P).coeff t))
    (fun y => y.val.length = all.val.length ∧ ∀ t (h : t < y.val.length),
      IsP y.val[t] ((if 0 < t then (X - C (m.val : Fp)) * P else P).coeff t)) _ _ _ (by simp) ⟨rfl, fun t ht => ?_⟩ ?_ ?_) ?_
  · split
    · next c =>
      obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have z : ∀ s, m.val < s → P.coeff s = 0 := fun s hs => coeff_eq_zero_of_natDegree_lt (by omega)
      have := h _ ht
      rw [up, z t (by simp at c; omega), z (t + 1) (by simp at c; omega)] at *
      simpa using this
    · exact h _ ht
  · rintro i it it' y hi e ⟨len, hy⟩
    simp only [batch.grow_loop.body, e, lift, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨top, htop⟩
    step as ⟨b, hb⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have hu' : IsP u (P.coeff b.val) := by have := hy b.val (by omega); rwa [if_neg (by omega), ← hu] at this
    have hv' : IsP v (P.coeff (b.val + 1)) := by
      have := hy top.val (by omega); rwa [if_neg (by omega), ← hv, show top.val = b.val + 1 by omega] at this
    step with p_mul S v _ hv' (isP_cast m h64) as ⟨w, hw⟩
    step with p_sub S u w hu' hw as ⟨d, hd'⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, len], fun t ht => ?_⟩
    simp only [hs, Slice.set_val_eq, List.getElem_set]
    split
    · next c => rw [if_pos (by omega), ← c, show top.val = b.val + 1 by omega, up]; exact hd'
    · next c =>
      have := hy t (by simpa [hs] using ht)
      rwa [if_congr (show m.val + 1 - i.val < t ↔ m.val + 1 - (i.val + 1) < t by omega) rfl rfl] at this
  · rintro it it' y e ⟨len, hy⟩
    simp only [batch.grow_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len, by simpa [hn] using hy⟩
  · rintro y ⟨len, hy⟩
    simp only [lift, bind_tc_ok]
    step as ⟨u, hu⟩
    have hu' : IsP u (P.coeff 0) := by have := hy 0 (by omega); rwa [if_neg (by omega), ← hu] at this
    step with p_mul S u _ hu' (isP_cast m h64) as ⟨w, hw⟩
    step with p_sub S _ w isP_zero hw as ⟨d, hd'⟩
    step as ⟨s, hs⟩
    refine ⟨by simp [hs, len], fun t ht => ?_⟩
    simp only [hs, Slice.set_val_eq, List.getElem_set]
    split
    · next c => rw [← c]; convert hd' using 1; simp [mul_comm]
    · next c => have := hy t (by simpa [hs] using ht); rwa [if_pos (by simp at c; omega)] at this

/-- From the coefficients of (X - k) B, those of B divided by its value at k. -/
theorem basis_spec {B : Fp[X]} (all : Slice U32) (size k : Usize) (len : all.val.length = size.val + 1) (hk : k.val ≤ 64)
    (h : Coeffs all.val ((X - C (k.val : Fp)) * B)) (hd : B.natDegree < size.val) :
    batch.basis all size k ⦃ r => nats r.val = (List.range size.val).map fun i => ((C (B.eval (k.val : Fp))⁻¹ * B).coeff i).val ⦄ := by
  unfold batch.basis batch.basis_loop0 batch.basis_loop1
  have up : ∀ t, ((X - C (k.val : Fp)) * B).coeff (t + 1) + B.coeff (t + 1) * k.val = B.coeff t := fun t => by
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]; ring
  step as ⟨row, hrow, hlen⟩
  have hlen : row.val.length = size.val := hlen
  refine spec_bind (index_loop _ (fun i (y : alloc.vec.Vec U32 × U32 × U32) => y.1.val.length = size.val ∧
      (∀ t (h : t < y.1.val.length), size.val - i ≤ t → IsP y.1.val[t] (B.coeff t)) ∧ IsP y.2.1 (B.coeff (size.val - i)) ∧
      IsP y.2.2 (∑ t ∈ Finset.range i, B.coeff (size.val - i + t) * k.val ^ t))
    (fun y => y.1.val.length = size.val ∧ Coeffs y.1.val B ∧ IsP y.2 (B.eval (k.val : Fp))) _ _ _ (by simp)
    ⟨hlen, fun t ht h => by simp at ht h; omega, by simpa [coeff_eq_zero_of_natDegree_lt hd] using isP_zero,
      by simpa using isP_zero⟩ ?_ ?_) ?_
  · rintro i it it' ⟨y, carry, value⟩ hi e ⟨ly, hy, hc, hv⟩
    dsimp only at ly hy hc hv
    simp only [batch.basis_loop0.body, e, lift, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨u, hu⟩
    obtain ⟨t, ht⟩ : ∃ t, size.val - i.val = t + 1 := ⟨size.val - i.val - 1, by omega⟩
    have hu' : IsP u (((X - C (k.val : Fp)) * B).coeff (t + 1)) := by have := h a.val (by omega); rwa [← hu, ha, ht] at this
    rw [ht] at hc
    step with p_mul S carry _ hc (isP_cast k hk) as ⟨w, hw⟩
    step with p_add S u w hu' hw as ⟨c, hc'⟩
    rw [up] at hc'
    step as ⟨b, hb⟩
    step as ⟨d, hd'⟩
    step as ⟨_, back, _, hback⟩
    step with p_mul S value _ hv (isP_cast k hk) as ⟨z, hz⟩
    step with p_add S c z hc' hz as ⟨v, hv'⟩
    have e' : size.val - (i.val + 1) = t := by omega
    refine ⟨_, rfl, by simp [hback, ly], fun s hs h => ?_, e' ▸ hc', ?_⟩
    · simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem_set]
      split
      · next c => rw [← c, show d.val = t by omega]; exact hc'
      · exact hy s _ (by omega)
    · convert hv' using 1
      rw [e', ht, Finset.sum_range_succ', Finset.sum_mul, add_comm]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun j _ => by rw [show t + (j + 1) = t + 1 + j by omega, pow_succ, mul_assoc]
  · rintro it it' ⟨y, carry, value⟩ e ⟨ly, hy, -, hv⟩
    simp only [batch.basis_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ly, fun t h => hy t h (by omega), by simpa [eval_eq_sum_range' hd] using hv⟩
  · rintro ⟨y, value⟩ ⟨ly, hy, hv⟩
    dsimp only at ly hy hv
    step with p_inverse S value hv as ⟨scale, hs⟩
    rw [← ly]
    refine set_loop (·.val) _ _ _ y ?len ?_ ?last
    case len => simp [ly]
    case last => exact fun it it' y e => by simp [batch.basis_loop1.body, e]
    intro i it it' z hi hi' e hz
    simp only [batch.basis_loop1.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step with p_mul S u scale (by rw [hu, hz]; exact hy _ hi) hs as ⟨w, hw⟩
    step as ⟨_, back, _, hback⟩
    exact ⟨_, rfl, w, by simp [hback], by rw [hw.val, coeff_C_mul, mul_comm]⟩

theorem lagrange_spec (size : Usize) (h : size.val ≤ 64) :
    batch.lagrange size ⦃ r => r.val.map (nats ·.val) = lagrange size.val ⦄ := by
  unfold batch.lagrange batch.lagrange_loop0 batch.lagrange_loop1
  have big := usize_big
  step as ⟨n, hn⟩
  step as ⟨zeros, hz, lz⟩
  step as ⟨_, back, _, hback⟩
  refine spec_bind (index_loop _ (fun m (y : alloc.vec.Vec U32) => y.val.length = size.val + 1 ∧
    Coeffs y.val (nodal (Finset.range m) fun j => (j : Fp))) (fun y => y.val.length = size.val + 1 ∧
    Coeffs y.val (nodal (Finset.range size.val) fun j => (j : Fp))) _ _ _ (by simp) ⟨by simp [hback, hz, hn], fun t ht => ?_⟩ ?_ ?_) ?_
  · simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem_set, hz]
    split
    · next c => rw [← c]; simpa using isP_one
    · next c => simpa [coeff_one, show t ≠ 0 from fun e => c (by simp [e])] using isP_zero
  · rintro m it it' y hm e ⟨ly, hy⟩
    simp only [batch.lagrange_loop0.body, e, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step with grow_spec S y.slice m (show _ < y.val.length by omega) (by omega) hy (by simp [natDegree_nodal]) as ⟨s, ls, hs⟩
    refine ⟨_, rfl, by simpa using ls.trans ly, ?_⟩
    rw [Finset.range_add_one, nodal_insert_eq_nodal (by simp)]
    simpa using hs
  · rintro it it' y e hy
    simp only [batch.lagrange_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  · rintro all ⟨la, ha⟩
    refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U32)) => y.val.map (nats ·.val) = (lagrange size.val).take k) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · intro k it it' y hk e hy
      have ly : y.val.length = k.val := by simpa [lagrange, hk.le] using congrArg List.length hy
      have mem : k.val ∈ Finset.range size.val := Finset.mem_range.2 hk
      simp only [batch.lagrange_loop1.body, e, bind_tc_ok]
      step with basis_spec S (B := nodal ((Finset.range size.val).erase k.val) fun j => (j : Fp)) all.deref size k (by simpa using la) (by omega)
        (by rw [← nodal_eq_mul_nodal_erase mem]; simpa using ha) (by simp [natDegree_nodal, mem]; omega) as ⟨v, hv⟩
      step as ⟨y', hy'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hy', List.map_append, hy, List.take_add_one]
      rw [← nodalWeight_eq_eval_nodal_erase_inv, nodal_erase_eq_nodal_div mem, ← basis_eq_prod_sub_inv_mul_nodal_div mem] at hv
      simp [lagrange, hk, hv]
    · intro it it' y e hy
      simp only [batch.lagrange_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hy, List.take_of_length_le (by simp [lagrange])]⟩
omit S in
theorem lagrange_facts (size : ℕ) : (lagrange size).length = size ∧ ∀ l ∈ lagrange size, Residues 1021 size l := by
  refine ⟨by simp [lagrange], fun l hl => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact ZMod.val_lt _

end Refine.Yedoma.Proof.Batch
