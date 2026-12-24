import Refine.Pingo.Proof.Steering.Shape
import Refine.Pingo.Proof.Base
import Refine.Mldsa.Proof.Ring
/-! # The terms of a challenge, and the test on it -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open Refine.Mldsa (Gives read)
open _root_.JointTest (Rules Chal Fit polyMul conjugate)
namespace Ch

open Finset
theorem tau_eq : params.TAU = ok 49#usize := by
  simp [params.TAU, params.FORMAT, glaze.params.Format.tau, glaze.params.Format.set, mldsa.params.Set.params]
theorem k_eq : params.K = ok 6#usize := by
  simp [params.K, params.FORMAT, glaze.params.Format.k, glaze.params.Format.set, mldsa.params.Set.params]
/-- A challenge, at all numbers. -/
def at' (c : Chal) (j : ℕ) : ℤ := if h : j < 256 then c ⟨j, h⟩ else 0
def placeOf (c : Chal) (j : ℕ) : ℕ := if 0 < at' c j then 256 - j else 512 - j
/-- The places of the terms below n. -/
def placesTo (c : Chal) (n : ℕ) : List ℕ := ((List.range n).filter fun j => at' c j ≠ 0).map (placeOf c)
theorem placesTo_succ (c n) : placesTo c (n + 1) = placesTo c n ++ if at' c n ≠ 0 then [placeOf c n] else [] := by
  simp only [placesTo, List.range_succ, List.filter_append, List.map_append]
  split_ifs with h <;> simp [h]
theorem ints_at {a : Std.Array I64 256#usize} {c : Chal} (h : IntsAre a.val c) (j : ℕ) (hj : j < 256) : (a.val[j]!).val = at' c j := by
  have l : j < a.val.length := by rw [a.property]; exact hj
  have := congrArg (·[j]?) h
  simp only [ints, List.getElem?_map, List.getElem?_eq_getElem l, List.getElem?_ofFn, hj, _root_.dite_true, Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos a.val j l, this, at', dif_pos hj]
theorem places_le (c n) : (placesTo c n).length ≤ n := by
  rw [placesTo, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
theorem place_range {c n p} (hn : n ≤ 256) (h : p ∈ placesTo c n) : 1 ≤ p ∧ p ≤ 512 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have := List.mem_range.1 (List.mem_filter.1 hj).1
  unfold placeOf; split_ifs <;> omega

theorem terms_spec (a) (c : Chal) (h : IntsAre a.val c) : steer.terms a ⦃ p => nats p.val = placesTo c 256 ⦄ := by
  unfold steer.terms steer.terms_loop
  simp only [tau_eq, bind_tc_ok]
  have big := usize_big
  refine index_loop _ (fun n (o : alloc.vec.Vec Usize) => nats o.val = placesTo c n) _ _ _ _ (by simp) (by simp [nats, placesTo]) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < 256 := hi
    have ol : o.val.length ≤ i.val := by have := places_le c i.val; rw [← ho] at this; simpa [nats] using this
    simp only [steer.terms_loop.body, e, bind_tc_ok]
    step with Mldsa.read_spec a i hi as ⟨x, hx⟩
    have vx : x.val = at' c i.val := hx ▸ ints_at h _ hi
    split
    · rename_i c0
      have n0 : at' c i.val ≠ 0 := by rw [← vx]; intro z; simp at c0; exact c0 (by scalar_tac)
      step with Mldsa.read_spec a i hi as ⟨y, hy⟩
      have vy : y.val = at' c i.val := hy ▸ ints_at h _ hi
      split
      · rename_i c1
        step as ⟨z, hz⟩; step as ⟨o', ho'⟩
        refine ⟨_, rfl, ?_⟩
        rw [placesTo_succ, if_pos n0, ← ho, ho', placeOf, if_pos (by scalar_tac)]; simp [nats, hz]
      · rename_i c1
        step as ⟨z, hz⟩; step as ⟨o', ho'⟩
        refine ⟨_, rfl, ?_⟩
        rw [placesTo_succ, if_pos n0, ← ho, ho', placeOf, if_neg (by scalar_tac)]; simp [nats, hz]
    · rename_i c0
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [placesTo_succ, if_neg (by rw [← vx]; simp at c0; simp [c0]), List.append_nil, ho]
  · intro it it' o e ho
    simp only [steer.terms_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ho⟩

/-- Coefficient i of X^j a. -/
def turn (a : ℕ → ℤ) (j i : ℕ) : ℤ := if j ≤ i then a (i - j) else -a (i + 256 - j)
/-- The rows at the places of the terms sum to the product. -/
theorem sum_places (c : Chal) (hc : ∀ k, |c k| ≤ 1) (a : ℕ → ℤ) (i : ℕ) (hi : i < 256) (n : ℕ) (hn : n ≤ 256) :
    ((placesTo c n).map fun p => ext a (p + i)).sum = ∑ j ∈ range n, at' c j * turn a j i := by
  induction n with
  | zero => simp [placesTo]
  | succ n ih =>
    rw [placesTo_succ, List.map_append, List.sum_append, ih (by omega), sum_range_succ]
    congr 1
    have b : |at' c n| ≤ 1 := by unfold at'; split_ifs; exacts [hc _, by simp]
    split_ifs with h
    · have : at' c n = 1 ∨ at' c n = -1 := by rw [abs_le] at b; omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, placeOf, ext, turn]
      have q (x y : ℕ) (e : x = y) : a x = a y := congrArg a e
      rcases this with e | e <;> rw [e]
      · rw [if_pos (show (0 : ℤ) < 1 by norm_num), one_mul]
        split_ifs <;> first | omega | exact q _ _ (by omega) | exact congrArg Neg.neg (q _ _ (by omega))
      · rw [if_neg (show ¬ (0 : ℤ) < -1 by norm_num), neg_one_mul]
        split_ifs <;> first | omega | exact congrArg Neg.neg (q _ _ (by omega)) | (rw [neg_neg]; exact q _ _ (by omega))
    · simp only [ne_eq, not_not] at h; simp [h]
theorem length_places (c : Chal) (hc : ∀ k, |c k| ≤ 1) (n : ℕ) : ((placesTo c n).length : ℤ) = ∑ j ∈ range n, at' c j ^ 2 := by
  induction n with
  | zero => simp [placesTo]
  | succ n ih =>
    rw [placesTo_succ, List.length_append, Nat.cast_add, ih, sum_range_succ]
    congr 1
    have b : |at' c n| ≤ 1 := by unfold at'; split_ifs; exacts [hc _, by simp]
    split_ifs with h
    · have : at' c n = 1 ∨ at' c n = -1 := by rw [abs_le] at b; omega
      rcases this with e | e <;> simp [e]
    · simp only [ne_eq, not_not] at h; simp [h]
theorem sum_at (c : Chal) (f : ℕ → ℤ → ℤ) : ∑ j ∈ range 256, f j (at' c j) = ∑ j : Fin 256, f j.val (c j) := by
  rw [sum_range]; exact sum_congr rfl fun j _ => by rw [at', dif_pos j.2]
/-- The product in the ring, as a sum over the terms of its first factor. -/
theorem product_terms (c : Chal) (v : Fin 256 → ℤ) (i : Fin 256) :
    ∑ e, (if e ≤ i then c (i - e) else -c (i - e)) * v e = ∑ j ∈ range 256, at' c j * turn (at' v) j i.val := by
  rw [sum_at c fun j x => x * turn (at' v) j i.val]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun e => ?_
  have h1 := e.2; have h2 := i.2
  simp only [Equiv.subLeft_apply, turn]
  have v1 : (i - e).val = if e ≤ i then i.val - e.val else i.val + 256 - e.val := by
    rw [Fin.val_sub]; split_ifs with h <;> rw [Fin.le_def] at h <;> omega
  by_cases h : e ≤ i
  · rw [if_pos h] at v1 ⊢
    rw [Fin.le_def] at h
    rw [if_pos (by omega), at', dif_pos (by omega)]; congr 2; ext; simp only; omega
  · rw [if_neg h] at v1 ⊢
    rw [Fin.le_def] at h
    rw [if_neg (by omega), at', dif_pos (by omega), neg_mul, mul_neg]; congr 3; ext; simp only; omega

/-- The products of coefficients at the distance d. -/
def apart (c : Chal) (d : ℕ) : ℤ := ∑ m ∈ range (256 - d), at' c m * at' c (m + d)
def star (c : Chal) (i : ℕ) : ℤ := ∑ j ∈ range 256, at' c j * turn (at' (conjugate c)) j i
theorem conj_at (c : Chal) (m : ℕ) (hm : m < 256) : at' (conjugate c) m = if m = 0 then at' c 0 else -at' c (256 - m) := by
  rw [at', dif_pos hm, conjugate]
  by_cases e : m = 0
  · subst e; rfl
  · rw [if_neg (fun h => e (congrArg Fin.val h)), if_neg e, at', dif_pos (by omega)]
    exact congrArg (fun x => -c x) (Fin.ext (by rw [Fin.val_neg', Nat.mod_eq_of_lt (by simp only; omega)]))
theorem star_eq (c : Chal) (i : ℕ) (hi : i < 256) : star c i = apart c i - apart c (256 - i) := by
  have : star c i = ∑ j ∈ range (i + (256 - i)), at' c j * turn (at' (conjugate c)) j i := by rw [star, show i + (256 - i) = 256 by omega]
  rw [this, sum_range_add, apart, apart, show 256 - (256 - i) = i by omega, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun m hm => ?_
    have := mem_range.1 hm
    rw [mul_comm, add_comm m i]; congr 1
    unfold turn
    split_ifs with h
    · obtain rfl : m = 0 := by omega
      rw [conj_at _ _ (by omega), if_pos (by omega)]
    · rw [conj_at _ _ (by omega), if_neg (by omega), neg_neg]; congr 1; omega
  · refine sum_congr rfl fun m hm => ?_
    have := mem_range.1 hm
    rw [turn, if_pos (by omega), conj_at _ _ (by omega), if_neg (by omega), mul_neg]; congr 3; omega
theorem star_squares (c : Chal) : ∑ t, polyMul c (conjugate c) t ^ 2 = 2 * ∑ i ∈ range 128, star c i ^ 2 - star c 0 ^ 2 := by
  have e : ∑ t, polyMul c (conjugate c) t ^ 2 = ∑ i ∈ range 256, star c i ^ 2 := by
    rw [sum_range]; exact sum_congr rfl fun t _ => by rw [polyMul, product_terms, star]
  have h : star c 128 = 0 := by rw [star_eq _ _ (by norm_num)]; simp
  have r : ∑ i ∈ range 127, star c (129 + i) ^ 2 = ∑ i ∈ range 127, star c (i + 1) ^ 2 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [star_eq _ _ (by omega), star_eq _ _ (by omega), show 129 + (127 - 1 - i) = 256 - (i + 1) by omega,
      show 256 - (256 - (i + 1)) = i + 1 by omega]; ring
  rw [e, show 256 = 129 + 127 by rfl, sum_range_add, sum_range_succ, h, r, sum_range_succ' _ 127]; ring

theorem cast_small {s : IScalarTy} (t : IScalarTy) (x : IScalar s) (h : -2 ^ (t.numBits - 1) ≤ x.val ∧ x.val < 2 ^ (t.numBits - 1)) :
    (IScalar.cast t x).val = x.val := by
  have e (t : IScalarTy) : ((2 ^ t.numBits : ℕ) : ℤ) = 2 * 2 ^ (t.numBits - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero t.numBits_nonzero)]; push_cast; rfl
  have b := x.hBounds
  rw [IScalar.cast_val_eq]
  rcases min_choice t.numBits s.numBits with m | m <;> rw [m]
  · exact Int.bmod_eq_of_le (by rw [e]; omega) (by rw [e]; omega)
  · exact Int.bmod_eq_of_le (by rw [e]; omega) (by rw [e]; omega)
theorem row_get {T : Type} [Inhabited T] {N : Usize} {a : Std.Array T N} {row : Slice T} {q r : ℕ} (h : row.val = List.slice q r a.to_slice.val)
    (i : ℕ) (hi : i < row.val.length) (hN : q + i < N.val) : row.val[i] = a.val[q + i]! := by
  rw [getElem!_pos a.val _ (by rw [a.property]; exact hN)]
  simp only [h, List.slice, List.getElem_take, List.getElem_drop, to_slice_val]
theorem cast8 (x y : I8) : (((core.num.I8.wrapping_add x y).val : ℤ) : ZMod 256) = x.val + y.val := by
  rw [core.num.I8.wrapping_add_val_eq, ← Int.cast_add, ZMod.intCast_eq_intCast_iff']
  exact Int.bmod_emod
theorem small_sum (l : List ℕ) (f : ℕ → ℤ) (h : ∀ p, |f p| ≤ 1) : |(l.map f).sum| ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.length_cons]; have := abs_add_le (f a) (l.map f).sum; have := h a; push_cast; omega
theorem at_small {c : Chal} (hc : ∀ k, |c k| ≤ 1) (j : ℕ) : |at' c j| ≤ 1 := by unfold at'; split_ifs; exacts [hc _, by simp]
theorem ext_small {a : ℕ → ℤ} {B : ℤ} (h : ∀ j, |a j| ≤ B) (n : ℕ) : |ext a n| ≤ B := by unfold ext; split_ifs <;> simp [h]

set_option maxHeartbeats 800000 in
theorem admissible_spec (a) (c : Chal) (h : IntsAre a.val c) (hc : ∀ k, |c k| ≤ 1) (p : Slice Usize) (hp : nats p.val = placesTo c 256) :
    steer.admissible a p ⦃ r => r = true ↔ Fit c ⦄ := by
  have big := usize_big
  have cs : ∀ k, |conjugate c k| ≤ 1 := fun k => by unfold conjugate; split_ifs <;> simp [hc]
  obtain ⟨S, hS⟩ : ∃ S, S = at' (conjugate c) := ⟨_, rfl⟩
  have sm (j) : |S j| ≤ 1 := hS ▸ at_small cs j
  have s0 : steer.admissible_loop0 ⟨0#usize, 256#usize⟩ a (Std.Array.repeat 768#usize 0#i8) ⦃ s => ∀ n < 768, (s.val[n]!).val = ext S n ⦄ := by
    unfold steer.admissible_loop0
    refine index_loop _ (fun k (s : Std.Array I8 768#usize) => ∀ n < 768, n % 256 < k → (s.val[n]!).val = ext S n) _ _ _ _ (by simp) (fun _ _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
    · intro i it it' s hi e hs
      have hi : i.val < 256 := hi
      simp only [steer.admissible_loop0.body, e, bind_tc_ok, lift]
      have one : (if i = 0#usize then a.index_usize 0#usize else do let i2 ← 256#usize - i; let i3 ← a.index_usize i2; -. i3) ⦃ x => x.val = S i.val ⦄ := by
        rw [hS, conj_at _ _ hi]
        split
        · rename_i z; subst z
          exact spec_mono (Mldsa.read_spec a 0#usize (by simp)) fun x hx => by rw [hx]; simpa using ints_at h 0 (by norm_num)
        · rename_i z
          have z' : i.val ≠ 0 := fun w => z (by scalar_tac)
          step as ⟨j, hj⟩
          step with Mldsa.read_spec a j (by scalar_tac) as ⟨y, hy⟩
          have vy : y.val = at' c (256 - i.val) := by rw [hy, ← hj]; exact ints_at h _ (by scalar_tac)
          have := abs_le.1 (at_small hc (256 - i.val))
          step as ⟨w, hw⟩
          rw [if_neg z', hw, vy]
      step with one as ⟨x, hx⟩
      have b := abs_le.1 (sm i.val)
      have vx : (IScalar.cast .I8 x).val = S i.val := by rw [← hx] at b ⊢; exact cast_small _ _ (by simp; omega)
      step as ⟨y, hy⟩; step as ⟨z, hz⟩; step as ⟨s1, h1⟩; step as ⟨j, hj⟩; step as ⟨s2, h2⟩; step as ⟨k, hk⟩; step as ⟨s3, h3⟩
      refine ⟨_, rfl, fun n hn hk' => ?_⟩
      rw [h3, Mldsa.set_get _ _ _ _ (by scalar_tac), h2, Mldsa.set_get _ _ _ _ (by scalar_tac), h1, Mldsa.set_get _ _ _ _ (by scalar_tac)]
      split_ifs with c1 c2 c3
      · rw [hz, vx, ext, if_neg (by omega), if_neg (by omega), show n - 512 = i.val by omega]
      · rw [vx, ext, if_neg (by omega), if_pos (by omega), show n - 256 = i.val by omega]
      · rw [hy, vx, ext, if_pos (by omega), c3]
      · exact hs n hn (by omega)
    · intro it it' s e hs
      simp only [steer.admissible_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun n hn => hs n hn (Nat.mod_lt _ (by norm_num))⟩
  unfold steer.admissible
  dsimp only
  step with s0 as ⟨st, hst⟩
  have pl : p.val.length = (placesTo c 256).length := by rw [← hp, nats, List.length_map]
  have s1 : steer.admissible_loop1 ⟨0#usize, p.len⟩ p st (Std.Array.repeat 128#usize 0#i8) ⦃ u => ∀ i < 128,
      (((u.val[i]!).val : ℤ) : ZMod 256) = (((placesTo c 256).map fun q => ext S (q + i)).sum : ℤ) ⦄ := by
    unfold steer.admissible_loop1
    refine index_loop _ (fun k (u : Std.Array I8 128#usize) => ∀ i < 128,
      (((u.val[i]!).val : ℤ) : ZMod 256) = ((((placesTo c 256).take k).map fun q => ext S (q + i)).sum : ℤ)) _ _ _ _ (by simp) ?_ ?_ ?_
    · intro i hi; rw [Mldsa.repeat_get _ _ _ hi]; simp
    · intro j it it' u hj e hu
      have hj : j.val < p.val.length := by simpa using hj
      simp only [steer.admissible_loop1.body, e, bind_tc_ok]
      step as ⟨q, hq⟩; step as ⟨q', hq'⟩
      have hj' : j.val < (placesTo c 256).length := pl ▸ hj
      have eq : q.val = (placesTo c 256)[j.val] := by rw [hq]; simp only [← hp, nats, List.getElem_map]
      have rq := place_range le_rfl (List.getElem_mem hj')
      have e' : q' = q := hq'.trans hq.symm
      subst e'
      step as ⟨r, hr⟩
      step as ⟨row, hrow, hlen⟩
      have inner : steer.admissible_loop1_loop0 ⟨0#usize, 128#usize⟩ u row ⦃ v => (∀ i, 0 ≤ i → i < 128 →
          (((v.val[i]!).val : ℤ) : ZMod 256) = (u.val[i]!).val + ext S (q'.val + i)) ∧ ∀ i, i < 0 ∨ 128 ≤ i → v.val[i]! = u.val[i]! ⦄ := by
        unfold steer.admissible_loop1_loop0
        refine fill_loop _ (fun i (y : I8) => ((y.val : ℤ) : ZMod 256) = (u.val[i]!).val + ext S (q'.val + i)) _ _ _ (by simp) (by simp) ?_ ?_
        · intro i it it' x _ hi e _ hx
          have hi : i.val < 128 := hi
          simp only [steer.admissible_loop1_loop0.body, e, bind_tc_ok, lift]
          step with Mldsa.read_spec x i hi as ⟨y, hy⟩
          step as ⟨z, hz⟩
          step as ⟨w, hw⟩
          refine ⟨_, ?_, by rw [hw]⟩
          rw [cast8, hy, hx _ (.inr le_rfl), ← hst _ (by omega), hz]
          rw [row_get hrow _ _ (by simp; omega)]
        · intro it it' x e; simp [steer.admissible_loop1_loop0.body, e]
      step with inner as ⟨v, hv, _⟩
      refine ⟨_, rfl, fun i hi => ?_⟩
      rw [hv i (Nat.zero_le _) hi, hu i hi, List.take_succ_eq_append_getElem hj', List.map_append, List.sum_append, eq]; simp
    · intro it it' u e hu
      simp only [steer.admissible_loop1.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, fun i hi => ?_⟩
      rw [hu i hi, List.take_of_length_le (by simp [pl])]
  step with s1 as ⟨u, hu⟩
  have sq (x : I8) : 0 ≤ x.val * x.val ∧ x.val * x.val ≤ 2 ^ 14 := by
    have : -128 ≤ x.val ∧ x.val ≤ 127 := by scalar_tac
    constructor <;> nlinarith
  have s2 : steer.admissible_loop2 ⟨0#usize, 128#usize⟩ u 0#i64 ⦃ s => s.val = ∑ i ∈ range 128, (u.val[i]!).val ^ 2 ∧ 0 ≤ s.val ∧ s.val ≤ 128 * 2 ^ 14 ⦄ := by
    unfold steer.admissible_loop2
    refine index_loop _ (fun k (s : I64) => s.val = ∑ i ∈ range k, (u.val[i]!).val ^ 2 ∧ 0 ≤ s.val ∧ s.val ≤ k * 2 ^ 14) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi e ⟨h1, h2, h3⟩
      have hi : i.val < 128 := hi
      simp only [steer.admissible_loop2.body, e, bind_tc_ok, lift]
      step with Mldsa.read_spec u i hi as ⟨x, hx⟩
      step with Mldsa.read_spec u i hi as ⟨y, hy⟩
      obtain rfl : y = x := hy.trans hx.symm
      have v : (IScalar.cast .I64 y).val = y.val := by scalar_tac
      have := sq y
      step as ⟨z, hz⟩
      rw [v] at hz
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by rw [hw, hz, sum_range_succ, ← h1, ← hy, _root_.sq], by omega, by push_cast; omega⟩
    · intro it it' s e hs
      simp only [steer.admissible_loop2.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by simpa using hs⟩
  step with s2 as ⟨tot, g1, g2, g3⟩
  simp only [tau_eq, bind_tc_ok, lift]
  step as ⟨i1, e1⟩
  step with Mldsa.read_spec u 0#usize (by simp) as ⟨x, hx⟩
  step with Mldsa.read_spec u 0#usize (by simp) as ⟨y, hy⟩
  obtain rfl : y = x := hy.trans hx.symm
  have v : (IScalar.cast .I64 y).val = y.val := by scalar_tac
  have := sq y
  step as ⟨i6, e6⟩
  rw [v] at e6
  step as ⟨i7, e7⟩
  step as ⟨i10, e10⟩
  have v10 : (UScalar.hcast .I64 i10).val = 2401 := by rw [show i10 = 2401#usize by scalar_tac, UScalar.hcast_val_eq]; simp
  step as ⟨sp, esp⟩
  have wt : ((placesTo c 256).length : ℤ) = ∑ k, c k ^ 2 := (length_places c hc 256).trans (sum_at c fun _ x => x ^ 2)
  split
  · rename_i len
    have len : (placesTo c 256).length = 49 := by rw [← pl]; scalar_tac
    have uu (i : ℕ) (hi : i < 128) : (u.val[i]!).val = star c i := by
      have b := small_sum (placesTo c 256) (fun q => ext S (q + i)) fun q => ext_small sm _
      have := (ZMod.intCast_eq_intCast_iff' ..).1 (hu i hi)
      rw [len, sum_places c hc S i (by omega) 256 le_rfl] at b
      rw [sum_places c hc S i (by omega) 256 le_rfl] at this
      have r : -128 ≤ (u.val[i]!).val ∧ (u.val[i]!).val ≤ 127 := by scalar_tac
      rw [abs_le] at b
      unfold star; rw [← hS]; push_cast at this b; omega
    have sp' : glaze.params.Format.spread_hundredths params.FORMAT = ok 4476#i64 := by unfold params.FORMAT; rfl
    step as ⟨i14, e14⟩
    simp only [sp', bind_tc_ok]
    step as ⟨i17, e17⟩
    rw [Fit, star_squares, ← wt, len, ← sum_congr rfl fun i hi => congrArg (· ^ 2) (uu i (mem_range.1 hi)), ← g1, ← uu 0 (by norm_num)]
    have : y = u.val[0]! := hy
    rw [← this]
    simp only [decide_eq_true_eq, hc, implies_true, and_true, Nat.cast_ofNat, true_and]
    have : y.val ^ 2 = y.val * y.val := _root_.sq _
    scalar_tac
  · rename_i len
    refine (spec_ok _).2 ⟨nofun, fun f => (len ?_).elim⟩
    have := f.1
    rw [← wt, ← pl] at this
    scalar_tac

end Ch

end Refine.Pingo
