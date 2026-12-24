import Refine.GlazeProof.Proof.Abs
/-! # poly.rs -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)
open ControlFlow

/-- A loop that pushes one element in each turn. -/
theorem push_loop (body : Span × Fps → Result (ControlFlow (Span × Fps) Fps)) (g : ℕ → F) (n : Usize) (v : Fps)
    (hv : v.val = [])
    (hs : ∀ (i : Usize) it it' (w : Fps), i.val < n.val → nextOf it = ok (some i, it') → w.val.length = i.val →
      body (it, w) ⦃ r => ∃ x, ∃ w' : Fps, Canon x ∧ fp x = g i.val ∧ w'.val = w.val ++ [x] ∧ r = cont (it', w') ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) ⦃ r => r = done w ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => Holds r.val ((List.range n.val).map g) ⦄ := by
  refine index_loop body (fun k w => Holds w.val ((List.range k).map g)) _ _ _ _ (by simp) (by simpa [hv] using Holds.nil) ?_ ?_
  · intro i it it' w hi e h
    refine spec_mono (hs i it it' w hi e (by simpa using h.length)) ?_
    rintro r ⟨x, w', c, ex, ew, rfl⟩
    refine ⟨w', rfl, ?_⟩
    rw [ew, List.range_succ, List.map_append]
    exact h.push c ex
  · intro it it' w e h
    exact spec_mono (hd it it' w e) fun r hr => ⟨w, hr, h⟩

theorem map_range_getD (A : List F) (f : F → F) : (List.range A.length).map (fun i => f (A.getD i 0)) = A.map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < A.length := by simpa using h2
  simp [List.getElem?_eq_getElem this]
theorem getD_map_range (g : ℕ → F) {n i : ℕ} (h : i < n) : ((List.range n).map g).getD i 0 = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp

/-! ## Lists of coefficients as polynomials -/
section
open Polynomial
def pol (c : List F) : F[X] := ∑ i ∈ range c.length, C (c.getD i 0) * X ^ i
theorem eval_pol (c : List F) (x : F) : (pol c).eval x = eval c x := by simp [pol, eval, eval_finsetSum]
theorem pol_nil : pol [] = 0 := by simp [pol]
theorem pol_cons (a : F) (c : List F) : pol (a :: c) = C a + X * pol c := by
  simp only [pol, List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, mul_sum, pow_zero, mul_one]
  rw [add_comm]; congr 1
  exact sum_congr rfl fun i _ => by ring
theorem pol_push (c : List F) (a : F) : pol (c ++ [a]) = pol c + C a * X ^ c.length := by
  induction c with
  | nil => simp [pol_cons, pol_nil]
  | cons b c ih => rw [List.cons_append, pol_cons, ih, pol_cons, List.length_cons]; ring
theorem drop_cons (c : List F) {k : ℕ} (h : k < c.length) : c.drop k = c.getD k 0 :: c.drop (k + 1) := by
  rw [List.getD_eq_getElem _ _ h]; exact List.drop_eq_getElem_cons h
theorem take_push (c : List F) {k : ℕ} (h : k < c.length) : c.take (k + 1) = c.take k ++ [c.getD k 0] := by
  rw [List.getD_eq_getElem _ _ h]; exact List.take_succ_eq_append_getElem h
theorem eval_nil (x : F) : eval [] x = 0 := by simp [eval]
theorem eval_cons (a : F) (c : List F) (x : F) : eval (a :: c) x = a + x * eval c x := by
  rw [← eval_pol, pol_cons, ← eval_pol]; simp
end

@[step] theorem eval_spec (c : Slice field.Fp) (x : field.Fp) (C : List F) (hc : Holds c.val C) (hx : Canon x) :
    poly.eval c x ⦃ r => Canon r ∧ fp r = eval C (fp x) ⦄ := by
  unfold poly.eval poly.eval_loop
  have hl := hc.length
  refine index_loop _ (fun k a => Canon a ∧ fp a = eval (C.drop (C.length - k)) (fp x)) _ _ _ _ (by simp)
    ⟨zero_canon, by simp [zero_fp, eval_nil]⟩ ?_ ?_
  · rintro j it it' a hj e ⟨h1, h2⟩
    have hj : j.val < c.val.length := by simpa using hj
    simp only [poly.eval_loop.body, e, bind_tc_ok]
    step as ⟨f, cf, ef⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have v2 : i2.val = C.length - (j.val + 1) := by simp at hi1; omega
    step as ⟨f1, hf1⟩
    have lt : i2.val < c.val.length := by omega
    have c1 : Canon f1 := hf1 ▸ hc.canon lt
    step as ⟨a1, ca, ea⟩
    refine ⟨a1, rfl, ca, ?_⟩
    rw [ea, ef, h2, hf1, hc.get lt, v2, drop_cons C (k := C.length - (j.val + 1)) (by omega), eval_cons,
      show C.length - (j.val + 1) + 1 = C.length - j.val by omega]
    ring
  · rintro it it' a e ⟨h1, h2⟩
    simp only [poly.eval_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    rw [h2]; simp [hl]

@[step] theorem dot_spec (a b : Slice field.Fp) (n : Usize) (A B : List F) (ha : Holds a.val A) (hb : Holds b.val B)
    (h1 : n.val ≤ a.length) (h2 : n.val ≤ b.length) :
    poly.dot a b n ⦃ r => Canon r ∧ fp r = ∑ i ∈ range n.val, A.getD i 0 * B.getD i 0 ⦄ := by
  unfold poly.dot poly.dot_loop
  refine index_loop _ (fun k s => Canon s ∧ fp s = ∑ i ∈ range k, A.getD i 0 * B.getD i 0) _ _ _ _ (by simp)
    ⟨zero_canon, by simp [zero_fp]⟩ ?_ ?_
  · rintro j it it' s hj e ⟨h3, h4⟩
    have l1 : j.val < a.val.length := by simp at h1; omega
    have l2 : j.val < b.val.length := by simp at h2; omega
    simp only [poly.dot_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    have c1 : Canon f := hf ▸ ha.canon l1
    have c2 : Canon g := hg ▸ hb.canon l2
    step as ⟨m, cm, em⟩
    step as ⟨s1, cs, es⟩
    exact ⟨s1, rfl, cs, by rw [es, em, h4, sum_range_succ, hf, hg, ha.get l1, hb.get l2]⟩
  · rintro it it' s e h
    simp only [poly.dot_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem scaled_spec (a : Slice field.Fp) (d : field.Fp) (A : List F) (ha : Holds a.val A) (hd : Canon d) :
    poly.scaled a d ⦃ r => Holds r.val (A.map (· * fp d)) ⦄ := by
  unfold poly.scaled poly.scaled_loop
  have hl := ha.length
  rw [← map_range_getD A (· * fp d), ← hl, show a.val.length = a.len.val by simp]
  refine push_loop _ _ _ _ rfl ?_ ?_
  · intro i it it' w hi e hw
    have l1 : i.val < a.val.length := by simpa using hi
    have := a.len.hBounds
    simp only [poly.scaled_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    have c1 : Canon f := hf ▸ ha.canon l1
    step as ⟨m, cm, em⟩
    step as ⟨w', hw'⟩
    exact ⟨m, w', cm, by rw [em, hf, ha.get l1], hw', rfl⟩
  · intro it it' w e
    simp [poly.scaled_loop.body, e]

theorem small_points_spec (n : Usize) (hn : n.val ≤ 4096) :
    poly.small_points 0#u64 n ⦃ v => Holds v.val ((List.range n.val).map fun i => ((i + 1 : ℕ) : F)) ⦄ := by
  unfold poly.small_points poly.small_points_loop
  refine push_loop _ _ _ _ rfl ?_ ?_
  · intro i it it' w hi e hw
    have := usize_big
    simp only [poly.small_points_loop.body, e, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have v2 : i2.val = i.val := by rw [hi2]; exact usize_cast_u64 i
    step as ⟨i3, hi3⟩
    step as ⟨f, cf, ef⟩
    step as ⟨w', hw'⟩
    exact ⟨f, w', cf, by rw [ef, hi3, hi1, v2]; simp [add_comm], hw', rfl⟩
  · intro it it' w e
    simp [poly.small_points_loop.body, e]

section
open Polynomial
theorem times_root_spec (c : Slice field.Fp) (p : field.Fp) (A : List F) (hc : Holds c.val A) (hp : Canon p)
    (hn : A.length ≤ 4097) :
    poly.times_root c p ⦃ r => ∃ B, Holds r.val B ∧ B.length = A.length + 1 ∧ pol B = pol A * (X - C (fp p)) ⦄ := by
  unfold poly.times_root poly.times_root_loop
  have hl := hc.length
  have := usize_big
  step as ⟨i1, hi1⟩
  refine spec_bind (Pₘ := fun s : Fps × field.Fp => ∃ N, Holds s.1.val N ∧ N.length = A.length ∧ Canon s.2 ∧
      pol N + C (fp s.2) * X ^ A.length = pol A * (X - C (fp p))) ?_ ?_
  · refine index_loop _ (fun k (s : Fps × field.Fp) => ∃ N, Holds s.1.val N ∧ N.length = k ∧ Canon s.2 ∧
      pol N + C (fp s.2) * X ^ k = pol (A.take k) * (X - C (fp p))) _ _ _ _ (by simp)
      ⟨[], Holds.nil, rfl, zero_canon, by simp [pol_nil, zero_fp]⟩ ?_ ?_
    · rintro j it it' ⟨w, b⟩ hj e ⟨N, h1, h2, h3, h4⟩
      dsimp only at h1 h3 h4
      have l1 : j.val < c.val.length := by simpa using hj
      have lw := h1.length
      simp only [poly.times_root_loop.body, e, bind_tc_ok]
      step as ⟨f, hf⟩
      have c1 : Canon f := hf ▸ hc.canon l1
      step as ⟨m, cm, em⟩
      step as ⟨d, cd, ed⟩
      step as ⟨w', hw'⟩
      step as ⟨b', hb'⟩
      refine ⟨(w', b'), rfl, N ++ [fp d], hw' ▸ h1.push cd rfl, by simp [h2], hb' ▸ hc.canon l1, ?_⟩
      dsimp only
      rw [take_push A (by omega), pol_push, pol_push, add_mul, ← h4, h2, ed, em, hb', hf, hc.get l1,
        List.length_take, Nat.min_eq_left (by omega)]
      simp only [map_sub, map_mul]
      ring
    · rintro it it' ⟨w, b⟩ e ⟨N, h1, h2, h3, h4⟩
      simp only [poly.times_root_loop.body, e, bind_tc_ok]
      have : c.len.val = A.length := by simp [hl]
      rw [this] at h2 h4
      exact (spec_ok _).2 ⟨_, rfl, N, h1, h2, h3, by simpa using h4⟩
  · rintro ⟨w, b⟩ ⟨N, h1, h2, h3, h4⟩
    dsimp only at h1 h3 h4 ⊢
    have lw := h1.length
    step as ⟨w', hw'⟩
    exact ⟨N ++ [fp b], hw' ▸ h1.push h3 rfl, by simp [h2], by rw [pol_push, h2, h4]⟩

theorem from_roots_pol (p : Slice field.Fp) (x : List F) (h : Holds p.val x) (hn : x.length ≤ 4096) :
    poly.from_roots p ⦃ r => ∃ c, Holds r.val c ∧ c.length = x.length + 1 ∧
      pol c = ∏ j ∈ range x.length, (X - C (x.getD j 0)) ⦄ := by
  unfold poly.from_roots poly.from_roots_loop
  have hl := h.length
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ONE 1#usize rfl as ⟨c, hc, _⟩
  refine index_loop _ (fun k (s : Fps) => ∃ c, Holds s.val c ∧ c.length = k + 1 ∧
    pol c = ∏ j ∈ range k, (X - C (x.getD j 0))) _ _ _ _ (by simp)
    ⟨[1], by rw [hc]; exact Holds.single one_canon one_fp, rfl, by simp [pol_cons, pol_nil]⟩ ?_ ?_
  · rintro j it it' w hj e ⟨N, h1, h2, h3⟩
    have l1 : j.val < p.val.length := by simpa using hj
    simp only [poly.from_roots_loop.body, e, bind_tc_ok]
    step as ⟨f, hf⟩
    refine spec_bind (times_root_spec w.deref f N (by simpa using h1) (hf ▸ h.canon l1) (by omega)) ?_
    rintro w' ⟨B, b1, b2, b3⟩
    exact (spec_ok _).2 ⟨w', rfl, B, b1, by omega, by rw [b3, h3, prod_range_succ, hf, h.get l1]⟩
  · rintro it it' w e ⟨N, h1, h2, h3⟩
    simp only [poly.from_roots_loop.body, e, bind_tc_ok]
    have : p.len.val = x.length := by simp [hl]
    rw [this] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, N, h1, h2, h3⟩

theorem over_root_spec (c : Slice field.Fp) (p : field.Fp) (n : Usize) (A : List F) (hc : Holds c.val A) (hp : Canon p)
    (hn : A.length = n.val + 1) :
    poly.over_root c p n ⦃ r => ∃ Q, ∃ a : F, Holds r.val Q ∧ Q.length = n.val ∧ pol A = (X - C (fp p)) * pol Q + C a ⦄ := by
  unfold poly.over_root poly.over_root_loop
  have hl := hc.length
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO n rfl as ⟨q, hq, _⟩
  refine index_loop _ (fun k (s : Fps × field.Fp) => ∃ Q, Holds s.1.val Q ∧ Q.length = n.val ∧ Canon s.2 ∧
    pol (A.drop (n.val - k)) = (X - C (fp p)) * pol (Q.drop (n.val - k)) + C (A.getD (n.val - k) 0 + fp s.2 * fp p))
    _ _ _ _ (by simp) ⟨List.replicate n.val 0, by rw [hq]; exact Holds.replicate _ zero_canon zero_fp, by simp, zero_canon, ?_⟩ ?_ ?_
  · simp only [Nat.sub_zero, zero_fp, UScalar.ofNatCore_val_eq]
    rw [drop_cons A (by omega), List.drop_of_length_le (by omega), List.drop_of_length_le (by simp), pol_cons, pol_nil]
    simp
  · rintro j it it' ⟨w, b⟩ hj e ⟨Q, h1, h2, h3, h4⟩
    dsimp only at h1 h3 h4
    have lw := h1.length
    simp only [poly.over_root_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨k, hk⟩
    step as ⟨i1, hi1⟩
    have v1 : i1.val = n.val - j.val := by omega
    have vk : k.val = n.val - (j.val + 1) := by omega
    have l1 : i1.val < c.val.length := by omega
    step as ⟨f, hf⟩
    have c1 : Canon f := hf ▸ hc.canon l1
    step as ⟨m, cm, em⟩
    step as ⟨d, cd, ed⟩
    step as ⟨y, back, hy, hb⟩
    refine ⟨(_, d), rfl, Q.set k.val (fp d), ?_, by simp [h2], cd, ?_⟩
    · rw [hb]; simpa using h1.set k.val cd rfl
    · dsimp only
      rw [← vk, drop_cons A (k := k.val) (by omega), drop_cons (Q.set k.val (fp d)) (k := k.val) (by simp; omega), pol_cons, pol_cons,
        List.drop_set_of_lt (by omega), show k.val + 1 = n.val - j.val by omega, h4,
        List.getD_eq_getElem (Q.set k.val (fp d)) _ (by simp; omega), List.getElem_set_self, ed, em, hf, hc.get l1, v1]
      simp only [map_add, map_mul]
      ring
  · rintro it it' ⟨w, b⟩ e ⟨Q, h1, h2, h3, h4⟩
    simp only [poly.over_root_loop.body, e, bind_tc_ok]
    rw [Nat.sub_self, List.drop_zero, List.drop_zero] at h4
    exact (spec_ok _).2 ⟨_, rfl, Q, _, h1, h2, h4⟩

/-- The quotient of the product of all factors by one of them, at that root. -/
theorem quotient_at {n i : ℕ} (hi : i < n) (x : ℕ → F) {Q : F[X]} {a : F}
    (h : ∏ j ∈ range n, (X - C (x j)) = (X - C (x i)) * Q + C a) : Q.eval (x i) = ∏ j ∈ (range n).erase i, (x i - x j) := by
  rw [← mul_prod_erase _ _ (mem_range.2 hi)] at h
  have a0 : a = 0 := by simpa using (congrArg (Polynomial.eval (x i)) h).symm
  rw [a0, map_zero, add_zero] at h
  rw [← mul_left_cancel₀ (X_sub_C_ne_zero _) h, eval_prod]
  simp
end

theorem from_roots_spec (p : Slice field.Fp) (x : List F) (h : Holds p.val x) (hn : x.length ≤ 4096) :
    poly.from_roots p ⦃ r => ∃ c, Holds r.val c ∧ c.length = x.length + 1 ∧ ∀ e, eval c e = (x.map (e - ·)).prod ⦄ := by
  refine spec_mono (from_roots_pol p x h hn) ?_
  rintro r ⟨c, h1, h2, h3⟩
  refine ⟨c, h1, h2, fun e => ?_⟩
  rw [← eval_pol, h3, Polynomial.eval_prod, ← map_range_getD x (e - ·), prod_eq_multiset_prod, range_val, Multiset.range,
    Multiset.map_coe, Multiset.prod_coe]
  simp

theorem cast_ne {i j : ℕ} (hi : i ≤ 4096) (hj : j ≤ 4096) (h : i ≠ j) : (i : F) ≠ j := fun c => h (by
  have := congrArg ZMod.val c
  rwa [ZMod.val_natCast_of_lt (by rw [P_eq]; omega), ZMod.val_natCast_of_lt (by rw [P_eq]; omega)] at this)
theorem gaps_ne {n i : ℕ} (hn : n ≤ 4096) (hi : i < n) :
    ∏ j ∈ (range n).erase i, (((i + 1 : ℕ) : F) - (j + 1 : ℕ)) ≠ 0 :=
  prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (cast_ne (by omega) (by have := mem_range.1 (mem_of_mem_erase hj); omega)
    (by have := ne_of_mem_erase hj; omega))

theorem interp_new (v : Fps) (n : ℕ) (hn : n ≤ 4096) (h : Holds v.val ((List.range n).map fun i => ((i + 1 : ℕ) : F))) :
    poly.Interp.new v ⦃ ip => InterpIs ip n ⦄ := by
  unfold poly.Interp.new
  have hl : v.val.length = n := by simpa using h.length
  have big := usize_big
  refine spec_bind (from_roots_pol (alloc.vec.Vec.deref v) _ (by simpa using h) (by simpa using hn)) ?_
  rintro master ⟨M, m1, m2, m3⟩
  simp only [List.length_map, List.length_range] at m2 m3
  have m4 : pol M = ∏ j ∈ range n, (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : F)) := by
    rw [m3]; exact prod_congr rfl fun j hj => by rw [getD_map_range _ (mem_range.1 hj)]; simp
  have hv : v.len.val = n := by simp [hl]
  generalize v.len = N at *
  refine spec_bind (Pₘ := fun s : alloc.vec.Vec Fps × Fps => s.1.val.length = n ∧ (∀ b ∈ s.1.val, ∀ w ∈ b.val, Canon w) ∧
      Holds s.2.val ((List.range n).map fun i => ∏ j ∈ (range n).erase i, (((i + 1 : ℕ) : F) - (j + 1 : ℕ)))) ?_ ?_
  · unfold poly.Interp.new_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec Fps × Fps) => s.1.val.length = k ∧ (∀ b ∈ s.1.val, ∀ w ∈ b.val, Canon w) ∧
      Holds s.2.val ((List.range k).map fun i => ∏ j ∈ (range n).erase i, (((i + 1 : ℕ) : F) - (j + 1 : ℕ))))
      _ _ _ _ (by simp) ⟨rfl, by simp, by simpa using Holds.nil⟩ ?_ ?_
    · rintro i it it' ⟨b, d⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have l1 : i.val < v.val.length := by omega
      have ld : d.val.length = i.val := by simpa using h3.length
      simp only [poly.Interp.new_loop0.body, e, bind_tc_ok]
      step as ⟨f, hf⟩
      have c1 : Canon f := hf ▸ h.canon l1
      have e1 : fp f = ((i.val + 1 : ℕ) : F) := by rw [hf, h.get l1, getD_map_range _ (by omega)]
      refine spec_bind (over_root_spec master.deref f N M (by simpa using m1) c1 (by omega)) ?_
      rintro q ⟨Q, a, q1, q2, q3⟩
      step as ⟨g, hg⟩
      have eg : g = f := by rw [hg, hf]
      subst eg
      step with eval_spec q.deref g Q (by simpa using q1) c1 as ⟨y, cy, ey⟩
      step as ⟨d', hd'⟩
      step as ⟨b', hb'⟩
      refine ⟨(b', d'), rfl, by simp [hb', h1], ?_, ?_⟩
      · intro t ht
        rw [hb'] at ht
        rcases List.mem_append.1 ht with ht | ht
        · exact h2 t ht
        · rw [List.mem_singleton.1 ht]; exact q1.1
      · dsimp only
        rw [hd', List.range_succ, List.map_append]
        refine h3.push cy ?_
        rw [ey, ← eval_pol, e1]
        rw [m4, e1] at q3
        exact quotient_at (by omega) (fun j => ((j + 1 : ℕ) : F)) q3
    · rintro it it' ⟨b, d⟩ e h
      simp only [poly.Interp.new_loop0.body, e, bind_tc_ok]
      rw [hv] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨b, d⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with batch_inverse_spec d.slice h3 as ⟨s2, hs2⟩
    rw [inverses_of (by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact gaps_ne hn (List.mem_range.1 hi)), List.map_map] at hs2
    have hd : Holds (⟨s2⟩ : Fps).val
      ((List.range n).map fun i => (∏ j ∈ (range n).erase i, (((i + 1 : ℕ) : F) - (j + 1 : ℕ)))⁻¹) := hs2
    generalize (⟨s2⟩ : Fps) = den at *
    have ld : den.val.length = n := by simpa using hd.length
    refine spec_bind (Pₘ := fun _ => True) ?_ ?_
    · unfold poly.Interp.new_loop1
      refine index_loop _ (fun _ (s : alloc.vec.Vec Fps) => s.val.length = n ∧ ∀ b ∈ s.val, ∀ w ∈ b.val, Canon w)
        _ _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_
      · rintro i it it' s hi e ⟨g1, g2⟩
        simp only [poly.Interp.new_loop1.body, e, bind_tc_ok]
        step as ⟨t, ht⟩
        step as ⟨f, hf⟩
        have c1 : Canon f := hf ▸ hd.canon (by omega)
        step with scaled_spec t.deref f _ (Holds.of (by simpa using g2 t (ht ▸ List.getElem_mem _))) c1 as ⟨t', ht'⟩
        step as ⟨y, bk, hy, hb⟩
        refine ⟨_, rfl, by simp [hb, g1], fun u hu => ?_⟩
        rw [hb] at hu
        rcases List.mem_or_eq_of_mem_set (by simpa using hu) with hu | rfl
        · exact g2 u hu
        · exact ht'.1
      · rintro it it' s e _
        simp [poly.Interp.new_loop1.body, e]
    · intro b2 _
      refine (spec_ok _).2 ⟨h, ⟨M, m1, fun e => ?_⟩, hd⟩
      rw [← eval_pol, m4, Polynomial.eval_prod]; simp

/-- Interpolation on the numbers 1 to n. -/
theorem interp_spec (n : Usize) (hn : n.val ≤ 4096) :
    poly.small_points 0#u64 n ⦃ v => poly.Interp.new v ⦃ ip => InterpIs ip n.val ⦄ ⦄ :=
  spec_mono (small_points_spec n hn) fun v hv => interp_new v n.val hn hv

theorem lagrange_eq {n i : ℕ} (hi : i < n) {x : F} (off : x ≠ (i + 1 : ℕ)) :
    (∏ j ∈ range n, (x - (j + 1 : ℕ))) * (x - (i + 1 : ℕ))⁻¹ *
      (∏ j ∈ (range n).erase i, (((i + 1 : ℕ) : F) - (j + 1 : ℕ)))⁻¹ = lagrange n i x := by
  rw [lagrange, prod_div_distrib, ← mul_prod_erase _ _ (mem_range.2 hi), mul_comm (x - _), mul_inv_cancel_right₀ (sub_ne_zero.2 off),
    div_eq_mul_inv]

@[step] theorem weights_spec (ip : poly.Interp) (n : ℕ) (x : field.Fp) (h : InterpIs ip n) (hn : n ≤ 4096) (hx : Canon x)
    (off : ∀ j < n, fp x ≠ (j + 1 : ℕ)) :
    poly.Interp.weights ip x ⦃ w => Holds w.val ((List.range n).map fun i => lagrange n i (fp x)) ⦄ := by
  unfold poly.Interp.weights
  obtain ⟨hp, ⟨M, m1, m2⟩, hd⟩ := h
  have lp : ip.points.val.length = n := by simpa using hp.length
  have ld : ip.denominator.val.length = n := by simpa using hd.length
  have big := usize_big
  have hv : ip.points.len.val = n := by simp [lp]
  generalize ip.points.len = N at *
  subst hv
  refine spec_bind (Pₘ := fun d : Fps => Holds d.val ((List.range N.val).map fun i => fp x - (i + 1 : ℕ))) ?_ ?_
  · unfold poly.Interp.weights_loop0
    refine push_loop _ _ _ _ rfl ?_ ?_
    · intro i it it' w hi e hw
      simp only [poly.Interp.weights_loop0.body, e, bind_tc_ok]
      step as ⟨f, hf⟩
      have c1 : Canon f := hf ▸ hp.canon (by omega)
      step as ⟨m, cm, em⟩
      step as ⟨w', hw'⟩
      exact ⟨m, w', cm, by rw [em, hf, hp.get (by omega), getD_map_range _ hi], hw', rfl⟩
    · intro it it' w e
      simp [poly.Interp.weights_loop0.body, e]
  · intro d hdiff
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with batch_inverse_spec d.slice hdiff as ⟨s2, hs2⟩
    rw [inverses_of (by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact sub_ne_zero.2 (off i (List.mem_range.1 hi))), List.map_map] at hs2
    step with eval_spec ip.master.deref x M (by simpa using m1) hx as ⟨m, cm, em⟩
    have hi : Holds (⟨s2⟩ : Fps).val ((List.range N.val).map fun i => (fp x - (i + 1 : ℕ))⁻¹) := hs2
    generalize (⟨s2⟩ : Fps) = inv at *
    have li : inv.val.length = N.val := by simpa using hi.length
    unfold poly.Interp.weights_loop1
    refine push_loop _ _ _ _ rfl ?_ ?_
    · intro i it it' w lt e hw
      simp only [poly.Interp.weights_loop1.body, e, bind_tc_ok]
      step as ⟨f, hf⟩
      have c1 : Canon f := hf ▸ hi.canon (by omega)
      step as ⟨f1, c2, e2⟩
      step as ⟨g, hg⟩
      have c3 : Canon g := hg ▸ hd.canon (by omega)
      step as ⟨f3, c4, e4⟩
      step as ⟨w', hw'⟩
      refine ⟨f3, w', c4, ?_, hw', rfl⟩
      rw [e4, e2, em, m2, hf, hg, hi.get (by omega), hd.get (by omega), getD_map_range _ lt, getD_map_range _ lt]
      exact lagrange_eq lt (off _ lt)
    · intro it it' w e
      simp [poly.Interp.weights_loop1.body, e]

end Refine.Glaze.Argument
