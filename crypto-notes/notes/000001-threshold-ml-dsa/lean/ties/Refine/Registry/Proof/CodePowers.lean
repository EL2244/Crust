import Refine.Registry.Proof.CodeColumn

/-! # The power columns -/

namespace Refine.Registry.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow aggregate_registry Rust Finset

/-- The exponents of the power columns for 2^n keys, in order. -/
def powList (n : ℕ) : List ℕ :=
  (List.range 7).map (fun k => k + 1) ++ (List.range 7).map (fun k => (k + 1) * 8) ++
    (List.range (2 ^ (n / 2) - 1)).map (fun k => (k + 1) * 64) ++
    (List.range (2 ^ (n / 2) - 1)).map (fun k => (k + 1) * (64 * 2 ^ (n / 2)))

/-- The column holds the powers P y ^ e. -/
def PowerOk (Q : ℕ) (P : ℕ → ℕ) (e : ℕ) (v : alloc.vec.Vec U32) : Prop :=
  v.val.length = 8192 ∧ ∀ y < 8192, v.val[y]!.val = P y ^ e % Q

theorem map_get {xs : List U32} {g : ℕ → ℕ} {N : ℕ} (h : xs.map (·.val) = (List.range N).map g) :
    xs.length = N ∧ ∀ y < N, xs[y]!.val = g y := by
  have hl : xs.length = N := by have := congrArg List.length h; simpa using this
  refine ⟨hl, fun y hy => ?_⟩
  have := congrArg (·[y]!) h
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)] at this
  simpa [getElem!_pos xs y (by omega)] using this

@[step] theorem vec_clone_u32 (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec (fun x _ => rfl) as ⟨s, hs⟩
  subst hs; rfl

theorem raised_spec (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (points : Slice U32) (P : ℕ → ℕ)
    (hp : points.val.map (·.val) = (List.range 8192).map P) (e : U64) :
    code.raised Q points e ⦃ r => PowerOk Q.val P e.val r ⦄ := by
  obtain ⟨plen, pget⟩ := map_get hp
  unfold code.raised code.raised_loop
  have L : loop (fun x => code.raised_loop.body Q points e x.1 x.2)
      (⟨0#usize, Slice.len points⟩, alloc.vec.Vec.with_capacity U32 (Slice.len points)) ⦃ r =>
        r.val.map (·.val) = (List.range 8192).map fun y => P y ^ e.val % Q.val ⦄ := by
    refine index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val.map (·.val) = (List.range k).map fun y => P y ^ e.val % Q.val)
      _ _ _ _ (Nat.zero_le _) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) ?_ ?_
    · rintro y it it' v hy e' h1
      have hy' : y.val < 8192 := by simpa [plen] using hy
      unfold code.raised_loop.body
      simp only [e', bind_tc_ok]
      step as ⟨x, ex⟩
      step as ⟨w, ew⟩
      have hl : v.val.length < 8192 := by have := congrArg List.length h1; simp at this; omega
      step as ⟨v', ev'⟩
      refine ⟨_, rfl, ?_⟩
      rw [ev', List.map_append, h1, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil]
      rw [ew, ← pget _ hy', getElem!_pos _ _ (by omega)]
      simp only [ex]
    · rintro it it' v e' h1
      unfold code.raised_loop.body
      simp only [e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h1]; simp [plen]⟩
  refine spec_mono L fun r hr => ?_
  exact map_get hr

theorem times_spec (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (a b : Slice U32) (P : ℕ → ℕ) (e f : ℕ)
    (ha : a.val.length = 8192 ∧ ∀ y < 8192, a.val[y]!.val = P y ^ e % Q.val)
    (hb : b.val.length = 8192 ∧ ∀ y < 8192, b.val[y]!.val = P y ^ f % Q.val) :
    code.times Q a b ⦃ r => PowerOk Q.val P (e + f) r ⦄ := by
  unfold code.times code.times_loop
  have L : loop (fun x => code.times_loop.body Q a b x.1 x.2)
      (⟨0#usize, Slice.len a⟩, alloc.vec.Vec.with_capacity U32 (Slice.len a)) ⦃ r =>
        r.val.map (·.val) = (List.range 8192).map fun y => P y ^ (e + f) % Q.val ⦄ := by
    refine index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val.map (·.val) = (List.range k).map fun y => P y ^ (e + f) % Q.val)
      _ _ _ _ (Nat.zero_le _) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) ?_ ?_
    · rintro y it it' v hy e' h1
      have hy' : y.val < 8192 := by simpa [ha.1] using hy
      unfold code.times_loop.body
      simp only [e', bind_tc_ok]
      step as ⟨x, ex⟩
      step as ⟨x2, ex2⟩
      step as ⟨w, ew⟩
      have hl : v.val.length < 8192 := by have := congrArg List.length h1; simp at this; omega
      step as ⟨v', ev'⟩
      refine ⟨_, rfl, ?_⟩
      rw [ev', List.map_append, h1, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil]
      have vx : x.val = P y.val ^ e % Q.val := by
        rw [← ha.2 _ hy', getElem!_pos _ _ (by rw [ha.1]; exact hy')]; simp only [ex]
      have vx2 : x2.val = P y.val ^ f % Q.val := by
        rw [← hb.2 _ hy', getElem!_pos _ _ (by rw [hb.1]; exact hy')]; simp only [ex2]
      rw [ew, vx, vx2, ← Nat.mul_mod, pow_add]
    · rintro it it' v e' h1
      unfold code.times_loop.body
      simp only [e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h1]; simp [ha.1]⟩
  refine spec_mono L fun r hr => ?_
  exact map_get hr

theorem push_group_spec (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (out : alloc.vec.Vec (alloc.vec.Vec U32))
    (ho : out.val.length ≤ 2 ^ 17) (points : Slice U32) (P : ℕ → ℕ) (hp : points.val.map (·.val) = (List.range 8192).map P)
    (step : U64) (count : Usize) (hc : count.val ≤ 64) :
    code.push_group Q out points step count ⦃ r => ∃ new, r.val = out.val ++ new ∧
      List.Forall₂ (PowerOk Q.val P) ((List.range count.val).map fun k => (k + 1) * step.val) new ⦄ := by
  unfold code.push_group code.push_group_loop
  step with raised_spec Q hQ hQ' points P hp step as ⟨base, hbase⟩
  step with raised_spec Q hQ hQ' points P hp 0#u64 as ⟨last, hlast⟩
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec U32) => ∃ new, x.1.val = out.val ++ new ∧
      List.Forall₂ (PowerOk Q.val P) ((List.range k).map fun k => (k + 1) * step.val) new ∧
      PowerOk Q.val P (k * step.val) x.2) _ _ _ _ (Nat.zero_le _) ⟨[], by simp, by simp, by simpa using hlast⟩ ?_ ?_
  · rintro k it it' ⟨v, l⟩ hk e ⟨new, h1, h2, h3⟩
    unfold code.push_group_loop.body
    simp only [e, bind_tc_ok]
    step with times_spec Q hQ hQ' (alloc.vec.Vec.deref l) (alloc.vec.Vec.deref base) P (k.val * step.val) step.val
      (by simpa [alloc.vec.Vec.deref, PowerOk] using h3) (by simpa [alloc.vec.Vec.deref, PowerOk] using hbase) as ⟨l1, hl1⟩
    step as ⟨c, ec⟩
    have hl : v.val.length ≤ 2 ^ 17 + 64 := by rw [h1, List.length_append, ← h2.length_eq]; simp; omega
    step as ⟨v', ev'⟩
    refine ⟨_, rfl, new ++ [l1], by rw [ev', h1, ec, List.append_assoc], ?_, by rw [Nat.add_mul, one_mul]; exact hl1⟩
    rw [List.range_succ, List.map_append]
    refine List.rel_append h2 (List.Forall₂.cons ?_ List.Forall₂.nil)
    show PowerOk _ _ ((k.val + 1) * step.val) _
    rw [Nat.add_mul, one_mul]; exact hl1
  · rintro it it' ⟨v, l⟩ e ⟨new, h1, h2, h3⟩
    unfold code.push_group_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, new, h1, h2⟩

theorem push_powers_gen (Q : U64) (hQ : 1 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) (coset : code.Coset) (P : ℕ → ℕ)
    (hP : coset.points.val.map (·.val) = (List.range 8192).map P) (out : alloc.vec.Vec (alloc.vec.Vec U32))
    (ho : out.val.length ≤ 2 ^ 16) (n : Usize) (hn : n.val ≤ 12) :
    code.push_powers Q out coset n ⦃ r => ∃ new, r.val = out.val ++ new ∧ List.Forall₂ (PowerOk Q.val P) (powList n.val) new ⦄ := by
  unfold code.push_powers
  have hn2 : n.val / 2 ≤ 6 := by omega
  have p6 : 2 ^ (n.val / 2) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hn2
  step as ⟨i, ei⟩
  have hib : i.val < System.Platform.numBits := by have := System.Platform.numBits_eq; rw [ei]; omega
  step as ⟨i1, ei1⟩
  have vi1 : i1.val = 2 ^ (n.val / 2) := by
    rw [ei1, Nat.one_shiftLeft, ei]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hpos : 1 ≤ i1.val := by rw [vi1]; exact Nat.one_le_two_pow
  step as ⟨count, ecount⟩
  have vc : count.val = 2 ^ (n.val / 2) - 1 := by rw [ecount, vi1]
  have hcp : (alloc.vec.Vec.deref coset.points).val.map (·.val) = (List.range 8192).map P := by
    simpa [alloc.vec.Vec.deref] using hP
  step with push_group_spec Q hQ hQ' out (by omega) _ P hcp 1#u64 7#usize (by simp) as ⟨n1, o1, e1, f1⟩
  have l1 : o1.val.length ≤ 2 ^ 17 := by rw [e1, List.length_append, ← f1.length_eq]; simp; omega
  step with push_group_spec Q hQ hQ' o1 l1 _ P hcp 8#u64 7#usize (by simp) as ⟨n2, o2, e2, f2⟩
  have l2 : o2.val.length ≤ 2 ^ 17 := by
    rw [e2, e1, List.length_append, List.length_append, ← f1.length_eq, ← f2.length_eq]; simp; omega
  step with push_group_spec Q hQ hQ' o2 l2 _ P hcp 64#u64 count (by omega) as ⟨n3, o3, e3, f3⟩
  step as ⟨i2, ei2⟩
  step as ⟨i3, ei3⟩
  have vi3 : i3.val = 64 * 2 ^ (n.val / 2) := by
    rw [ei3, ei2, Nat.shiftLeft_eq, mul_comm]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right 64 p6) (by simp [U64.size, U64.numBits, UScalarTy.numBits]))
  have l3 : o3.val.length ≤ 2 ^ 17 := by
    rw [e3, e2, e1, List.length_append, List.length_append, List.length_append, ← f1.length_eq, ← f2.length_eq,
      ← f3.length_eq]; simp; omega
  step with push_group_spec Q hQ hQ' o3 l3 _ P hcp i3 count (by omega) as ⟨n4, o4, e4, f4⟩
  refine ⟨n1 ++ n2 ++ n3 ++ n4, by rw [e4, e3, e2, e1]; simp, ?_⟩
  unfold powList
  rw [← vc]
  refine List.rel_append (List.rel_append (List.rel_append ?_ ?_) ?_) ?_
  · simpa using f1
  · simpa using f2
  · simpa using f3
  · simpa [vi3] using f4

end Refine.Registry.Code
