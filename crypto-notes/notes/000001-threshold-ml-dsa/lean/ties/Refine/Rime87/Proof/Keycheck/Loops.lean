import Refine.Rime87.Proof.Keycheck.Corr
/-! # keycheck.rs: the three inner loops of a turn of LogMgf -/
namespace Rime.Mldsa87.MaskedForm.Tie.Mgf
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

theorem or_nonneg (x y : I64) : 0 ≤ (x ||| y).val ↔ 0 ≤ x.val ∧ 0 ≤ y.val := by
  have h := @BitVec.msb_or _ x.bv y.bv
  simp only [BitVec.msb_eq_toInt] at h
  show 0 ≤ (x.bv ||| y.bv).toInt ↔ 0 ≤ x.bv.toInt ∧ 0 ≤ y.bv.toInt
  rw [← Bool.decide_or, decide_eq_decide] at h
  omega
theorem limit_eq : keycheck.LIMIT = ok 134217728#i64 := by unfold keycheck.LIMIT; rfl
theorem one_eq : keycheck.ONE = ok 1073741824#i64 := by unfold keycheck.ONE; rfl
/-- The value at place n. -/
def at' {ty : IScalarTy} {N : Usize} (e : Array (IScalar ty) N) (n : ℕ) : ℤ := (e.val[n]!).val
theorem at_set {ty : IScalarTy} {N : Usize} (e : Array (IScalar ty) N) (i : Usize) (x : IScalar ty) (h : i.val < N.val) (n : ℕ) :
    at' (e.set i x) n = if n = i.val then x.val else at' e n := by
  simp only [at', Array.set_val_eq]
  split_ifs with hn
  · rw [hn, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by simpa using h)]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
theorem index_at {ty : IScalarTy} {N : Usize} (e : Array (IScalar ty) N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize e i ⦃ x => x.val = at' e i.val ⦄ := spec_mono (index_get e i h) fun _ hx => by rw [hx]; rfl
theorem update_at {ty : IScalarTy} {N : Usize} (e : Array (IScalar ty) N) (i : Usize) (x : IScalar ty) (h : i.val < N.val) :
    Array.update e i x ⦃ r => ∀ n, at' r n = if n = i.val then x.val else at' e n ⦄ :=
  spec_mono (Array.update_spec e i x (by simpa using h)) fun _ hr n => by rw [hr, at_set e i x h]
/-- The four places that no turn writes hold zero. -/
def Zeros (e : Array I32 512#usize) : Prop := at' e 0 = 0 ∧ at' e 128 = 0 ∧ at' e 256 = 0 ∧ at' e 384 = 0
def held (x : ℤ) : ℤ := max (-2 ^ 27) (min x (2 ^ 27))
def Laid (a : Array I64 128#usize) (i : ℕ) (e : Array I32 512#usize) : Prop :=
  ∀ m, 1 ≤ m → m < i → at' e m = held (at' a m) ∧ at' e (256 - m) = -held (at' a m) ∧
    at' e (256 + m) = -held (at' a m) ∧ at' e (512 - m) = held (at' a m)

theorem mirror_spec (a : Array I64 128#usize) (e : Array I32 512#usize) (ha : ∀ m, 1 ≤ m → m < 128 → (at' a m).natAbs ≤ 2 ^ 50)
    (he : Zeros e) : keycheck.mirror a e ⦃ r => Zeros r.2 ∧ Laid a 128 r.2 ∧
      (0 ≤ r.1.val ↔ ∀ m, 1 ≤ m → m < 128 → |at' a m| ≤ 2 ^ 27) ⦄ := by
  unfold keycheck.mirror keycheck.mirror_loop
  refine range_loop _ 128 (fun i (x : Array I32 512#usize × I64) => 1 ≤ i ∧ Zeros x.1 ∧ Laid a i x.1 ∧
    (0 ≤ x.2.val ↔ ∀ m, 1 ≤ m → m < i → |at' a m| ≤ 2 ^ 27)) _ _ _ rfl (by simp)
    ⟨le_rfl, he, fun m h1 h2 => absurd h2 (by simp; omega), by simp; intro m h1 h2; omega⟩ ?_ ?_
  · rintro i it it' ⟨s, o⟩ hi en ⟨h1, hz, hl, ho⟩
    unfold keycheck.mirror_loop.body
    dsimp only at *; rw [en]; simp only [bind_tc_ok, limit_eq, Std.lift]
    have hb := ha _ h1 hi
    refine spec_bind (index_at a i hi) fun x hx => ?_
    step as ⟨y, hy⟩
    step as ⟨z, hz'⟩
    refine spec_bind (index_at a i hi) fun x' hx' => ?_
    step as ⟨l, hl'⟩
    step as ⟨c, hc⟩
    have hc' : (IScalar.cast .I32 c).val = held (at' a i.val) := by
      rw [cast_64_32 c (by scalar_tac), hc, hl', hx']; rfl
    have hr : -2 ^ 27 ≤ held (at' a i.val) ∧ held (at' a i.val) ≤ 2 ^ 27 := by unfold held; omega
    generalize IScalar.cast .I32 c = v at hc'
    refine spec_bind (update_at s i v (by simp; omega)) fun s1 e1 => ?_
    step as ⟨j1, hj1⟩
    step as ⟨n1, hn1⟩
    refine spec_bind (update_at s1 j1 n1 (by simp; omega)) fun s2 e2 => ?_
    step as ⟨j2, hj2⟩
    step as ⟨n2, hn2⟩
    refine spec_bind (update_at s2 j2 n2 (by simp; omega)) fun s3 e3 => ?_
    step as ⟨j3, hj3⟩
    refine spec_bind (update_at s3 j3 v (by simp; omega)) fun s4 e4 => (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_, ?_⟩
    · simp only [Zeros, e1, e2, e3, e4] at hz ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
    · intro m m1 m2
      simp only [e1, e2, e3, e4]
      by_cases hm : m = i.val
      · subst hm
        refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
      · have := hl m m1 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
    · rw [or_nonneg, ho, hz', hy, hx]
      constructor
      · rintro ⟨p, q⟩ m m1 m2
        by_cases hm : m = i.val
        · subst hm; simp at q; omega
        · exact p m m1 (by omega)
      · intro p
        exact ⟨fun m m1 m2 => p m m1 (by omega), by have := p _ h1 (by omega); simp; omega⟩
  · rintro it ⟨s, o⟩ en ⟨-, h⟩
    unfold keycheck.mirror_loop.body
    dsimp only; rw [en]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem excess_spec (e : Array I32 512#usize) (c : I64) (he : ∀ m, 1 ≤ m → m < 128 → (at' e m).natAbs ≤ 2 ^ 27)
    (h0 : 0 ≤ c.val) (h1 : c.val ≤ 2 ^ 31) : keycheck.excess e c ⦃ r =>
      r.val = ∑ m ∈ Ico 1 128, max (2 * |at' e m| - c.val) 0 ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 35 ⦄ := by
  unfold keycheck.excess keycheck.excess_loop
  refine range_loop _ 128 (fun i (s : I64) => 1 ≤ i ∧ s.val = ∑ m ∈ Ico 1 i, max (2 * |at' e m| - c.val) 0 ∧ 0 ≤ s.val ∧
    s.val ≤ i * 2 ^ 28) _ _ _ rfl (by simp) ⟨le_rfl, by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' s hi en ⟨h1, hs, s0, s1⟩
    unfold keycheck.excess_loop.body
    dsimp only at *; rw [en]; simp only [bind_tc_ok, Std.lift]
    have hb := he _ h1 hi
    refine spec_bind (index_at e i (by simp; omega)) fun x hx => ?_
    have hc := cast_32_64 x
    generalize IScalar.cast .I64 x = x' at hc
    step as ⟨y, hy⟩
    have : 0 ≤ y.val ∧ y.val ≤ 2 ^ 27 := by rw [hy, hc, hx, Int.abs_eq_natAbs]; omega
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    step as ⟨p, hp⟩
    refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun t ht =>
      (spec_ok _).2 ⟨_, rfl, by omega, ?_, by omega, by push_cast; omega⟩
    rw [sum_Ico_succ_top h1, ← hs, ht, hp, hw, hz, hy, hc, hx]
  · rintro it s en ⟨-, h, h0, h1⟩
    unfold keycheck.excess_loop.body
    dsimp only; rw [en]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h, h0, by omega⟩

theorem cast128 (x : I64) : (IScalar.cast .I128 x).val = x.val := by simp
theorem cast_down (x : I128) (h : x.val.natAbs ≤ 2 ^ 62) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]
  show Int.bmod x.val 18446744073709551616 = _
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem mul_size {x y : ℤ} {A B : ℕ} (hx : x.natAbs ≤ A) (hy : y.natAbs ≤ B) : (x * y).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
theorem grow_spec (e : Array I32 512#usize) (f : Fin 256 → ℤ) (h : Doubled e f) (hf : Small (2 ^ 27) f) (sc : I128)
    (h1 : sc.val.natAbs ≤ 2 ^ 31) (a : Array I64 128#usize) : keycheck.grow e sc a ⦃ r => ∀ m : Fin 256, 1 ≤ m.val → m.val < 128 →
      at' r m = f m + sc.val * times f (conj f) m / 2 ^ 60 ∧ (at' r m).natAbs ≤ 2 ^ 34 ⦄ := by
  unfold keycheck.grow keycheck.grow_loop
  refine range_loop _ 128 (fun i (r : Array I64 128#usize) => ∀ m : Fin 256, 1 ≤ m.val → m.val < i →
      at' r m = f m + sc.val * times f (conj f) m / 2 ^ 60 ∧ (at' r m).natAbs ≤ 2 ^ 34) _ _ _ rfl (by simp)
    (fun m h1 h2 => absurd h2 (by simp; omega)) ?_ ?_
  · rintro i it it' s hi en hs
    unfold keycheck.grow_loop.body
    dsimp only at *; rw [en]; simp only [bind_tc_ok, Std.lift]
    have hi' : i.val < 256 := by omega
    have hb : (f ⟨_, hi'⟩).natAbs ≤ 2 ^ 27 := hf _
    refine spec_bind (index_at e i (by simp; omega)) fun x hx => ?_
    have hc : (IScalar.cast .I64 x).val = f ⟨_, hi'⟩ := by rw [cast_32_64, hx]; exact (h ⟨_, hi'⟩).1
    generalize IScalar.cast .I64 x = x' at hc
    refine spec_bind (correlation_spec e f h hf le_rfl i hi') fun y ⟨hy, hy'⟩ => ?_
    have hp := mul_size h1 hy'
    have hd := cast128 y
    generalize IScalar.cast .I128 y = y' at hd
    rw [← hd] at hp
    refine spec_bind (I128.mul_spec (by scalar_tac) (by scalar_tac)) fun p ep => ?_
    step as ⟨t, et, _⟩
    have et' : t.val = p.val / 2 ^ 60 := by rw [et, Scalar.shr_eq]
    have ht : t.val.natAbs ≤ 2 ^ 33 := by omega
    have hu := cast_down t (by omega)
    generalize IScalar.cast .I64 t = u at hu
    have hw : (x'.val + u.val).natAbs ≤ 2 ^ 34 := by omega
    refine spec_bind (I64.add_spec (by scalar_tac) (by scalar_tac)) fun w hw => ?_
    refine spec_bind (update_at s i w hi) fun r hr => (spec_ok _).2 ⟨_, rfl, fun m m1 m2 => ?_⟩
    rw [hr]
    split_ifs with hm
    · obtain rfl : m = ⟨_, hi'⟩ := Fin.ext hm
      exact ⟨by rw [hw, hc, hu, et', ep, hd, hy], by omega⟩
    · exact hs m m1 (by omega)
  · rintro it s en h
    unfold keycheck.grow_loop.body
    dsimp only; rw [en]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Rime.Mldsa87.MaskedForm.Tie.Mgf
