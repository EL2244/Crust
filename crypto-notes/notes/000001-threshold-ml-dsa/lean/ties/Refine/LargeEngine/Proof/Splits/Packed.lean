import Refine.SeedEngine.Proof.Galois
/-! # Sums and products in the check ring, computed on numbers

A polynomial with natural coefficients is held as its value at 2^320, beside a bound on the sum of its coefficients. The functions run
inside the kernel, so they force each value before they go on. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Splits
open Finset Polynomial Refine.SeedEngine Refine.SeedEngine.Proof

/-- f x, with x evaluated first. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f n.succ) x
theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl
abbrev Num := ℕ × ℕ
def both (v : Num) (f : ℕ → ℕ → Num) : Num := Prod.rec (fun a b => force a fun n => force b fun s => f n s) v
theorem both_eq (v : Num) (f : ℕ → ℕ → Num) : both v f = f v.1 v.2 := by
  cases v
  simp only [both, force_eq]

@[irreducible] def base : ℕ := 2 ^ 320
def plus (v w : Num) : Num := both v fun a s => both w fun b t => (Nat.add a b, Nat.add s t)
def times (v w : Num) : Num := both v fun a s => both w fun b t => (Nat.mul a b, Nat.mul s t)
/-- The first k values of f modulo 2^64 as coefficients. -/
def pack (f : ℕ → ℕ) (k : ℕ) : Num :=
  (Nat.rec 0 (fun i acc => Nat.add acc (Nat.shiftLeft (Nat.mod (f i) (2 ^ 64)) (Nat.mul 320 i))) k, Nat.mul (2 ^ 64) k)
/-- x^256, if c is minus one. -/
def wrap (c : ℕ) : Num := (c * (base ^ 10 + base ^ 5 + base ^ 2 + 1), c * 4)
/-- The coefficients from place k on come down, where w holds x^k, and those below are taken modulo 2^64. -/
def foldAt (k : ℕ) (w v : Num) : Num := both v fun n s => cond (Nat.blt s base)
  (force (Nat.shiftRight n (Nat.mul 320 k)) fun h =>
    plus (pack (fun i => Nat.shiftRight n (Nat.mul 320 i)) k) (times (h, cond (Nat.beq h 0) 0 s) w)) (n, s)
def fold : Num → Num := foldAt 256 (wrap (2 ^ 64 - 1))
/-- The sum of A c times Y^c over c under k. -/
def hornerBy (red : Num → Num) (Y : Num) (k : ℕ) : (ℕ → Num) → Num :=
  Nat.rec (fun _ => (0, 0)) (fun _ ih A => red (plus (A 0) (times Y (ih fun c => A c.succ)))) k
def horner : Num → ℕ → (ℕ → Num) → Num := hornerBy fun v => fold (fold (fold v))

theorem pack_one (f : ℕ → ℕ) (k : ℕ) :
    (pack f k.succ).1 = Nat.add (pack f k).1 (Nat.shiftLeft (Nat.mod (f k) (2 ^ 64)) (Nat.mul 320 k)) := rfl
theorem pack_two (f : ℕ → ℕ) (k : ℕ) : (pack f k).2 = Nat.mul (2 ^ 64) k := rfl
theorem base_pos : 0 < base := by decide +kernel
theorem word_dvd : 2 ^ 64 ∣ base := by decide +kernel
theorem base_eq : base = 2 ^ 320 := by decide +kernel
theorem base_pow (i : ℕ) : 2 ^ (320 * i) = base ^ i := (pow_mul 2 320 i).trans (congrArg (· ^ i) base_eq.symm)

variable {R : Type} [CommRing R] {x y z : R} {v w : Num}
/-- v holds a polynomial with the value y at x. -/
def Rep (x : R) (v : Num) (y : R) : Prop :=
  ∃ p : ℕ[X], p.eval base = v.1 ∧ p.eval 1 ≤ v.2 ∧ p.eval₂ (Nat.castRingHom R) x = y

theorem Rep.plus (a : Rep x v y) (b : Rep x w z) : Rep x (plus v w) (y + z) := by
  obtain ⟨p, e, l, rfl⟩ := a
  obtain ⟨q, e', l', rfl⟩ := b
  rw [Splits.plus, both_eq, both_eq]
  exact ⟨p + q, by rw [eval_add, e, e']; rfl, by rw [eval_add]; exact Nat.add_le_add l l', eval₂_add _ _⟩
theorem Rep.times (a : Rep x v y) (b : Rep x w z) : Rep x (times v w) (y * z) := by
  obtain ⟨p, e, l, rfl⟩ := a
  obtain ⟨q, e', l', rfl⟩ := b
  rw [Splits.times, both_eq, both_eq]
  exact ⟨p * q, by rw [eval_mul, e, e']; rfl, by rw [eval_mul]; exact Nat.mul_le_mul l l', eval₂_mul _ _⟩
theorem Rep.zero (a : Rep x v y) (e : v.1 = 0) : y = 0 := by
  obtain ⟨p, e', -, rfl⟩ := a
  rw [e, eval_eq_sum, sum_def, sum_eq_zero_iff] at e'
  rw [show p = 0 from Polynomial.ext fun i => by_contra fun ne =>
    mul_ne_zero ne (pow_pos base_pos i).ne' (e' i (mem_support_iff.2 ne)), eval₂_zero]
theorem rep_zero : Rep x (0, 0) 0 := ⟨0, eval_zero, eval_zero.le, eval₂_zero _ _⟩
theorem Rep.step {n s : ℕ} (a : Rep x (n, s) y) (lt : s < base) : ∃ z, Rep x (n / base, s) z ∧ y = (n % base : ℕ) + x * z := by
  obtain ⟨p, e, l, rfl⟩ := a
  have d := p.X_mul_divX_add
  have e1 := congrArg (eval 1) d
  have eB := congrArg (eval base) d
  have ex := congrArg (eval₂ (Nat.castRingHom R) x) d
  simp only [eval_add, eval_mul, eval_X, eval_C, one_mul, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, Nat.coe_castRingHom] at e1 eB ex
  dsimp only at e l
  have c : p.coeff 0 < base := by omega
  refine ⟨_, ⟨p.divX, ?_, by dsimp only; omega, rfl⟩, ?_⟩
  · rw [← e, ← eB, Nat.mul_add_div base_pos, Nat.div_eq_of_lt c, add_zero]
  · rw [← e, ← eB, Nat.mul_add_mod, Nat.mod_eq_of_lt c, ← ex, add_comm]
theorem Rep.split {n s : ℕ} (a : Rep x (n, s) y) (lt : s < base) (k : ℕ) :
    ∃ z, Rep x (n / base ^ k, s) z ∧ y = along x k (fun i => n / base ^ i % base) + x ^ k * z := by
  induction k with
  | zero => exact ⟨y, by rwa [pow_zero, Nat.div_one], by simp [along]⟩
  | succ k ih =>
    obtain ⟨z, b, rfl⟩ := ih
    obtain ⟨u, c, rfl⟩ := b.step lt
    refine ⟨u, by rwa [pow_succ, ← Nat.div_div_eq_div_mul], ?_⟩
    simp only [along, sum_range_succ]
    ring

variable (two : (2 : R) ^ 64 = 0)
include two
theorem rep_pack (f : ℕ → ℕ) (k : ℕ) : Rep x (pack f k) (along x k f) := by
  induction k with
  | zero => exact ⟨0, eval_zero, eval_zero.le, by simp [along]⟩
  | succ k ih =>
    obtain ⟨p, e, l, r⟩ := ih
    refine ⟨p + C (f k % 2 ^ 64) * X ^ k, ?_, ?_, ?_⟩
    · rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, e, ← base_pow, ← Nat.shiftLeft_eq, pack_one,
        Nat.add_eq, Nat.shiftLeft_eq', Nat.mul_eq]
      rfl
    · rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, pack_two, Nat.mul_eq, Nat.mul_succ]
      rw [pack_two, Nat.mul_eq] at l
      exact Nat.add_le_add l (Nat.mod_lt _ (Nat.two_pow_pos 64)).le
    · rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, r, Nat.coe_castRingHom, cast_mod_pow two, along, along, sum_range_succ]
theorem cast_top : ((2 ^ 64 - 1 : ℕ) : R) = -1 := by
  rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, two, Nat.cast_one, zero_sub]

theorem Rep.foldAt {k : ℕ} (b : Rep x w (x ^ k)) (a : Rep x v y) : Rep x (foldAt k w v) y := by
  rw [Splits.foldAt, both_eq]
  cases lt : Nat.blt v.2 base
  · exact a
  obtain ⟨z, c, rfl⟩ := Rep.split (n := v.1) (s := v.2) a (Nat.blt_eq ▸ lt) k
  have shift (i : ℕ) : Nat.shiftRight v.1 (Nat.mul 320 i) = v.1 / base ^ i := by rw [← base_pow]; exact Nat.shiftRight_eq_div_pow _ _
  simp only [cond_true, force_eq, shift]
  rw [along_congr x (g := fun i => v.1 / base ^ i) fun i _ => cast_of_modEq two (Nat.mod_mod_of_dvd _ word_dvd), mul_comm]
  refine (rep_pack two _ _).plus (.times ?_ b)
  cases e : Nat.beq (v.1 / base ^ k) 0
  · exact c
  · rw [c.zero (Nat.eq_of_beq_eq_true e), Nat.eq_of_beq_eq_true e]
    exact rep_zero
omit two in
theorem rep_wrap (root : modulusK x = 0) {c : ℕ} (e : (c : R) = -1) : Rep x (wrap c) (x ^ 256) := by
  refine ⟨C c * (X ^ 10 + X ^ 5 + X ^ 2 + 1), ?_, ?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, wrap]
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, wrap, one_pow, Nat.reduceAdd, le_refl]
  · simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_one, Nat.coe_castRingHom, e]
    rw [modulusK] at root
    linear_combination -root
omit two in
theorem rep_hornerBy {red : Num → Num} (hr : ∀ v y, Rep x v y → Rep x (red v) y) (a : Rep x v y) (k : ℕ) :
    ∀ (A : ℕ → Num) (f : ℕ → R), (∀ c, Rep x (A c) (f c)) → Rep x (hornerBy red v k A) (∑ c ∈ range k, f c * y ^ c) := by
  induction k with
  | zero => exact fun _ _ _ => rep_zero
  | succ k ih =>
    intro A f h
    have := hr _ _ ((h 0).plus (a.times (ih _ _ fun c => h c.succ)))
    rw [mul_sum, sum_congr rfl fun c _ => show y * (f c.succ * y ^ c) = f (c + 1) * y ^ (c + 1) by rw [pow_succ]; ring] at this
    rw [sum_range_succ', pow_zero, mul_one, add_comm _ (f 0)]
    exact this

variable (root : modulusK x = 0)
include root
theorem Rep.fold (a : Rep x v y) : Rep x (fold v) y := (rep_wrap root (cast_top two)).foldAt two a
theorem rep_horner (a : Rep x v y) (k : ℕ) (A : ℕ → Num) (f : ℕ → R) (h : ∀ c, Rep x (A c) (f c)) :
    Rep x (horner v k A) (∑ c ∈ range k, f c * y ^ c) :=
  rep_hornerBy (fun _ _ b => ((b.fold two root).fold two root).fold two root) a k A f h

end Refine.LargeEngine.Proof.Splits
