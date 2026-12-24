import Model.Smooth.Vec
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp tsum

/-- exp(−x²/2t); t is a variance. -/
noncomputable def rho (t x : ℝ) : ℝ := exp (-(x * x / (2 * t)))
/-- Σ_{k ∈ ℤ} exp(−(k − c)²/2t). -/
noncomputable def th (t c : ℝ) : ℝ := tsum All (fun k : Int => rho t ((k : ℝ) - c))

variable {s t t' c c' x y : ℝ}

theorem th_sq_nonneg (x : ℝ) : 0 ≤ x * x := by
  have := OrderedRing.sq_nonneg (a := x); grind

theorem inv_anti' {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have ia := Noise.inv_pos' ha
  have ib := Noise.inv_pos' hb
  have ma := Field.mul_inv_cancel (a := a) (by grind)
  have mb := Field.mul_inv_cancel (a := b) (by grind)
  have k := Noise.mul_le_right (c := a⁻¹ * b⁻¹) (Noise.mul_nonneg' (by grind) (by grind)) h
  generalize a⁻¹ = ja at *
  generalize b⁻¹ = jb at *
  have e1 : a * (ja * jb) = jb := by grind
  have e2 : b * (ja * jb) = ja := by grind
  rwa [e1, e2] at k

theorem div_pos' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]; exact Noise.mul_pos' ha (Noise.inv_pos' hb)

theorem mul_self_pos' {h : ℝ} (hh : h ≠ 0) : 0 < h * h := by
  have := OrderedRing.sq_pos hh; grind

theorem rho_pos (t x : ℝ) : 0 < rho t x := exp_pos _

theorem rho_nonneg (t x : ℝ) : 0 ≤ rho t x := Std.le_of_lt (rho_pos t x)

theorem rho_zero (t : ℝ) : rho t 0 = 1 := by
  unfold rho
  rw [show -((0 : ℝ) * 0 / (2 * t)) = 0 by rw [Field.div_eq_mul_inv]; generalize (2 * t)⁻¹ = j; grind, exp_zero]

theorem rho_neg (t x : ℝ) : rho t (-x) = rho t x := by
  unfold rho; rw [show -x * -x = x * x by grind]

theorem rho_anti (ht : 0 < t) (h : x * x ≤ y * y) : rho t y ≤ rho t x := by
  unfold rho
  apply exp_le_exp
  have j := Noise.inv_pos' (a := 2 * t) (by grind)
  have k := Noise.mul_le_right (c := (2 * t)⁻¹) (by grind) h
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  generalize (2 * t)⁻¹ = i at *
  generalize x * x * i = A at *
  generalize y * y * i = B at *
  grind

theorem rho_le_one (ht : 0 < t) (x : ℝ) : rho t x ≤ 1 := by
  rw [← rho_zero t]
  exact rho_anti ht (by have := th_sq_nonneg x; grind)

theorem rho_mono (ht : 0 < t) (h : t ≤ t') (x : ℝ) : rho t x ≤ rho t' x := by
  unfold rho
  apply exp_le_exp
  have k := Noise.mul_le_left (th_sq_nonneg x) (inv_anti' (a := 2 * t) (b := 2 * t') (by grind) (by grind))
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  generalize x * x * (2 * t)⁻¹ = A at *
  generalize x * x * (2 * t')⁻¹ = B at *
  grind

set_option linter.unusedVariables false in
theorem rho_scale {h : ℝ} (hh : h ≠ 0) (ht : 0 < t) (x : ℝ) : rho (h * h * t) (h * x) = rho t x := by
  unfold rho
  congr 2
  have mh := Field.mul_inv_cancel hh
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  generalize h⁻¹ = jh at *
  generalize t⁻¹ = jt at *
  generalize (2 : ℝ)⁻¹ = j2 at *
  grind

theorem square_poly (s v w y x js jv jw : ℝ) (h0 : w = s + v) (hs : s * js = 1) (hv : v * jv = 1) (hw : w * jw = 1) :
    x * x * js + (y - x) * (y - x) * jv = y * y * jw + (x - y * s * jw) * (x - y * s * jw) * (js * jv * w) := by
  have e1 : js * jv * w = js + jv := by rw [h0]; grind
  have e2 : s * jw * (js * jv * w) = jv := by grind
  have e3 : jv = jw + s * jw * jv := by
    have : jv = (w * jw) * jv := by grind
    rw [h0] at this; grind
  have e4 : (x - y * s * jw) * (x - y * s * jw) * (js * jv * w)
      = x * x * (js * jv * w) - 2 * x * y * (s * jw * (js * jv * w))
        + y * y * s * jw * (s * jw * (js * jv * w)) := by grind
  rw [e4, e2, e1]
  grind

theorem rho_mul (hs : 0 < s) (ht : 0 < t) (a x y : ℝ) :
    rho s (x - a) * rho t (y - x) = rho (s + t) (y - a) * rho (s * t / (s + t)) (x - (a + (y - a) * s / (s + t))) := by
  unfold rho
  rw [← exp_add, ← exp_add]
  congr 1
  have h := square_poly s t (s + t) (y - a) (x - a) s⁻¹ t⁻¹ (s + t)⁻¹ rfl (Field.mul_inv_cancel (by grind))
    (Field.mul_inv_cancel (by grind)) (Field.mul_inv_cancel (by grind))
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv]
  generalize (s + t)⁻¹ = jw at *
  generalize s + t = w at *
  generalize s⁻¹ = js at *
  generalize t⁻¹ = jt at *
  generalize (2 : ℝ)⁻¹ = j2 at *
  grind

theorem rho_tilt (ht : 0 < t) (μ x : ℝ) : rho t x * exp (μ * x) = exp (μ * μ * t / 2) * rho t (x - μ * t) := by
  unfold rho
  rw [← exp_add, ← exp_add]
  congr 1
  have mt := Field.mul_inv_cancel (a := t) (by grind)
  have m2 : (2 : ℝ) * 2⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  generalize t⁻¹ = jt at *
  generalize (2 : ℝ)⁻¹ = j2 at *
  grind

theorem rho_le_exp (ht : 0 < t) (y : ℝ) : rho t y ≤ exp (t / 2 - y) := by
  unfold rho
  apply exp_le_exp
  have mt := Field.mul_inv_cancel (a := t) (by grind)
  have m2 : (2 : ℝ) * 2⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have j := Noise.inv_pos' (a := 2 * t) (by grind)
  have k := Noise.mul_nonneg' (th_sq_nonneg (y - t)) (Std.le_of_lt j)
  simp only [Field.div_eq_mul_inv, Field.inv_mul] at *
  generalize t⁻¹ = jt at *
  generalize (2 : ℝ)⁻¹ = j2 at *
  have e : (y - t) * (y - t) * (j2 * jt) = y * y * (j2 * jt) - y + t * j2 := by grind
  rw [e] at k
  generalize y * y * (j2 * jt) = A at *
  generalize t * j2 = B at *
  grind

noncomputable def thA (t u : ℝ) : ℝ := tsum All (fun n : Nat => rho t ((n : ℝ) + u))

theorem exp_neg_one_le : exp (-1) ≤ 1 / 2 := by
  have h1 := add_one_le_exp 1
  have h2 := exp_mul_exp_neg 1
  have h3 := exp_pos (-1)
  have k := Noise.mul_le_right (c := exp (-1)) (Std.le_of_lt h3) h1
  rw [h2] at k
  grind

theorem thA_hasSum (ht : 0 < t) (u : ℝ) : HasSum All (fun n : Nat => rho t ((n : ℝ) + u)) (thA t u) := by
  have h0 := exp_pos (-1)
  have h1 := exp_neg_one_le
  have g : SumLe All (fun n : Nat => exp (-1) ^ n) 2 := sumLe_geom (Std.le_of_lt h0) (by grind) (by grind)
  have g2 := g.mul_left (c := exp (t / 2 - u)) (Std.le_of_lt (exp_pos _))
  refine SumLe.hasSum (B := exp (t / 2 - u) * 2) (g2.mono (fun _ h => h) (fun n _ => ?_)) (fun n _ => rho_nonneg _ _)
  refine Std.le_trans (rho_le_exp ht _) ?_
  rw [← exp_nat_mul, ← exp_add, show t / 2 - ((n : ℝ) + u) = t / 2 - u + (n : ℝ) * -1 by grind]
  exact Std.le_refl _

theorem thA_anti (ht : 0 < t) {u u' : ℝ} (h0 : 0 ≤ u) (h : u ≤ u') : thA t u' ≤ thA t u := by
  refine (thA_hasSum ht u').le (thA_hasSum ht u).ub (fun _ h => h) (fun n _ => rho_anti ht ?_)
  have := Noise.cast_nonneg (K := ℝ) n
  exact Noise.mul_le_mul4 (by grind) (by grind) (by grind) (by grind)

theorem thA_step (ht : 0 < t) (u : ℝ) : thA t u = rho t u + thA t (u + 1) := by
  have a : HasSum (fun n : Nat => n = 0) (fun n : Nat => rho t ((n : ℝ) + u)) (rho t (((0 : Nat) : ℝ) + u)) :=
    hasSum_single (f := fun n : Nat => rho t ((n : ℝ) + u)) 0 (rho_nonneg _ _)
  have b0 : HasSum All (fun n : Nat => rho t (((n + 1 : Nat) : ℝ) + u)) (thA t (u + 1)) :=
    (thA_hasSum ht (u + 1)).congr (fun _ => Iff.rfl) (fun n _ => by
      rw [Noise.cast_add, Noise.cast_one]; congr 1; grind)
  have b : HasSum (fun n : Nat => 1 ≤ n) (fun n : Nat => rho t ((n : ℝ) + u)) (thA t (u + 1)) :=
    (hasSum_bij (f := fun n : Nat => rho t ((n : ℝ) + u)) (T := All) (fun n : Nat => n + 1) (fun _ _ => by omega)
      (fun _ _ _ _ h => by omega) (fun n hn => ⟨n - 1, trivial, by omega⟩)).1 b0
  have c := a.union b (T := All) (fun n h => by omega) (fun n => ⟨fun _ => by omega, fun _ => trivial⟩)
  rw [(thA_hasSum ht u).unique c, Noise.cast_zero, show (0 : ℝ) + u = u by grind]

theorem th_hasSum' (ht : 0 < t) (c : ℝ) :
    HasSum All (fun k : Int => rho t ((k : ℝ) - c)) (thA t (-c) + thA t (1 + c)) := by
  refine hasSum_int (f := fun k : Int => rho t ((k : ℝ) - c)) ?_ ?_
  · exact (thA_hasSum ht (-c)).congr (fun _ => Iff.rfl) (fun n _ => by
      rw [Ring.intCast_natCast, Ring.sub_eq_add_neg])
  · exact (thA_hasSum ht (1 + c)).congr (fun _ => Iff.rfl) (fun n _ => by
      rw [Ring.intCast_neg, Ring.intCast_add, Ring.intCast_natCast, Ring.intCast_one, ← rho_neg]; congr 1; grind)

theorem th_eq (ht : 0 < t) (c : ℝ) : th t c = thA t (-c) + thA t (1 + c) := (th_hasSum' ht c).tsum_eq

theorem th_hasSum (ht : 0 < t) (c : ℝ) : HasSum All (fun k : Int => rho t ((k : ℝ) - c)) (th t c) := by
  rw [th_eq ht]; exact th_hasSum' ht c

theorem th_pos (ht : 0 < t) (c : ℝ) : 0 < th t c := by
  have a := (th_hasSum ht c).term_le (a := 0) trivial
  have b := rho_pos t (((0 : Int) : ℝ) - c)
  grind

theorem th_add_int (ht : 0 < t) (c : ℝ) (n : Int) : th t (c + n) = th t c := by
  have a := (hasSum_bij (f := fun k : Int => rho t ((k : ℝ) - c)) (T := All) (S := All) (fun k : Int => k - n)
    (fun _ _ => trivial) (fun _ _ _ _ h => by omega) (fun k _ => ⟨k + n, trivial, by omega⟩)).2 (th_hasSum ht c)
  refine (th_hasSum ht (c + n)).unique (a.congr (fun _ => Iff.rfl) (fun k _ => ?_))
  rw [Ring.intCast_sub]; congr 1; grind

theorem th_mono (ht : 0 < t) (h : t ≤ t') (c : ℝ) : th t c ≤ th t' c :=
  (th_hasSum ht c).le (th_hasSum (by grind) c).ub (fun _ h => h) (fun _ _ => rho_mono ht h _)

theorem th_between (ht : 0 < t) (c : ℝ) : 2 * thA t 1 ≤ th t c ∧ th t c ≤ 2 + 2 * thA t 1 := by
  obtain ⟨n, h1, h2⟩ := exists_floor (-c)
  rw [← th_add_int ht c n, th_eq ht]
  have a1 := thA_anti ht (u := -(c + n)) (u' := 1) (by grind) (by grind)
  have a2 := thA_anti ht (u := 1 + (c + n)) (u' := 1) (by grind) (by grind)
  have a3 := thA_anti ht (u := 0) (u' := -(c + n)) (by grind) (by grind)
  have a4 := thA_anti ht (u := 0) (u' := 1 + (c + n)) (by grind) (by grind)
  have a5 := thA_step ht 0
  rw [rho_zero, show (0 : ℝ) + 1 = 1 by grind] at a5
  generalize thA t (-(c + n)) = A at *
  generalize thA t (1 + (c + n)) = B at *
  generalize thA t 0 = C at *
  generalize thA t 1 = E at *
  constructor <;> grind

theorem th_le_add_two (ht : 0 < t) (c c' : ℝ) : th t c ≤ th t c' + 2 := by
  have a := (th_between ht c).2
  have b := (th_between ht c').1
  grind

theorem hasSum_residues {N : Nat} (hN : 0 < N) {f : Int → ℝ} {g : Nat → ℝ}
    (h : ∀ j, j < N → HasSum All (fun k : Int => f (N * k + j)) (g j)) : HasSum All f (sumTo N g) := by
  have a := (hasSum_sigma (S := fun j : Nat => j < N) (T := fun _ => All) (F := fun j (k : Int) => f (N * k + j))
    (g := g) h).2 (hasSum_range N (fun j hj => (h j hj).nonneg))
  refine (hasSum_bij (f := f) (S := All) (fun p : Nat × Int => (N : Int) * p.2 + p.1) (fun _ _ => trivial)
    (fun p p' hp hp' e => ?_) (fun k _ => ?_)).1 a
  · have m : ∀ (j : Nat) (k : Int), j < N → ((N : Int) * k + j) % N = j := fun j k hj => by
      rw [Int.add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have e1 : (p.1 : Int) = p'.1 := by rw [← m p.1 p.2 hp.1, ← m p'.1 p'.2 hp'.1, e]
    have e2 : (N : Int) * p.2 = N * p'.2 := by omega
    have e3 := Int.eq_of_mul_eq_mul_left (by omega : (N : Int) ≠ 0) e2
    exact Prod.ext (by omega) e3
  · have h1 := Int.emod_nonneg k (by omega : (N : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos k (by omega : (0 : Int) < N)
    have h3 := Int.mul_ediv_add_emod k N
    refine ⟨((k % N).toNat, k / N), ⟨by show (k % N).toNat < N; omega, trivial⟩, ?_⟩
    show (N : Int) * (k / N) + ((k % N).toNat : Int) = k
    omega

theorem th_split (ht : 0 < t) {N : Nat} (hN : 0 < N) (c : ℝ) :
    sumTo N (fun j => th t ((c - (j : ℝ)) / (N : ℝ))) = th ((N : ℝ) * N * t) c := by
  have n0 : (0 : ℝ) < (N : ℝ) := Noise.cast_pos hN
  have T : 0 < (N : ℝ) * N * t := Noise.mul_pos' (Noise.mul_pos' n0 n0) ht
  refine HasSum.unique (hasSum_residues (f := fun k : Int => rho ((N : ℝ) * N * t) ((k : ℝ) - c)) hN (fun j _ => ?_))
    (th_hasSum T c)
  refine (th_hasSum ht _).congr (fun _ => Iff.rfl) (fun k _ => ?_)
  rw [← rho_scale (h := (N : ℝ)) (by grind) ht, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast,
    Ring.intCast_natCast]
  congr 1
  have m := Field.mul_inv_cancel (a := (N : ℝ)) (by grind)
  rw [Field.div_eq_mul_inv]
  generalize (N : ℝ)⁻¹ = i at *
  grind

theorem grid_hasSum (ht : 0 < t) {h : ℝ} (hh : h ≠ 0) (c : ℝ) :
    HasSum All (fun k : Int => rho t (h * (k : ℝ) - c)) (th (t / (h * h)) (c / h)) := by
  have T : 0 < t / (h * h) := div_pos' ht (mul_self_pos' hh)
  refine (th_hasSum T _).congr (fun _ => Iff.rfl) (fun k _ => ?_)
  have m := Field.mul_inv_cancel hh
  rw [← rho_scale hh T]
  congr 1
  · simp only [Field.div_eq_mul_inv, Field.inv_mul]
    generalize h⁻¹ = i at *
    grind
  · rw [Field.div_eq_mul_inv]
    generalize h⁻¹ = i at *
    grind

end Sm
