import Refine.GlazeSamples.Statement.Check4
/-! # A true witness passes the check -/
noncomputable section
namespace Refine.GlazeSamples.Score.Passing
open Finset Polynomial
open Glaze (F)

section
variable {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B] (φ : A →ₐ[F] B) (s : Input) (O : List ℤ × List ℤ) (G z : List ℤ) (k : ℕ → A) (D : A)
theorem map_two (b p u) : φ (two k D b p u) = two (φ <| k ·) (φ D) b p u := by
  have : u % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold two; generalize u % 4 = n at this; interval_cases n <;> rfl
theorem map_one' (b i u) : φ (one k D b i u) = one (φ <| k ·) (φ D) b i u := by unfold one; split <;> rfl
theorem map_adjoint (i) : φ (adjoint k i) = adjoint (φ <| k ·) i := by unfold adjoint; split_ifs <;> simp
theorem map_lift (x : F) : φ (inK x) = inK x := φ.commutes x
theorem map_constraints : (constraints s O G z k D).map φ = constraints s O G z (φ <| k ·) (φ D) := by
  simp only [constraints, List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_ofFn, Function.comp_def, map_add, map_sub, map_mul, map_pow, map_sum,
    map_intCast, map_ofNat, onJ, onJ', value, fit, kc, turned, squares, map_two, map_one', map_adjoint, map_lift]
theorem map_weighed (chi : List A) : φ (weighed s O G z k D chi) = weighed s O G z (φ <| k ·) (φ D) (chi.map φ) := by
  rw [weighed, weighed, ← map_constraints, map_list_sum, List.map_zipWith, List.zipWith_map]; simp only [map_mul]
end

/-- p has degree n at most, with c as its coefficient there. -/
def Top (n : ℕ) (p : Kq[X]) (c : Kq) : Prop := p.natDegree ≤ n ∧ p.coeff n = c
namespace Top
variable {n m : ℕ} {p q : Kq[X]} {c d : Kq}
theorem add (a : Top n p c) (b : Top n q d) : Top n (p + q) (c + d) := ⟨natDegree_add_le_of_degree_le a.1 b.1, by rw [coeff_add, a.2, b.2]⟩
theorem neg (a : Top n p c) : Top n (-p) (-c) := ⟨by rw [natDegree_neg]; exact a.1, by rw [coeff_neg, a.2]⟩
theorem sub (a : Top n p c) (b : Top n q d) : Top n (p - q) (c - d) := by simpa only [sub_eq_add_neg] using a.add b.neg
theorem mul (a : Top n p c) (b : Top m q d) : Top (n + m) (p * q) (c * d) :=
  ⟨natDegree_mul_le_of_le a.1 b.1, by rw [coeff_mul_add_eq_of_natDegree_le a.1 b.1, a.2, b.2]⟩
theorem const (c : Kq) : Top 0 (C c) c := ⟨(natDegree_C c).le, coeff_C_zero⟩
theorem zero : Top n 0 0 := ⟨by simp, coeff_zero n⟩
theorem int (x : ℤ) : Top 0 (x : Kq[X]) x := by simpa using const x
theorem nat (x : ℕ) [x.AtLeastTwo] : Top 0 (ofNat(x) : Kq[X]) ofNat(x) := by simpa only [map_ofNat] using const ofNat(x)
theorem lifted (x : F) : Top 0 (inK x) (inK x) := const _
theorem left (a : Top 0 p c) (b : Top m q d) : Top m (p * q) (c * d) := by simpa using a.mul b
theorem right (a : Top n p c) (b : Top 0 q d) : Top n (p * q) (c * d) := a.mul b
theorem pow (a : Top n p c) : ∀ e, Top (e * n) (p ^ e) (c ^ e)
  | 0 => by simpa using const 1
  | e + 1 => by rw [pow_succ p, pow_succ c, add_mul, one_mul]; exact (pow a e).mul a
theorem sq (a : Top 1 p c) : Top 2 (p ^ 2) (c ^ 2) := a.pow 2
theorem cube (a : Top 1 p c) : Top 3 (p ^ 3) (c ^ 3) := a.pow 3
theorem power (a : Top 0 p c) (e) : Top 0 (p ^ e) (c ^ e) := by simpa using a.pow e
theorem sum {ι} (S : Finset ι) {f : ι → Kq[X]} {g : ι → Kq} (h : ∀ i, Top n (f i) (g i)) : Top n (∑ i ∈ S, f i) (∑ i ∈ S, g i) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i _ => (h i).1, by rw [finsetSum_coeff]; exact sum_congr rfl fun i _ => (h i).2⟩
end Top

/-- The same through a map e, so that sums and products stay those of a ring A. -/
def Via {A : Type} [CommRing A] [Algebra F A] (e : A →ₐ[F] Kq[X]) (n : ℕ) (p : A) (c : Kq) : Prop := Top n (e p) c
variable {A : Type} [CommRing A] [Algebra F A] {e : A →ₐ[F] Kq[X]}
namespace Via
variable {n m : ℕ} {p q : A} {c d : Kq}
theorem add (a : Via e n p c) (b : Via e n q d) : Via e n (p + q) (c + d) := by rw [Via, map_add]; exact Top.add a b
theorem neg (a : Via e n p c) : Via e n (-p) (-c) := by rw [Via, map_neg]; exact Top.neg a
theorem sub (a : Via e n p c) (b : Via e n q d) : Via e n (p - q) (c - d) := by rw [Via, map_sub]; exact Top.sub a b
theorem mul (a : Via e n p c) (b : Via e m q d) : Via e (n + m) (p * q) (c * d) := by rw [Via, map_mul]; exact Top.mul a b
theorem zero : Via e n 0 0 := by rw [Via, map_zero]; exact Top.zero
theorem int (x : ℤ) : Via e 0 (x : A) x := by rw [Via, map_intCast]; exact Top.int x
theorem nat (x : ℕ) [x.AtLeastTwo] : Via e 0 (ofNat(x) : A) ofNat(x) := by rw [Via, map_ofNat]; exact Top.nat x
theorem lifted (x : F) : Via e 0 (inK x) (inK x) := by rw [Via, inK, e.commutes]; exact Top.lifted x
theorem left (a : Via e 0 p c) (b : Via e m q d) : Via e m (p * q) (c * d) := by rw [Via, map_mul]; exact Top.left a b
theorem right (a : Via e n p c) (b : Via e 0 q d) : Via e n (p * q) (c * d) := a.mul b
theorem sq (a : Via e 1 p c) : Via e 2 (p ^ 2) (c ^ 2) := by rw [Via, map_pow]; exact Top.sq a
theorem cube (a : Via e 1 p c) : Via e 3 (p ^ 3) (c ^ 3) := by rw [Via, map_pow]; exact Top.cube a
theorem power (a : Via e 0 p c) (i) : Via e 0 (p ^ i) (c ^ i) := by rw [Via, map_pow]; exact Top.power a i
theorem sum {ι} (S : Finset ι) {f : ι → A} {g : ι → Kq} (h : ∀ i, Via e n (f i) (g i)) : Via e n (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by rw [Via, map_sum]; exact Top.sum S h
end Via

section
variable (s : Input) (O : List ℤ × List ℤ) (G z : List ℤ) {k : ℕ → A} {w : ℕ → Kq} {D : A} {E : Kq} (h : ∀ p, Via e 1 (k p) (w p)) (d : Via e 1 D E)
include h d
theorem top_two (b p u) : Via e 1 (two k D b p u) (two w E b p u) := by
  have : u % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold two; generalize u % 4 = n at this; interval_cases n
  exacts [d, h _, h _, h _]
theorem top_one (b i u) : Via e 1 (one k D b i u) (one w E b i u) := by unfold one; split; exacts [h _, d]
theorem top_onJ (T) : Via e 4 (onJ s k D T) (onJ s w E T) :=
  .sum _ fun _ => (Via.int _).left ((((top_two h d ..).mul (top_one h d ..)).mul (top_one h d ..)).mul (top_one h d ..))
theorem top_onJ' (T) : Via e 3 (onJ' s k D T) (onJ' s w E T) := .sum _ fun _ => (Via.int _).left (((top_two h d ..).mul (top_two h d ..)).mul (top_one h d ..))
theorem top_value (r) : Via e 1 (value s k D r) (value s w E r) := ((Via.int _).left d).add (.sum _ fun _ => (Via.int _).left (h _))
omit h in
theorem top_fit (r) {t c} (a : Via e 2 t c) : Via e 4 (fit s D r t) (fit s E r c) := a.mul (a.sub ((Via.int _).left d.sq))
omit d
theorem top_kc (t) : Via e 1 (kc s k t) (kc s w t) := .sum _ fun i => .right (by unfold adjoint; split_ifs; exacts [h _, .zero, (h _).neg]) (.int _)
theorem top_turned (M t) : Via e 1 (turned k M t) (turned w M t) := .sum _ fun _ => (Via.int _).left (h _)
theorem top_squares (a n) : Via e 2 (squares k a n) (squares w a n) := .sum _ fun _ => (h _).sq
include d
attribute [local irreducible] onJ onJ' Via kc turned value Finset.sum in
theorem top_constraints : List.Forall₂ (Via e 4) (constraints s O G z k D) (constraints s O G z w E) := by
  have v := top_value s h d; have q := top_squares h; have two := Via.nat (e := e) 2
  have big : Via e 0 (4101 ^ 2) (4101 ^ 2) := (Via.nat 4101).power 2
  have pad := ((v 4).add (v 5)).add (h 471)
  have cut (M) := (Via.sum (range 256) fun t => (top_kc s h t).mul (top_turned h M t)).add (pad.mul (top_turned h M 256))
  have each {α} (l : List α) {f g} (a : ∀ x, Via e 4 (f x) (g x)) : List.Forall₂ (Via e 4) (l.map f) (l.map g) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; exact fun x _ => a x
  unfold constraints
  refine List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append (each _ fun p => ?_) (each _ fun p => ?_)) ?_)
    (each _ fun p => ?_)) ?_) ?_) (each _ fun j => ?_)
  · exact (((h p).mul ((h p).sub d)).mul ((h p).sub (two.left d))).mul ((h p).sub ((Via.nat 3).left d))
  · exact ((h p).mul ((h p).sub d)).mul d.sq
  · exact .cons (((h _).sq.sub d.sq).mul d.sq) .nil
  · exact (((h _).mul d).sub ((h _).mul (h _))).mul d.sq
  · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))
    · exact Via.sub (n := 4) ((h 466).mul d.cube) (top_onJ s h d fun j => if j = 31 then 1 else 0)
    · exact Via.sub (n := 4) (Via.sub (n := 4) (((h 470).sub (v 2)).mul d.cube) (top_onJ s h d _)) ((h 466).mul (top_onJ' s h d _))
    · exact Via.sub (n := 4) (Via.sub (n := 4) (Via.add (n := 4) (top_onJ s h d _) ((h 466).mul (top_onJ' s h d _))) (((h 470).add (v 3)).mul d.cube)) ((h 465).sq.mul d.sq)
    · exact (((q 0 257).add (q 460 2)).add (((v 0).sub (big.left d)).mul d)).mul d.sq
    · exact top_fit s d _ ((((((Via.int _).left d).sub (v 1)).mul d).sub ((two.left (q 257 128)).sub (h _).sq)).sub (q 462 3))
    · exact (((Via.sum _ fun t => (top_kc s h t).sq).add pad.sq).add ((((two.left (v 4)).add (h _)).sub (((Via.int _).power 2).left d)).mul d)).mul d.sq
    · exact ((cut _).sub ((((two.power 16).left (v 6)).add (v 7)).mul d)).mul d.sq
    · exact ((cut _).sub (((((two.power 20).left (v 8)).add (v 9)).sub ((Via.nat 16).left (v 7))).mul d)).mul d.sq
    · exact top_fit s d _ (((h _).mul (((Via.int _).left ((v 6).add (v 8))).add ((Via.int _).left (h _)))).add
        (((((((Via.lifted _).sub (.int _)).left d).sub (h _)).sub (v 10))).mul d))
  · rw [List.ofFn_eq_map, List.ofFn_eq_map]
    exact each _ fun i => (((h _).add ((Via.lifted _).left (h _))).sub ((Via.lifted _).left d)).mul d.cube
  · exact ((((h _).mul d).add ((h _).mul (.sum _ fun _ => (Via.int _).left (h _)))).sub ((Via.int _).left d.sq)).mul d.sq
end
theorem top_weighed (s O G z) {k : ℕ → Kq[X]} {w : ℕ → Kq} {D : Kq[X]} {E : Kq} (h : ∀ p, Top 1 (k p) (w p)) (d : Top 1 D E) (chi : List Kq) : Top 4 (weighed s O G z k D (chi.map C)) (weighed s O G z w E chi) := by
  have a : List.Forall₂ (Top 4) _ _ := top_constraints (e := AlgHom.id F _) s O G z h d
  unfold weighed; generalize constraints s O G z k D = x, constraints s O G z w E = y at a
  induction a generalizing chi with
  | nil => simpa using Top.zero
  | cons e _ ih => cases chi with
    | nil => simpa using Top.zero
    | cons c chi => simpa using ((Top.const c).left e).add (ih chi)

theorem solves : Solves := by
  intro s O G z chi M w M' mu D t
  let g := weighed s O G z (fun p => C (M p) + X * C (inK (w p))) (X : Kq[X]) (chi.map C)
  have top : Top 4 g (weighed s O G z (inK <| w ·) 1 chi) := top_weighed s O G z (fun p =>
    ⟨natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le_of_le natDegree_X_le (natDegree_C _).le), by simp⟩) ⟨natDegree_X_le, coeff_X_one⟩ chi
  have none : weighed s O G z (inK <| w ·) 1 chi = (0 : Kq) := by
    have := map_constraints (Algebra.ofId F Kq) s O G z w 1
    rw [map_one] at this
    rw [weighed, show constraints s O G z (inK <| w ·) (1 : Kq) = _ from this.symm]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_zipWith, List.getElem_map, t _ (List.getElem_mem _), map_zero, mul_zero]
  have at' (x : Kq) : weighed s O G z (fun p => M p + x * inK (w p)) x chi = g.coeff 0 + g.coeff 1 * x + g.coeff 2 * x ^ 2 + g.coeff 3 * x ^ 3 := by
    have := map_weighed ((aeval x : Kq[X] →ₐ[Kq] Kq).restrictScalars F) s O G z (fun p => C (M p) + X * C (inK (w p))) X (chi.map C)
    simp only [AlgHom.restrictScalars_apply, map_add, map_mul, aeval_C, aeval_X, List.map_map, Function.comp_def, Algebra.algebraMap_self, RingHom.id_apply,
      List.map_id'] at this
    rw [← this, show weighed _ _ _ _ _ _ _ = g from rfl, aeval_eq_sum_range' (Nat.lt_succ_of_le top.1)]
    simp [sum_range_succ, top.2, none]
  have y (x : F) : weighed s O G z (fun p => M p + inK (x * w p)) (inK x) chi =
      g.coeff 0 + g.coeff 1 * inK x + g.coeff 2 * inK x ^ 2 + g.coeff 3 * inK x ^ 3 := by simp only [inK, map_mul]; exact at' _
  have h2 : algebraMap F Kq 2⁻¹ * 2 = 1 := by rw [← map_ofNat (algebraMap F Kq) 2, ← map_mul, show (2⁻¹ * 2 : F) = 1 by decide +kernel, map_one]
  have h6 : algebraMap F Kq 6⁻¹ * 6 = 1 := by rw [← map_ofNat (algebraMap F Kq) 6, ← map_mul, show (6⁻¹ * 6 : F) = 1 by decide +kernel, map_one]
  simp only [solved, proven, y, at']
  simp only [inK, map_zero, map_one, map_neg, map_ofNat, Algebra.smul_def, sum_range_succ, sum_range_zero, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  generalize algebraMap F Kq 2⁻¹ = a, algebraMap F Kq 6⁻¹ = b, g.coeff 0 = c0, g.coeff 1 = c1, g.coeff 2 = c2, g.coeff 3 = c3 at *
  have e1 : a * (c0 + c1 * 1 + c2 * 1 ^ 2 + c3 * 1 ^ 3 + (c0 + c1 * -1 + c2 * (-1) ^ 2 + c3 * (-1) ^ 3)) - (c0 + c1 * 0 + c2 * 0 ^ 2 + c3 * 0 ^ 3) = c2 := by
    linear_combination (c0 + c2) * h2
  have e2 : a * (c0 + c1 * 1 + c2 * 1 ^ 2 + c3 * 1 ^ 3 - (c0 + c1 * -1 + c2 * (-1) ^ 2 + c3 * (-1) ^ 3)) = c1 + c3 := by linear_combination (c1 + c3) * h2
  rw [e1, e2]
  have e3 : b * (c0 + c1 * 2 + c2 * 2 ^ 2 + c3 * 2 ^ 3 - (c0 + c1 * 0 + c2 * 0 ^ 2 + c3 * 0 ^ 3) - 4 * c2 - 2 * (c1 + c3)) = c3 := by linear_combination c3 * h6
  rw [e3]; ring

end Refine.GlazeSamples.Score.Passing
