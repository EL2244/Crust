import Faest.Spec.Scheme
/-! Univariate polynomials as coefficient lists over a commutative ring; root bounds. -/
namespace Faest
namespace UPoly
open Lean.Grind
variable {K : Type} [CommRing K]

/-- constant term first -/
def evalLow : List K → K → K
  | [], _ => 0
  | a :: p, x => a + x * evalLow p x

/-- leading coefficient first -/
def evalHigh (s : K) (x : List K) : K := x.foldl (fun acc a => acc * s + a) 0

@[simp] theorem evalLow_nil (x : K) : evalLow [] x = 0 := rfl
@[simp] theorem evalLow_cons (a : K) (p : List K) (x : K) :
    evalLow (a :: p) x = a + x * evalLow p x := rfl

theorem evalLow_append (p q : List K) (x : K) :
    evalLow (p ++ q) x = evalLow p x + x ^ p.length * evalLow q x := by
  induction p with
  | nil => simp; grind
  | cons a p ih => simp only [List.cons_append, evalLow_cons, ih, List.length_cons, Semiring.pow_succ]; grind

theorem evalLow_of_all_zero {p : List K} (h : ∀ a ∈ p, a = 0) (x : K) : evalLow p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [evalLow_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), h a List.mem_cons_self]; grind

theorem evalLow_replicate_zero (n : Nat) (x : K) : evalLow (List.replicate n (0 : K)) x = 0 :=
  evalLow_of_all_zero (fun _ h => List.eq_of_mem_replicate h) x

theorem evalLow_replicate_zero_append (n : Nat) (p : List K) (x : K) :
    evalLow (List.replicate n 0 ++ p) x = x ^ n * evalLow p x := by
  rw [evalLow_append, evalLow_replicate_zero, List.length_replicate]; grind

theorem evalLow_map_mul (c : K) (p : List K) (x : K) :
    evalLow (p.map (c * ·)) x = c * evalLow p x := by
  induction p with
  | nil => simp; grind
  | cons a p ih => simp only [List.map_cons, evalLow_cons, ih]; grind

theorem evalLow_zipWith_add {p q : List K} (h : p.length = q.length) (x : K) :
    evalLow (List.zipWith (· + ·) p q) x = evalLow p x + evalLow q x := by
  induction p generalizing q with
  | nil => cases q with
    | nil => simp; grind
    | cons => simp at h
  | cons a p ih => cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.zipWith_cons_cons, evalLow_cons, ih (by simpa using h)]; grind

theorem foldl_horner (s c : K) (x : List K) :
    x.foldl (fun acc a => acc * s + a) c = c * s ^ x.length + evalHigh s x := by
  unfold evalHigh
  induction x generalizing c with
  | nil => simp; grind
  | cons a x ih =>
    simp only [List.foldl_cons, List.length_cons, Semiring.pow_succ]
    rw [ih, ih (0 * s + a)]; grind

@[simp] theorem evalHigh_nil (s : K) : evalHigh s [] = 0 := rfl

theorem evalHigh_cons (s a : K) (x : List K) :
    evalHigh s (a :: x) = a * s ^ x.length + evalHigh s x := by
  have := foldl_horner s (0 * s + a) x
  simp only [evalHigh, List.foldl_cons] at *; rw [this]; grind

theorem evalHigh_append (s : K) (x y : List K) :
    evalHigh s (x ++ y) = evalHigh s x * s ^ y.length + evalHigh s y := by
  rw [evalHigh, List.foldl_append, foldl_horner]; rfl

theorem evalHigh_eq_evalLow_reverse (s : K) (x : List K) : evalHigh s x = evalLow x.reverse s := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [evalHigh_cons, List.reverse_cons, evalLow_append, ih, List.length_reverse]
    simp only [evalLow_cons, evalLow_nil]; grind

theorem evalHigh_of_all_zero {x : List K} (h : ∀ a ∈ x, a = 0) (s : K) : evalHigh s x = 0 := by
  rw [evalHigh_eq_evalLow_reverse]; exact evalLow_of_all_zero (by simpa using h) s

/-- synthetic division by `X - r` -/
def quo (r : K) : List K → List K
  | [] => []
  | [_] => []
  | _ :: b :: q => evalLow (b :: q) r :: quo r (b :: q)

theorem length_quo (r : K) (p : List K) : (quo r p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons a p ih => cases p with
    | nil => rfl
    | cons b q => simp [quo, ih]

theorem evalLow_quo (r x : K) (p : List K) :
    evalLow p x = evalLow p r + (x - r) * evalLow (quo r p) x := by
  induction p with
  | nil => simp [quo]; grind
  | cons a p ih => cases p with
    | nil => simp [quo]; grind
    | cons b q =>
      rw [quo, evalLow_cons a, evalLow_cons a, evalLow_cons (evalLow (b :: q) r)]
      generalize evalLow (b :: q) x = u at *
      generalize evalLow (b :: q) r = v at *
      grind

theorem tail_zero_of_quo_zero (r : K) (p : List K) (h : ∀ a ∈ quo r p, a = 0) :
    ∀ a ∈ p.tail, a = 0 := by
  induction p with
  | nil => simp
  | cons a p ih => cases p with
    | nil => simp
    | cons b q =>
      rw [quo] at h
      have hq := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
      have h0 := h _ List.mem_cons_self
      simp only [List.tail_cons] at *
      rw [evalLow_cons, evalLow_of_all_zero hq] at h0
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · grind
      · exact hq c hc

variable (hK : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0)
include hK

/-- a non-zero polynomial with `m` coefficients has fewer than `m` roots -/
theorem roots_lt {p : List K} (hp : ∃ a ∈ p, a ≠ 0) {l : List K} (hl : l.Nodup)
    (h : ∀ x ∈ l, evalLow p x = 0) : l.length < p.length := by
  induction l generalizing p with
  | nil => obtain ⟨a, ha, _⟩ := hp; exact List.length_pos_of_mem ha
  | cons r l ih =>
    have hr := h r List.mem_cons_self
    rw [List.nodup_cons] at hl
    have hq : ∃ a ∈ quo r p, a ≠ 0 := by
      apply Classical.byContradiction; intro hn
      have hz : ∀ a ∈ quo r p, a = 0 := fun a ha =>
        Classical.byContradiction fun hne => hn ⟨a, ha, hne⟩
      have ht := tail_zero_of_quo_zero r p hz
      obtain ⟨a, ha, hne⟩ := hp
      cases p with
      | nil => simp at ha
      | cons b q =>
        simp only [List.tail_cons] at ht
        rw [evalLow_cons, evalLow_of_all_zero ht] at hr
        rcases List.mem_cons.1 ha with rfl | ha
        · apply hne; grind
        · exact hne (ht a ha)
    have := ih hq hl.2 (fun x hx => by
      have e := evalLow_quo r x p
      rw [h x (List.mem_cons_of_mem _ hx), hr] at e
      rcases hK (x - r) (evalLow (quo r p) x) (by grind) with h1 | h1
      · have : x = r := by grind
        subst this; exact absurd hx hl.1
      · exact h1)
    rw [length_quo] at this; simp only [List.length_cons]; omega

theorem roots_lt_high {p : List K} (hp : ∃ a ∈ p, a ≠ 0) {l : List K} (hl : l.Nodup)
    (h : ∀ x ∈ l, evalHigh x p = 0) : l.length < p.length := by
  have := roots_lt hK (p := p.reverse) (by simpa using hp) hl
    (fun x hx => by rw [← evalHigh_eq_evalLow_reverse]; exact h x hx)
  simpa using this

/-- `p(x) = c` when a non-constant coefficient is non-zero -/
theorem solutions_lt {p : List K} (hp : ∃ a ∈ p.tail, a ≠ 0) (c : K) {l : List K} (hl : l.Nodup)
    (h : ∀ x ∈ l, evalLow p x = c) : l.length < p.length := by
  cases p with
  | nil => simp at hp
  | cons b q =>
    obtain ⟨a, ha, hne⟩ := hp
    have := roots_lt hK (p := (b - c) :: q) ⟨a, List.mem_cons_of_mem _ ha, hne⟩ hl (fun x hx => by
      have := h x hx; simp only [evalLow_cons] at *; grind)
    simpa using this

theorem solutions_lt_high {p : List K} (hp : ∃ a ∈ p.dropLast, a ≠ 0) (c : K) {l : List K}
    (hl : l.Nodup) (h : ∀ x ∈ l, evalHigh x p = c) : l.length < p.length := by
  have := solutions_lt hK (p := p.reverse) (by simpa [List.tail_reverse] using hp) c hl
    (fun x hx => by rw [← evalHigh_eq_evalLow_reverse]; exact h x hx)
  simpa using this

omit hK in
/-- A non-zero polynomial that has a root has a non-zero non-constant coefficient. -/
theorem dropLast_ne_zero_of_root {p : List K} (hp : ∃ a ∈ p, a ≠ 0) {s : K} (h : evalHigh s p = 0) :
    ∃ a ∈ p.dropLast, a ≠ 0 := by
  apply Classical.byContradiction; intro hn
  have hz : ∀ a ∈ p.dropLast, a = 0 := fun a ha =>
    Classical.byContradiction fun hne => hn ⟨a, ha, hne⟩
  obtain ⟨a, ha, hne⟩ := hp
  have hnil : p ≠ [] := List.ne_nil_of_mem ha
  have e := List.dropLast_concat_getLast hnil
  rw [← e, evalHigh_append, evalHigh_of_all_zero hz, evalHigh_cons, evalHigh_nil] at h
  rw [← e] at ha
  rcases List.mem_append.1 ha with ha | ha
  · exact hne (hz a ha)
  · simp only [List.mem_singleton] at ha
    simp only [List.length_nil, Semiring.pow_zero] at h
    apply hne; rw [ha]; grind

end UPoly
end Faest
