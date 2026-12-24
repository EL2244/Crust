import Refine.SeedEngine.Proof.Fields.Calc
/-! # Products and powers modulo p and X^26 - X - 9, computed on lists of coefficients

The functions run inside the kernel. They give Rabin's test: X^(p^26) = X, and X^(p^13) - X and X^(p^2) - X have inverses. -/
namespace Refine.SeedEngine.Proof.Rabin
open Refine.SeedEngine.Proof.Rings

/-- k l, with all items of l evaluated first. -/
def forceL (l : List ℕ) : (List ℕ → List ℕ) → List ℕ :=
  List.rec (fun k => k []) (fun a _ ih k => Nat.rec (ih fun m => k (0 :: m)) (fun n _ => ih fun m => k (n.succ :: m)) a) l
theorem forceL_eq : ∀ (l : List ℕ) (k : List ℕ → List ℕ), forceL l k = k l
  | [], _ => rfl
  | 0 :: l, k => forceL_eq l fun m => k (0 :: m)
  | (n + 1) :: l, k => forceL_eq l fun m => k ((n + 1) :: m)

/-- c a + m. -/
def axpy (c : ℕ) (a : List ℕ) : List ℕ → List ℕ :=
  List.rec (fun m => m) (fun x _ ih m =>
    List.casesOn m (Nat.mul c x :: ih []) fun y m => Nat.add (Nat.mul c x) y :: ih m) a
/-- The product of two polynomials. -/
def conv (a b : List ℕ) : List ℕ := List.rec [] (fun c _ ih => axpy c a (0 :: ih)) b
/-- The product, reduced. -/
def mulR (a b : List ℕ) : List ℕ := forceL (conv a b) fun w => forceL (w.drop 26) fun hi =>
  forceL (axpy 9 hi (axpy 1 (0 :: hi) (w.take 26))) fun v => v.map fun c => Nat.mod c 1021
/-- Squares for each bit, and multiplies by a where it is set. -/
def ladder (a : List ℕ) (bits : List Bool) : List ℕ → List ℕ :=
  List.rec (fun acc => acc) (fun b _ ih acc => forceL (mulR acc acc) fun s => cond b (forceL (mulR s a) ih) (ih s)) bits
/-- a^p, and a^(p^n). -/
def frob (a : List ℕ) : List ℕ := ladder a [true, true, true, true, true, true, true, false, true] a
def frobs (n : ℕ) : List ℕ → List ℕ := Nat.rec (fun a => a) (fun _ ih a => forceL (frob a) ih) n

def x1 : List ℕ := 0 :: 1 :: List.replicate 24 0
def one : List ℕ := 1 :: List.replicate 25 0
def t13 : List ℕ := [755, 512, 710, 302, 644, 932, 662, 17, 825, 971, 580, 663, 52, 544, 463, 944, 349, 181, 772, 754, 610, 419, 594,
  787, 842, 440]
def u13 : List ℕ := [491, 821, 404, 477, 738, 149, 897, 566, 147, 830, 1014, 345, 906, 173, 244, 584, 743, 386, 717, 608, 602, 323, 584,
  602, 468, 347]
def u2 : List ℕ := [1011, 228, 558, 748, 973, 121, 925, 679, 5, 452, 1017, 360, 216, 715, 654, 352, 518, 581, 750, 521, 643, 872, 638,
  204, 416, 501]
theorem first_half : frobs 13 x1 = t13 := by decide +kernel
theorem second_half : frobs 13 t13 = x1 := by decide +kernel
theorem inverse13 : mulR (axpy 1020 x1 t13) u13 = one := by decide +kernel
theorem inverse2 : forceL (frobs 2 x1) (fun t => mulR (axpy 1020 x1 t) u2) = one := by decide +kernel

variable {R : Type} [CommRing R] (x : R)
/-- The value at x. -/
def ev : List ℕ → R
  | [] => 0
  | a :: l => a + x * ev l

theorem ev_axpy (c : ℕ) : ∀ a m : List ℕ, ev x (axpy c a m) = c * ev x a + ev x m
  | [], m => by simp [axpy, ev]
  | a :: l, [] => by
    show ev x (c * a :: axpy c l []) = _
    rw [ev, ev, ev_axpy c l []]; simp only [ev]; push_cast; ring
  | a :: l, y :: m => by
    show ev x ((c * a + y) :: axpy c l m) = _
    rw [ev, ev, ev, ev_axpy c l m]; push_cast; ring
theorem ev_conv (a : List ℕ) : ∀ b : List ℕ, ev x (conv a b) = ev x a * ev x b
  | [] => by simp [conv, ev]
  | c :: b => by
    show ev x (axpy c a (0 :: conv a b)) = _
    rw [ev_axpy, ev, ev, ev_conv a b]; push_cast; ring
theorem ev_split : ∀ (n : ℕ) (l : List ℕ), ev x l = ev x (l.take n) + x ^ n * ev x (l.drop n)
  | 0, l => by simp [ev]
  | n + 1, [] => by simp [ev]
  | n + 1, a :: l => by rw [List.take_succ_cons, List.drop_succ_cons, ev, ev, ev_split n l]; ring
theorem ev_zeros : ∀ n, ev x (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, ev, ev_zeros n]; simp
theorem ev_x1 : ev x x1 = x := by simp [x1, ev, ev_zeros, -List.reduceReplicate]
theorem ev_one : ev x one = 1 := by simp [one, ev, ev_zeros, -List.reduceReplicate]

variable {x} (hp : ((1021 : ℕ) : R) = 0) (hx : x ^ 26 = x + 9)
include hp in
theorem ev_mod : ∀ l : List ℕ, ev x (l.map fun c => Nat.mod c 1021) = ev x l
  | [] => rfl
  | a :: l => by
    have e : ((a % 1021 : ℕ) : R) = a := by
      conv_rhs => rw [← Nat.mod_add_div a 1021]
      rw [Nat.cast_add, Nat.cast_mul, hp, zero_mul, add_zero]
    rw [List.map_cons, ev, ev, ev_mod l]
    exact congrArg (· + _) e
include hp hx
theorem ev_mulR (a b : List ℕ) : ev x (mulR a b) = ev x a * ev x b := by
  rw [mulR, forceL_eq, forceL_eq, forceL_eq, ev_mod hp, ev_axpy, ev_axpy, ← ev_conv, ev_split x 26 (conv a b), hx, ev]
  push_cast; ring
theorem ev_ladder (a : List ℕ) : ∀ (bits : List Bool) (acc : List ℕ) (k : ℕ), ev x acc = ev x a ^ k →
    ev x (ladder a bits acc) = ev x a ^ bits.foldl (fun k b => 2 * k + b.toNat) k
  | [], _, _, h => h
  | b :: bits, acc, k, h => by
    have e : ladder a (b :: bits) acc = cond b (forceL (mulR (mulR acc acc) a) (ladder a bits)) (ladder a bits (mulR acc acc)) :=
      forceL_eq _ _
    rw [e, List.foldl_cons]
    cases b
    · refine ev_ladder a bits _ _ ?_
      rw [ev_mulR hp hx, h, ← pow_add]; congr 1; simp; omega
    · rw [cond_true, forceL_eq]
      refine ev_ladder a bits _ _ ?_
      rw [ev_mulR hp hx, ev_mulR hp hx, h, ← pow_add, ← pow_succ]; congr 1; simp; omega
theorem ev_frobs : ∀ (n : ℕ) (a : List ℕ), ev x (frobs n a) = ev x a ^ 1021 ^ n
  | 0, a => by rw [pow_zero, pow_one]; rfl
  | n + 1, a => by
    have e : frobs (n + 1) a = frobs n (frob a) := forceL_eq _ _
    have f : ev x (frob a) = ev x a ^ 1021 := ev_ladder hp hx a _ a 1 (pow_one _).symm
    rw [e, ev_frobs n, f, ← pow_mul, ← pow_succ']
omit hx in
theorem less_x (t : List ℕ) : ev x (axpy 1020 x1 t) = ev x t - x := by
  rw [ev_axpy, ev_x1]
  have : ((1020 : ℕ) : R) = -1 := by rw [eq_neg_iff_add_eq_zero, ← hp]; norm_num
  rw [this]; ring

theorem pow13 : ev x t13 = x ^ 1021 ^ 13 := by rw [← first_half, ev_frobs hp hx, ev_x1]
theorem rabin : x ^ 1021 ^ 26 = x ∧ IsUnit (x ^ 1021 ^ 13 - x) ∧ IsUnit (x ^ 1021 ^ 2 - x) := by
  refine ⟨?_, ?_, ?_⟩
  · have := ev_frobs hp hx 13 t13
    rw [second_half, ev_x1, pow13 hp hx, ← pow_mul, ← pow_add] at this
    exact this.symm
  · have := ev_mulR hp hx (axpy 1020 x1 t13) u13
    rw [inverse13, ev_one, less_x hp, pow13 hp hx] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  · have := ev_mulR hp hx (axpy 1020 x1 (frobs 2 x1)) u2
    have e := inverse2
    rw [forceL_eq] at e
    rw [e, ev_one, less_x hp, ev_frobs hp hx, ev_x1] at this
    exact IsUnit.of_mul_eq_one _ this.symm

end Refine.SeedEngine.Proof.Rabin
