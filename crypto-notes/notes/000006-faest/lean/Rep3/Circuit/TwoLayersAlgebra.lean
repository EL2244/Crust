import Rep3.Spec.TwoLayers
import Rep3.Circuit.Bytes
/-! The identities behind the gadget for two layers of S-boxes. -/
namespace Faest.Rep3
namespace TwoLayers
open Tower (lo hi Y)
open Lean.Grind (Semiring)
variable {ι κ : Type}

theorem sum_nil (f : ι → B8) : sum [] f = 0 := rfl
theorem sum_cons (a : ι) (l) (f : ι → B8) : sum (a :: l) f = f a + sum l f := rfl
theorem sum_append (l m : List ι) (f : ι → B8) : sum (l ++ m) f = sum l f + sum m f := by
  induction l <;> simp only [List.nil_append, List.cons_append, sum_nil, sum_cons] <;> grind
theorem sum_congr {f g : ι → B8} : ∀ {l : List ι}, (∀ i ∈ l, f i = g i) → sum l f = sum l g
  | [], _ => rfl
  | _ :: _, h => by rw [sum_cons, sum_cons, h _ (.head _), sum_congr fun i hi => h i (.tail _ hi)]
theorem sum_add (l : List ι) (f g : ι → B8) : sum l f + sum l g = sum l fun i => f i + g i := by
  induction l <;> simp only [sum_nil, sum_cons] <;> grind
theorem sum_mul (l : List ι) (f : ι → B8) (c) : (sum l fun i => f i * c) = sum l f * c := by
  induction l <;> simp only [sum_nil, sum_cons] <;> grind
theorem sum_map (l : List κ) (g : κ → ι) (f : ι → B8) : sum (l.map g) f = sum l fun i => f (g i) := List.foldr_map ..
theorem sum_filter {p : ι → Bool} {f : ι → B8} (h : ∀ i, p i = false → f i = 0) (l : List ι) : sum (l.filter p) f = sum l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a
    · rw [List.filter_cons_of_neg (by simp [e]), sum_cons, h a e, ih]; grind
    · rw [List.filter_cons_of_pos e, sum_cons, sum_cons, ih]

theorem mem_toSix {i j} : j ∈ toSix i ↔ i ≤ j ∧ j ≤ 6 := by rw [toSix, List.mem_range'_1]; omega
theorem toSix_cons {i} (h : i ≤ 6) : toSix i = i :: toSix (i + 1) := by
  rw [toSix, show 7 - i = 7 - (i + 1) + 1 by omega]; rfl

theorem frob_succ (x : B8) (k : Nat) : x ^ 2 ^ (k + 1) = x ^ 2 ^ k * x ^ 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_two]; exact Semiring.pow_add ..
theorem frob_zero (x : B8) : x ^ 2 ^ 0 = x := by grind
theorem frob_add (x y : B8) (k : Nat) : (x + y) ^ 2 ^ k = x ^ 2 ^ k + y ^ 2 ^ k := by
  induction k with
  | zero => simp only [frob_zero]
  | succ k ih => simp only [frob_succ, ih]; generalize x ^ 2 ^ k = a, y ^ 2 ^ k = b; grind
theorem frob_mul (x y : B8) (k : Nat) : (x * y) ^ 2 ^ k = x ^ 2 ^ k * y ^ 2 ^ k := Lean.Grind.CommSemiring.mul_pow ..
theorem frob_one (k : Nat) : (1 : B8) ^ 2 ^ k = 1 := Semiring.one_pow _
theorem frob_frob (x : B8) (j k : Nat) : (x ^ 2 ^ j) ^ 2 ^ k = x ^ 2 ^ (j + k) := by
  induction k with
  | zero => exact frob_zero _
  | succ k ih => rw [← Nat.add_assoc, frob_succ, frob_succ, ih]

def fromBits (b : Nat → Bool) (l : List Nat) : B8 := sum l fun i => if b i then byte (2 ^ i) else 0
theorem fromBits_eq : ∀ x : B8, fromBits x.val.getLsbD (List.range 8) = x := by decide +kernel

theorem pow256 (x : B8) : x ^ 2 ^ 8 = x := by
  have two : byte 2 ^ 2 ^ 8 = byte 2 := by
    rw [← frob_frob _ 4 4, show byte 2 ^ 2 ^ 4 = byte 0x5e by decide +kernel]; decide +kernel
  have pw (i : Nat) : (byte 2 ^ i) ^ 2 ^ 8 = byte 2 ^ i := by
    induction i with
    | zero => exact frob_one _
    | succ i ih => exact (frob_mul (byte 2 ^ i) (byte 2) 8).trans (by rw [ih, two]; rfl)
  have z : (0 : B8) ^ 2 ^ 8 = 0 := by
    have := frob_add 0 0 8
    rwa [GF.add_eq_zero_iff.2 rfl, GF.add_eq_zero_iff.2 rfl] at this
  have all (b) (l : List Nat) (h : ∀ i ∈ l, byte (2 ^ i) = byte 2 ^ i) : fromBits b l ^ 2 ^ 8 = fromBits b l := by
    unfold fromBits
    induction l with
    | nil => exact z
    | cons i l ih =>
      rw [sum_cons, frob_add, ih fun j hj => h j (.tail _ hj), h i (.head _)]
      split; rw [pw]; rw [z]
  have := all x.val.getLsbD (List.range 8) (by decide +kernel)
  rwa [fromBits_eq] at this

theorem has_add {x y : B8} (hx : Subfield.F16.Has x) (hy : Subfield.F16.Has y) : Subfield.F16.Has (x + y) :=
  (frob_add x y 4).trans (congr (congrArg _ hx) hy)
theorem has_zero : Subfield.F16.Has 0 := show (0 : B8) ^ 16 = 0 by grind
theorem has_hi (x : B8) : Subfield.F16.Has (hi x) := by
  show (x + x ^ 2 ^ 4) ^ 2 ^ 4 = x + x ^ 2 ^ 4
  rw [frob_add, frob_frob, pow256]; exact Semiring.add_comm ..
theorem has_lo (x : B8) : Subfield.F16.Has (lo x) := by
  show (x + hi x * Y) ^ 2 ^ 4 = x + hi x * Y
  rw [frob_add, frob_mul, show hi x ^ 2 ^ 4 = hi x from has_hi x, show Y ^ 2 ^ 4 = Y + 1 by decide +kernel]
  unfold Tower.hi; grind
theorem has_both (x : B8) : Subfield.F16.Has (lo x + hi x) := has_add (has_lo x) (has_hi x)

theorem rest_zero (x : B8) : rest x 0 = x ^ 254 := by
  show x ^ 2 * (x ^ 4 * (x ^ 8 * (x ^ 16 * (x ^ 32 * (x ^ 64 * (x ^ 128 * 1)))))) = _
  grind
theorem rest_step (x : B8) {i} (h : i ≤ 6) : rest x i = x ^ 2 ^ (i + 1) * rest x (i + 1) := by rw [rest, toSix_cons h]; rfl

/-! The first layer -/

/-- The algebraic degree is below `n`. -/
def Below : Nat → (B8 → B8) → Prop
  | 0, f => ∀ x, f x = 0
  | n + 1, f => ∀ e, Below n fun x => f x + f (x + e)

theorem Below.congr {n} {f g : B8 → B8} (h : Below n f) (e : ∀ x, g x = f x) : Below n g := by rwa [funext e]

theorem Below.lin {n} {f g : B8 → B8} (hf : Below n f) (hg : Below n g) (c : B8) : Below n fun x => f x + c * g x := by
  induction n generalizing f g with
  | zero => intro x; have := hf x; have := hg x; grind
  | succ n ih => exact fun e => (ih (hf e) (hg e)).congr (by clear ih; grind)

theorem Below.mul {n} {f φ : B8 → B8} (hφ : ∀ a b, φ (a + b) = φ a + φ b) (hf : Below n f) (c : B8) :
    Below (n + 1) fun x => (φ x + c) * f x := by
  induction n generalizing f c with
  | zero => intro e x; have := hf x; have := hf (x + e); grind
  | succ n ih => exact fun e => ((ih (hf e) (c + φ e)).lin hf (φ e)).congr fun x => by simp only [hφ]; clear ih hφ; grind

theorem below_inverse : Below 8 (· ^ 254) := by
  have (l : List Nat) : Below (l.length + 1) fun x : B8 => l.foldr (fun j acc => x ^ 2 ^ (j + 1) * acc) 1 := by
    induction l with
    | nil => exact fun _ _ => GF.add_eq_zero_iff.2 rfl
    | cons j l ih => exact (ih.mul (φ := (· ^ 2 ^ (j + 1))) (frob_add · · _) 0).congr fun x => by rw [Semiring.add_zero]; rfl
  exact (this (toSix 0)).congr fun x => (rest_zero x).symm

theorem Below.coefficient {n f S} (h : Below n f) (hS : n ≤ S.length) (m) : coefficient f S m = 0 := by
  induction S generalizing n f with
  | nil => cases Nat.le_zero.1 hS; exact h m
  | cons i S ih =>
    cases n with
    | zero => exact ih (n := 0) (fun x => GF.add_eq_zero_iff.2 ((h _).trans (h _).symm)) (Nat.zero_le _)
    | succ n => exact ih (h _) (Nat.le_of_succ_le_succ hS)

theorem taylor (b : Nat → Bool) (m : B8) (l : List Nat) (f : B8 → B8) :
    (sum (subsets l) fun S => coefficient f S m * .ofBool (S.all b)) = f (m + fromBits b l) := by
  induction l generalizing f with
  | nil => show f m * 1 + 0 = f (m + 0); rw [Semiring.add_zero m]; grind
  | cons i l ih =>
    simp only [subsets, sum_append, sum_map, coefficient, List.all_cons, Bool.and_comm (b i), GF.ofBool_and, ← Semiring.mul_assoc]
    rw [sum_mul, ih, ih, show fromBits b (i :: l) = (if b i then byte (2 ^ i) else 0) + fromBits b l from rfl]
    clear ih
    generalize byte (2 ^ i) = e, fromBits b l = r
    cases b i
    · show _ + _ * 0 = f (m + (0 + r)); rw [show 0 + r = r by grind]; grind
    · show _ + _ * 1 = f (m + (e + r)); rw [show m + (e + r) = m + r + e by grind]; grind

theorem lookUp (m r : B8) : (sum monomials fun S => coefficient (· ^ 254) S m * .ofBool (S.all r.val.getLsbD)) = (m + r) ^ 254 := by
  rw [monomials, sum_filter, taylor, fromBits_eq]
  intro S h
  rw [below_inverse.coefficient (by simp at h; omega)]; exact Semiring.zero_mul _

theorem mem_subsets {S l} : S ∈ subsets l ↔ S.Sublist l := by
  induction l generalizing S with
  | nil => simp [subsets]
  | cons i l ih => simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]; grind

theorem mem_monomials {S} : S ∈ monomials ↔ S.Sublist (List.range 8) ∧ S.length ≤ 7 := by
  rw [monomials, List.mem_filter, mem_subsets, decide_eq_true_eq]

theorem monomials_sub {S T} (h : S ∈ monomials) (k : List.Sublist T S) : T ∈ monomials :=
  mem_monomials.2 ⟨k.trans (mem_monomials.1 h).1, Nat.le_trans k.length_le (mem_monomials.1 h).2⟩

/-! The second layer -/

theorem telescope (R X t P : Nat → B8) (h7 : t 7 = P 7) (hP : ∀ j, j ≤ 6 → P j = X (j + 1) * P (j + 1)) (d : Nat) : ∀ i, i + d = 6 →
    (sum (toSix i) fun j => R j * (t j + t (j + 1) * X (j + 1))) =
      R i * (t i + P i) + sum (toSix (i + 1)) fun j => (R j + R (j - 1) * X j) * (t j + P j) := by
  induction d with
  | zero =>
    rintro i (rfl : i = 6)
    show R 6 * (t 6 + t 7 * X 7) + 0 = _ + 0
    rw [hP 6 (by omega), h7]; clear hP; grind
  | succ d ih =>
    intro i h
    rw [toSix_cons (by omega), sum_cons, ih (i + 1) (by omega), toSix_cons (i := i + 1) (by omega), sum_cons, hP i (by omega),
      Nat.add_sub_cancel]
    clear ih hP; grind

end TwoLayers
open TwoLayers

theorem twoLayersIdentity : TwoLayersIdentity := by
  intro x s t s0 t7
  refine ⟨fun i hi => ?_, congrArg (t 0 + ·) (rest_zero x)⟩
  refine (telescope (fun j => s (j - i) ^ 2 ^ i) (x ^ 2 ^ ·) t (rest x) t7 (fun _ => rest_step x) (6 - i) i (by omega)).trans ?_
  rw [Nat.sub_self, s0, frob_one, Lean.Grind.Semiring.one_mul]
  refine congrArg (t i + rest x i + ·) (sum_congr fun j hj => ?_)
  have := mem_toSix.1 hj
  simp only [frob_add, frob_mul, frob_frob]
  rw [Nat.sub_add_cancel (by omega), Nat.sub_right_comm]

theorem TwoLayers.solve_eq {x : B8} {s t e f : Nat → B8} (s0 : s 0 = 1) (t7 : t 7 = 1)
    (he : ∀ k, 1 ≤ k → k ≤ 6 → e k = s k + s (k - 1) * x ^ 2 ^ k)
    (hf : ∀ i, i ≤ 6 → f i = sum (toSix i) fun j => s (j - i) ^ 2 ^ i * (t j + t (j + 1) * x ^ 2 ^ (j + 1))) :
    solve e f 7 0 + t 0 = x ^ 254 := by
  have key (n) : ∀ i, i ≤ 6 → 7 ≤ n + i → solve e f n i = t i + rest x i := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro i h k
      rw [solve, (hf i h).trans ((twoLayersIdentity x s t s0 t7).1 i h)]
      refine (by clear ih he hf; grind : ∀ a b c : B8, b = c → a + b + c = a) _ _ _ (sum_congr fun j hj => ?_)
      have := mem_toSix.1 hj
      rw [ih j (by omega) (by omega), he _ (by omega) (by omega)]
  rw [key 7 0 (by omega) (by omega), ← rest_zero]; clear key he hf; grind

end Faest.Rep3
