import NistP.Models.P521Avx2.Vt
/-!
# P-521 on four AVX2 lanes, variable time: `[a]G + [b]P`

The windows of `b` as in `Mul`, for the point `±P`.  `A` is the odd one of `a` and `n - a`; it has 51 odd digits of ten signs and a
top digit, negated if `A = n - a`.  The number whose bits are read is `signs b + 2 ^ 520 (A / 2)`.
Nothing is said about when `Z ≠ 0`; `VtRuns` has inputs for which it is.
-/
set_option exponentiation.threshold 600

namespace NistP.Models.P521Avx2.Vt
open NistP.Link NistP.Sched

/-- The signs from place `p` on, turned round if `τ`. -/
def turned (τ : Bool) (p n : Nat) : List Sel := (List.range' p n).map (if τ then .nbit else .bit)

/-- Digit `j` of `m` in the odd multiples of `c` times point `r`; the bits of the number start at place `p`. -/
def fixedLook (τ : Bool) (c : Int) (r p m j : Nat) : Look :=
  if j + 1 = m then ⟨odd c 10, [(1, r)], if τ then .zero else .one, turned τ (p + 10 * j) 10⟩
  else ⟨odd c 9, [(1, r)], if τ then .nbit (p + 10 * j + 9) else .bit (p + 10 * j + 9), turned τ (p + 10 * j) 9⟩

def laneLooks (r : Nat) (l : Lane) : List Look :=
  [⟨lowTable, [(1, r)], l.signs.getD 4 .zero, l.signs.take 4⟩,
    ⟨highTable, [(1, r)], l.signs.getD 9 .zero, (l.signs.drop 5).take 4⟩, l.fixed]

def lane2 (τ : Bool) (j : Nat) : Lane := ⟨bitVars (10 * j) 10, fixedLook τ 1 1 520 52 j, 0⟩

/-- The points from `s` on, three at a time, with the weights `1024 ^ j`, `j < m`. -/
def weights (s m : Nat) : PLin := (List.range m).flatMap fun j => [0, 1, 2].map fun i => (1024 ^ j, s + 3 * j + i)

/-- Inputs `a, b, x, y`; point 0 is `±P`, point 1 is `G`. -/
def mul2Spec (init : List Pat) (τ flip even : Bool) : Link.Spec where
  nArg := 4
  nOut := 3
  nPt := 2
  abs := true
  looks := (List.range 52).flatMap fun j => laneLooks 0 (lane2 τ j)
  pre := { rep := Id.aff, pt := [(1, 0)], args := [.var 2, if flip then .neg (.var 3) else .var 3] } ::
    { rep := 7, pt := [(1, 1)] } :: init
  forbid := [[(1, 0)]]
  post := [{ rep := Id.jac, pt := (if even then [(-1, 0)] else []) ++ weights 2 52, args := vars 4 3 }]

def mul2Last (τ even : Bool) : List Act := ActM.build 0 do
  let (e, F, p) ← windows 0 ((List.range 52).reverse.map (lane2 τ))
  let q := if even then [[at' p 0, .neg (at' p 1)]] else []
  if even then
    let _ ← use No.neg (q.flatten ++ [F])
  ladder true F e q
  spread
  ladder false F e q

def mul2Check (free : Nat) (c : Code) (τ flip even : Bool) : Bool :=
  check (mul2Spec c.init τ flip even) free c
    (ActM.build 4 (tablesOf 0 (.var 2) (if flip then .neg (.var 3) else .var 3))) (mul2Last τ even)

/-! ## The value -/
open Finset

theorem digit_bits (x p n : Nat) : digit x (bitVars p n) = 2 * (x / 2 ^ p % 2 ^ n : ℕ) + 1 - 2 ^ n := by
  rw [digit, binary_bits]; simp [bitVars]

theorem binary_turned (x : Nat) : ∀ n p, binary ((turned true p n).map (Sel.eval x)) + x / 2 ^ p % 2 ^ n + 1 = 2 ^ n
  | 0, _ => by simp [turned, binary, Nat.mod_one]
  | n + 1, p => by
    have := binary_turned x n (p + 1)
    have e := Nat.toNat_testBit x p
    simp only [turned, List.range'_succ, List.map_cons, binary, Sel.eval, ite_true] at this ⊢
    rw [pow_succ 2 p, ← Nat.div_div_eq_div_mul] at this
    rw [pow_succ' 2 n, Nat.mod_mul]
    cases h : x.testBit p <;> simp only [h, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true] at e ⊢ <;> omega

theorem digit_turned (τ : Bool) (x p n : Nat) :
    digit x (turned τ p n) = sgn τ * (2 * (x / 2 ^ p % 2 ^ n : ℕ) + 1 - 2 ^ n) := by
  cases τ
  · exact (digit_bits x p n).trans (by simp [sgn])
  · have := binary_turned x n p
    have h : ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) := by push_cast; rfl
    simp only [digit, sgn, ite_true, show (turned true p n).length = n by simp [turned], h]
    omega

/-- Ten bits from place `p + 10 j` on. -/
def ten (x p j : Nat) : Nat := x / 2 ^ (p + 10 * j) % 1024

theorem sum_ten (x p : Nat) : ∀ m, ∑ j ∈ range m, (1024 : ℤ) ^ j * (2 * ten x p j - 1023) =
    2 * (x / 2 ^ p % 1024 ^ m : ℕ) + 1 - 1024 ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [sum_range_succ, sum_ten x p m, Nat.mod_pow_succ, ten, pow_add, pow_mul, ← Nat.div_div_eq_div_mul]
    push_cast; ring

variable {x : Nat} {P : List P521.Point}

theorem fixedLook_digit (τ : Bool) (c : Int) (r p m j : Nat) :
    digit x ((fixedLook τ c r p m j).low ++ [(fixedLook τ c r p m j).top]) =
      sgn τ * (2 * ten x p j - 1023 + if j + 1 = m then 1024 else 0) := by
  unfold fixedLook
  split
  · have d := digit_turned τ x (p + 10 * j) 10
    simp only [ten, digit, List.map_append, List.map_singleton, binary_snoc, List.length_append, List.length_map,
      show (turned τ (p + 10 * j) 10).length = 10 by simp [turned]] at d ⊢
    cases τ <;> simp only [sgn, Sel.eval, ite_true, Bool.false_eq_true, ite_false, List.length_singleton,
      Bool.toNat_true, Bool.toNat_false] at d ⊢ <;> push_cast at d ⊢ <;> linear_combination d
  · rw [show turned τ (p + 10 * j) 9 ++ [_] = turned τ (p + 10 * j) 10 by cases τ <;> simp [turned, List.range'],
      digit_turned, ten]
    push_cast; ring

theorem fixedLook_val (τ : Bool) (c : Int) (r p m j : Nat) : (fixedLook τ c r p m j).val x P =
    (c * sgn τ * (2 * ten x p j - 1023 + if j + 1 = m then 1024 else 0)) • P.getD r 0 := by
  rw [mul_assoc, ← fixedLook_digit τ c r, ← look_odd]
  unfold fixedLook
  split <;> simp [turned]

theorem fixed_sum (τ : Bool) (c : Int) (r p m : Nat) :
    ∑ j ∈ range (m + 1), (1024 : ℤ) ^ j • (fixedLook τ c r p (m + 1) j).val x P =
      (c * sgn τ * (2 * (x / 2 ^ p % 1024 ^ (m + 1) : ℕ) + 1)) • P.getD r 0 := by
  simp only [fixedLook_val, smul_smul, ← sum_smul]
  refine congrArg (· • P.getD r 0) ?_
  have := sum_ten x p (m + 1)
  rw [sum_congr rfl (g := fun j => c * sgn τ * (1024 ^ j * (2 * ten x p j - 1023)) +
    if j = m then c * sgn τ * 1024 ^ (m + 1) else 0) fun j _ => by
      by_cases h : j = m <;> simp [h] <;> ring, sum_add_distrib, ← mul_sum, this]
  simp; ring

theorem lane_val (r p : Nat) (g : Look) (k : Int) : ((laneLooks r ⟨bitVars p 10, g, k⟩).map (Look.val x P)).sum =
    (2 * (x / 2 ^ p % 1024 : ℕ) - 1023 : ℤ) • P.getD r 0 + g.val x P := by
  have a := look_odd 1 x r P (.bit (p + 4)) (bitVars p 4)
  have b := look_odd 32 x r P (.bit (p + 9)) (bitVars (p + 5) 4)
  rw [show bitVars p 4 ++ [_] = bitVars p 5 by simp [bitVars, List.range'], digit_bits] at a
  rw [show bitVars (p + 5) 4 ++ [_] = bitVars (p + 5) 5 by simp [bitVars, List.range'], digit_bits, pow_add,
    ← Nat.div_div_eq_div_mul] at b
  show Look.val x P ⟨odd 1 4, _, .bit (p + 4), bitVars p 4⟩ +
    (Look.val x P ⟨odd 32 4, _, .bit (p + 9), bitVars (p + 5) 4⟩ + (g.val x P + 0)) = _
  rw [show Look.val x P ⟨odd 1 4, _, _, _⟩ = _ from a, show Look.val x P ⟨odd 32 4, _, _, _⟩ = _ from b, add_zero,
    ← add_assoc, ← add_zsmul]
  refine congrArg (· • P.getD r 0 + _) ?_
  omega

theorem getD_three {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 3) (d : β) (r : List β) :
    ∀ (l : List α) (j i : Nat) (k : α), l[j]? = some k → i < 3 → (l.flatMap f ++ r).getD (3 * j + i) d = (f k).getD i d
  | [], _, _, _, h, _ => by simp at h
  | a :: l, 0, i, k, h, hi => by
    obtain rfl : a = k := by simpa using h
    rw [List.flatMap_cons, List.append_assoc, List.getD_append _ _ _ _ (by rw [hf]; omega)]; simp
  | a :: l, j + 1, i, k, h, hi => by
    rw [List.flatMap_cons, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [hf]; omega), hf,
      show 3 * (j + 1) + i - 3 = 3 * j + i by omega]
    exact getD_three f hf d r l j i k (by simpa using h) hi

theorem eval_weights (f : Nat → List P521.Point) (hf : ∀ j, (f j).length = 3) (Q r : List P521.Point) {M : Nat} :
    ∀ m ≤ M, Lin.eval (Q ++ ((List.range M).flatMap f ++ r)) (weights Q.length m) =
      ∑ j ∈ range m, (1024 : ℤ) ^ j • (f j).sum
  | 0, _ => rfl
  | m + 1, h => by
    have g := fun i hi => getD_three f hf 0 r (List.range M) m i m (List.getElem?_range (by omega)) hi
    obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 (hf m)
    rw [weights, List.range_succ, List.flatMap_append, eval_append, ← weights, eval_weights f hf Q r m (by omega),
      sum_range_succ]
    simp only [List.flatMap_singleton, List.map_cons, List.map_nil, Lin.eval, Nat.add_assoc,
      List.getD_append_right _ _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left, g 0 (by omega), g 1 (by omega),
      g 2 (by omega), e]
    simp [zsmul_add]

/-- The number whose bits are read. -/
def mul2X (a b : Nat) : Nat := signs b + 2 ^ 520 * ((makeOdd P521.n a).1 / 2)

/-- For any list of steps and any rules for its stages: if the checker accepts the steps in the case of `a` and `b`, the
program stages run their programs, stage `pick` chooses by its first argument, the rules `extra` for the other stages are right
and the method's facts, which do not speak of points, hold of the inputs (`free` is a number that no stage has), then
for `a, b < n` and a finite point `P` the result has `Z = 0` or is `a G + b P` in Jacobian coordinates. -/
theorem mul2_sound {free pick : Nat} {c : Code} {extra : List Rule} {a b : Nat} (ha : a < P521.n) (hb : b < P521.n)
    (h : mul2Check free c (makeOdd P521.n a).2 (makeShort 520 P521.n b).2 ((makeShort 520 P521.n b).1 % 2 == 0) = true)
    (he : c.extra = own free pick ++ extra) (hf : pick ≠ free ∧ ∀ id sp, .real id sp ∈ extra → id ≠ free) {rest} {R : Rel}
    (hp : ∀ e ∈ c.progs, ∀ a b, R e.1 a b → e.2.eval a = b) (hs : ∀ a b, R pick a b → PickRel a b)
    (hx : ∀ r ∈ extra, r.Sound (interp (entries P521.G ++ more rest)) (mul2X a b) R)
    {Q : P521.Point} {u w X Y Z : P521.F} (hQ : IsAff Q u w)
    (init : ∀ f ∈ c.init, ∀ E, f.Holds (interp (entries P521.G ++ more rest)) (mul2X a b) E [(a : P521.F), b, u, w])
    (hR : Arith.Net.Rel R c.steps c.res [(a : P521.F), b, u, w] [X, Y, Z]) (hz : Z ≠ 0) :
    Rep.jac (a • P521.G + b • Q) X Y Z := by
  obtain ⟨k1, -, k3⟩ := makeShort_spec (t := 520) (n := P521.n) (by decide +kernel) hb
  obtain ⟨o1, o2, o3⟩ : (makeOdd P521.n a).1 % 2 = 1 ∧ (makeOdd P521.n a).1 ≤ P521.n ∧
      (P521.n : ℤ) ∣ sgn (makeOdd P521.n a).2 * (makeOdd P521.n a).1 - a := by
    have : P521.n % 2 = 1 := by decide +kernel
    unfold makeOdd; split
    · exact ⟨by assumption, ha.le, by simp [sgn]⟩
    · exact ⟨by omega, by omega, ⟨-1, by simp [sgn, Nat.cast_sub ha.le]⟩⟩
  have hX : mul2X a b = (makeShort 520 P521.n b).1 / 2 + 2 ^ 519 + 2 ^ 520 * ((makeOdd P521.n a).1 / 2) := rfl
  generalize makeShort 520 P521.n b = K at *
  generalize makeOdd P521.n a = A at *
  generalize mul2X a b = x at *
  obtain ⟨g, hg, q⟩ := check_sound h he rfl hf hp hs hx _ [] _ [sgn K.2 • Q, P521.G] x rfl rfl rfl rfl (fun _ => rfl) ⟨hR, hz⟩
    (List.forall_mem_cons.2 ⟨by
      show Rep.aff (Lin.eval _ [(1, 0)]) u _
      rw [eval_single, one_smul]
      cases K.2
      · exact ⟨u, w, by simpa [sgn] using hQ, rfl, rfl⟩
      · exact ⟨u, -w, by simpa [sgn] using hQ.neg, rfl, rfl⟩,
      List.forall_mem_cons.2 ⟨(eval_single ..).trans (one_smul ..), fun f hf => init f hf _⟩⟩)
    (List.forall_mem_singleton.2 (by
      rw [eval_single, one_smul]; show sgn K.2 • Q ≠ 0
      cases K.2 <;> simpa [sgn] using hQ.ne_zero))
  obtain rfl := List.length_eq_zero_iff.1 hg
  have q : Rep.jac (Lin.eval _ (_ ++ weights 2 52)) X Y Z := q _ (List.mem_singleton_self _)
  have e := eval_weights (fun j => (laneLooks 0 (lane2 A.2 j)).map (Look.val x [sgn K.2 • Q, P521.G])) (fun _ => rfl)
    [sgn K.2 • Q, P521.G] [] 52 le_rfl
  rw [List.append_nil, ← List.map_flatMap] at e
  rw [eval_append, show Lin.eval (_ ++ (mul2Spec c.init A.2 K.2 (K.1 % 2 == 0)).looks.map _) (weights 2 52) = _ from e] at q
  simp only [lane2, lane_val, zsmul_add, sum_add_distrib, fixed_sum A.2 1 1 520 51, smul_smul, ← sum_smul] at q
  have s := sum_ten x 0 52
  simp only [ten, Nat.zero_add, pow_zero, Nat.div_one] at s
  have p0 : (1024 : ℕ) ^ 52 = 2 ^ 520 := by decide +kernel
  have p1 : (2 : ℕ) ^ 520 = 2 * 2 ^ 519 := pow_succ' 2 519
  have p2 : P521.n < 2 * 2 ^ 520 := by decide +kernel
  have p3 : (1024 : ℤ) ^ 52 = 2 * ((2 ^ 519 : ℕ) : ℤ) := by exact_mod_cast p0.trans p1
  have x0 : x % 1024 ^ 52 = K.1 / 2 + 2 ^ 519 := by rw [p0, hX, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have x1 : x / 2 ^ 520 % 1024 ^ (51 + 1) = A.1 / 2 := by
    rw [hX, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), Nat.zero_add,
      Nat.mod_eq_of_lt (by rw [p0]; omega)]
  rw [s, x0, x1, p3, show 1 * sgn A.2 * (2 * ((A.1 / 2 : ℕ) : ℤ) + 1) = sgn A.2 * A.1 by rw [one_mul]; congr 1; omega] at q
  change Rep.jac (_ + (_ • sgn K.2 • Q + _ • P521.G)) X Y Z at q
  rw [(Curve.zsmul_eq_zsmul_iff P521.G_ne_zero _ a).2 (Int.modEq_iff_dvd.2 o3).symm] at q
  rw [← natCast_zsmul, ← natCast_zsmul Q, ← (Curve.zsmul_eq_zsmul_iff hQ.ne_zero _ b).2 (Int.modEq_iff_dvd.2 k3).symm]
  convert q using 1
  generalize (2 : ℕ) ^ 519 = t
  have k : (K.1 : ℤ) = 2 * (K.1 / 2 : ℕ) + (K.1 % 2 : ℕ) := by omega
  rw [k]
  rcases Nat.mod_two_eq_zero_or_one K.1 with c | c <;> simp only [c] <;> push_cast <;>
    simp [Lin.eval] <;> module

end NistP.Models.P521Avx2.Vt
