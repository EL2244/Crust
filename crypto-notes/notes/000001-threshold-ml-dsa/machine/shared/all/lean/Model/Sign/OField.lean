import Model.Sign.SBase
set_option linter.unusedSectionVars false
namespace Sig.Noise
open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

section
variable {K : Type _} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem cast_le {a b : Nat} (h : a ≤ b) : (a : K) ≤ (b : K) := OrderedRing.natCast_le_natCast_of_le a b h
theorem cast_lt {a b : Nat} (h : a < b) : (a : K) < (b : K) := OrderedRing.natCast_lt_natCast_of_lt a b h
theorem cast_pos {a : Nat} (h : 0 < a) : (0 : K) < (a : K) := OrderedRing.pos_natCast_of_pos a h
theorem cast_nonneg (a : Nat) : (0 : K) ≤ (a : K) := OrderedRing.natCast_nonneg
theorem cast_ne {a : Nat} (h : 0 < a) : (a : K) ≠ 0 := by have := cast_pos (K := K) h; grind
theorem cast_mul (a b : Nat) : ((a * b : Nat) : K) = (a : K) * (b : K) := Semiring.natCast_mul a b
theorem cast_add (a b : Nat) : ((a + b : Nat) : K) = (a : K) + (b : K) := Semiring.natCast_add a b
theorem cast_one : ((1 : Nat) : K) = 1 := Semiring.natCast_one
theorem cast_zero : ((0 : Nat) : K) = 0 := Semiring.natCast_zero
theorem cast_sub {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : K) = (a : K) - (b : K) := by
  have : a = (a - b) + b := by omega
  have e : (a : K) = ((a - b : Nat) : K) + (b : K) := by rw [← cast_add, ← this]
  grind
theorem cast_lit (n : Nat) : (n : K) = OfNat.ofNat n := (Semiring.ofNat_eq_natCast n).symm

theorem mul_le_mul4 {a b c d : K} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hab hc
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hcd (show 0 ≤ b by grind)
  grind

theorem le_of_mul_le {c a b : K} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b :=
  (Field.IsOrdered.mul_le_mul_iff_of_pos_left hc).1 h

theorem lt_of_mul_lt {c a b : K} (hc : 0 < c) (h : c * a < c * b) : a < b :=
  (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hc).1 h

theorem mul_le_left {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  OrderedRing.mul_le_mul_of_nonneg_left h hc

theorem mul_le_right {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c :=
  OrderedRing.mul_le_mul_of_nonneg_right h hc

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg ha hb
theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb
theorem inv_pos' {a : K} (ha : 0 < a) : 0 < a⁻¹ := Field.IsOrdered.inv_pos_iff.2 ha
theorem inv_nonneg' {a : K} (ha : 0 ≤ a) : 0 ≤ a⁻¹ := Field.IsOrdered.inv_nonneg_iff.2 ha

theorem pow_pos' {a : K} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [Semiring.pow_succ]; exact mul_pos' ih ha

theorem one_le_pow' {a : K} (ha : 1 ≤ a) (n : Nat) : 1 ≤ a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact Std.le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ]
    have := mul_le_mul4 (a := 1) (b := a ^ n) (c := 1) (d := a) (by grind) ih (by grind) ha
    grind

theorem pow_le_pow_exp {a : K} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [Semiring.pow_add]
  have h1 := one_le_pow' ha k
  have h2 := one_le_pow' ha m
  have := mul_le_left (c := a ^ m) (by grind) h1
  grind

theorem pow_mul' (a : K) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

theorem pow_mul_inv_pow {a : K} (ha : a ≠ 0) (n : Nat) : a ^ n * a⁻¹ ^ n = 1 := by
  rw [← CommSemiring.mul_pow, Field.mul_inv_cancel ha, Semiring.one_pow]

theorem iv_nonneg (p : Prop) [Decidable p] : (0 : K) ≤ iv p := by unfold iv; split <;> grind

theorem geom_sum (a : K) (n : Nat) : (a - 1) * sumTo n (fun i => a ^ i) = a ^ n - 1 := by
  induction n with
  | zero => rw [sumTo_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [sumTo_succ, Semiring.pow_succ]; grind

def SC : Nat := 2 ^ 400

theorem SC_pos : 0 < SC := by decide +kernel

structure Iv where
  lo : Nat
  hi : Nat

def Iv.mem (I : Iv) (x : K) : Prop := (I.lo : K) ≤ (SC : K) * x ∧ (SC : K) * x ≤ (I.hi : K)

def Iv.mul (I J : Iv) : Iv := ⟨I.lo * J.lo / SC, I.hi * J.hi / SC + 1⟩
def Iv.inv (I : Iv) : Iv := ⟨SC * SC / I.hi, SC * SC / I.lo + 1⟩
def Iv.sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩
def Iv.add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iv.hull (I J : Iv) : Iv := ⟨min I.lo J.lo, max I.hi J.hi⟩
def Iv.ratio (a b : Nat) : Iv := ⟨a * SC / b, a * SC / b + 1⟩
def Iv.one : Iv := ⟨SC, SC⟩
def Iv.powAux : Nat → Iv → Nat → Iv
  | 0, _, _ => Iv.one
  | fuel + 1, I, e =>
    if e = 0 then Iv.one
    else if e % 2 = 0 then Iv.powAux fuel (I.mul I) (e / 2)
    else I.mul (Iv.powAux fuel (I.mul I) (e / 2))
def Iv.pow (I : Iv) (e : Nat) : Iv := Iv.powAux (e.log2 + 1) I e

theorem div_mul_cast_le (a : Nat) {b : Nat} : ((a / b : Nat) : K) * (b : K) ≤ (a : K) := by
  rw [← cast_mul]; exact cast_le (Nat.div_mul_le_self a b)

theorem le_div_succ_mul_cast (a : Nat) {b : Nat} (hb : 0 < b) : (a : K) ≤ ((a / b + 1 : Nat) : K) * (b : K) := by
  rw [← cast_mul]
  apply cast_le
  have := Nat.lt_div_mul_add (a := a) hb
  rw [Nat.add_mul]; omega

theorem Iv.mem_nonneg {I : Iv} {x : K} (h : I.mem x) : 0 ≤ x := by
  have hS := cast_pos (K := K) SC_pos
  have := cast_nonneg (K := K) I.lo
  apply le_of_mul_le hS
  have := h.1
  grind

theorem Iv.mem_pos {I : Iv} {x : K} (h : I.mem x) (h0 : 0 < I.lo) : 0 < x := by
  have hS := cast_pos (K := K) SC_pos
  have := cast_pos (K := K) h0
  apply lt_of_mul_lt hS
  have := h.1
  grind

theorem Iv.one_mem : Iv.one.mem (1 : K) := by
  unfold Iv.mem Iv.one; constructor <;> grind

theorem Iv.mul_mem {I J : Iv} {x y : K} (hx : I.mem x) (hy : J.mem y) : (I.mul J).mem (x * y) := by
  have hS := cast_pos (K := K) SC_pos
  have x0 := mul_nonneg' (cast_nonneg (K := K) SC) (Iv.mem_nonneg hx)
  have y0 := mul_nonneg' (cast_nonneg (K := K) SC) (Iv.mem_nonneg hy)
  have a := mul_le_mul4 (cast_nonneg I.lo) hx.1 (cast_nonneg J.lo) hy.1
  have b := mul_le_mul4 x0 hx.2 y0 hy.2
  have c := div_mul_cast_le (K := K) (I.lo * J.lo) (b := SC)
  have d := le_div_succ_mul_cast (K := K) (I.hi * J.hi) SC_pos
  rw [cast_mul] at c d
  constructor
  · apply le_of_mul_le hS; show _ * ((I.lo * J.lo / SC : Nat) : K) ≤ _; grind
  · apply le_of_mul_le hS; show _ ≤ _ * ((I.hi * J.hi / SC + 1 : Nat) : K); grind

theorem Iv.inv_mem {I : Iv} {x : K} (hx : I.mem x) (h0 : 0 < I.lo) : I.inv.mem x⁻¹ := by
  have hS := cast_pos (K := K) SC_pos
  have xp := Iv.mem_pos hx h0
  have hl := cast_pos (K := K) h0
  have xi := Field.mul_inv_cancel (a := x) (by grind)
  have c := div_mul_cast_le (K := K) (SC * SC) (b := I.hi)
  have d := le_div_succ_mul_cast (K := K) (SC * SC) h0
  rw [cast_mul] at c d
  have sx := mul_pos' hS xp
  constructor
  · apply le_of_mul_le sx
    show _ * ((SC * SC / I.hi : Nat) : K) ≤ _
    have := mul_le_left (cast_nonneg (K := K) (SC * SC / I.hi)) hx.2
    have e : (SC : K) * x * ((SC : K) * x⁻¹) = SC * SC := by grind
    grind
  · apply le_of_mul_le sx
    show _ ≤ _ * ((SC * SC / I.lo + 1 : Nat) : K)
    have := mul_le_left (cast_nonneg (K := K) (SC * SC / I.lo + 1)) hx.1
    have e : (SC : K) * x * ((SC : K) * x⁻¹) = SC * SC := by grind
    grind

theorem Iv.sub_mem {I J : Iv} {x y : K} (hx : I.mem x) (hy : J.mem y) (h : J.hi ≤ I.lo) :
    (I.sub J).mem (x - y) := by
  have a := hx.1; have b := hx.2; have c := hy.1; have d := hy.2
  have h2 : J.lo ≤ I.hi := by
    apply OrderedRing.le_of_natCast_le_natCast (R := K)
    have := cast_le (K := K) h
    grind
  constructor
  · show ((I.lo - J.hi : Nat) : K) ≤ _
    rw [cast_sub h]; grind
  · show _ ≤ ((I.hi - J.lo : Nat) : K)
    rw [cast_sub h2]; grind

theorem Iv.add_mem {I J : Iv} {x y : K} (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  have a := hx.1; have b := hx.2; have c := hy.1; have d := hy.2
  constructor
  · show ((I.lo + J.lo : Nat) : K) ≤ _
    rw [cast_add]; grind
  · show _ ≤ ((I.hi + J.hi : Nat) : K)
    rw [cast_add]; grind

theorem Iv.hull_left {I J : Iv} {x : K} (hx : I.mem x) : (I.hull J).mem x := by
  have a := cast_le (K := K) (Nat.min_le_left I.lo J.lo)
  have b := cast_le (K := K) (Nat.le_max_left I.hi J.hi)
  exact ⟨Std.le_trans a hx.1, Std.le_trans hx.2 b⟩

theorem Iv.hull_right {I J : Iv} {x : K} (hx : J.mem x) : (I.hull J).mem x := by
  have a := cast_le (K := K) (Nat.min_le_right I.lo J.lo)
  have b := cast_le (K := K) (Nat.le_max_right I.hi J.hi)
  exact ⟨Std.le_trans a hx.1, Std.le_trans hx.2 b⟩

theorem Iv.ratio_mem (a : Nat) {b : Nat} (hb : 0 < b) : (Iv.ratio a b).mem ((a : K) / (b : K)) := by
  have hb' := cast_pos (K := K) hb
  have c := div_mul_cast_le (K := K) (a * SC) (b := b)
  have d := le_div_succ_mul_cast (K := K) (a * SC) hb
  rw [cast_mul] at c d
  have e : (b : K) * ((SC : K) * ((a : K) / (b : K))) = a * SC := by
    have := Field.mul_inv_cancel (a := (b : K)) (by grind)
    rw [Field.div_eq_mul_inv]; grind
  constructor
  · apply le_of_mul_le hb'; show _ * ((a * SC / b : Nat) : K) ≤ _; grind
  · apply le_of_mul_le hb'; show _ ≤ _ * ((a * SC / b + 1 : Nat) : K); grind

theorem Iv.powAux_mem : ∀ (fuel : Nat) (I : Iv) (x : K) (e : Nat), I.mem x → e < 2 ^ fuel →
    (Iv.powAux fuel I e).mem (x ^ e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro I x e _ h
    have : e = 0 := by simpa using h
    subst this; rw [Semiring.pow_zero]; exact Iv.one_mem
  | succ n ih =>
    intro I x e hx h
    have h2 : e / 2 < 2 ^ n := by rw [Nat.pow_succ] at h; omega
    have key := ih (I.mul I) (x * x) (e / 2) (Iv.mul_mem hx hx) h2
    have e2 : (x * x) ^ (e / 2) = x ^ (2 * (e / 2)) := by rw [pow_mul', Semiring.pow_two]
    unfold Iv.powAux
    split
    · next h0 => subst h0; rw [Semiring.pow_zero]; exact Iv.one_mem
    · split
      · next _ hev =>
        have : 2 * (e / 2) = e := by omega
        rw [e2, this] at key; exact key
      · next _ hodd =>
        have h3 : e = 2 * (e / 2) + 1 := by omega
        have : x ^ e = x * (x * x) ^ (e / 2) := by
          rw [e2]; conv => lhs; rw [h3, Semiring.pow_succ]
          grind
        rw [this]; exact Iv.mul_mem hx key

theorem Iv.pow_mem {I : Iv} {x : K} (hx : I.mem x) (e : Nat) : (I.pow e).mem (x ^ e) :=
  Iv.powAux_mem _ I x e hx Nat.lt_log2_self

theorem Iv.le_ratio {I : Iv} {x : K} (hx : I.mem x) {a b : Nat} (h : I.hi * b ≤ a * SC) :
    (b : K) * x ≤ (a : K) := by
  have hS := cast_pos (K := K) SC_pos
  have h1 := cast_le (K := K) h
  rw [cast_mul, cast_mul] at h1
  have h2 := mul_le_left (cast_nonneg (K := K) b) hx.2
  apply le_of_mul_le hS; grind

theorem Iv.ratio_le {I : Iv} {x : K} (hx : I.mem x) {a b : Nat} (h : a * SC ≤ I.lo * b) :
    (a : K) ≤ (b : K) * x := by
  have hS := cast_pos (K := K) SC_pos
  have h1 := cast_le (K := K) h
  rw [cast_mul, cast_mul] at h1
  have h2 := mul_le_left (cast_nonneg (K := K) b) hx.1
  apply le_of_mul_le hS; grind

end
end Sig.Noise
