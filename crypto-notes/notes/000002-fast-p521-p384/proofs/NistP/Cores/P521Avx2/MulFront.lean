import NistP.Cores.P521Avx2.Stages
import NistP.Cores.Common.Spec
import NistP.Models.P521Avx2.Mul
/-! # P-521, AVX2, variable base: the digits of the scalar -/
set_option exponentiation.threshold 600

namespace NistP.Cores.P521Avx2.Mul
open Isa NistP.Arith
open NistP.Models.P521Avx2 (signs)

abbrev Fp := ZMod params521.p

def sumE : Fe → Expr
  | [] => .const 0
  | [(i, w)] => .smul w (.var i)
  | (i, w) :: r => .add (.smul w (.var i)) (sumE r)

theorem relVal_sumE (rs : Ranges) (x : List W) : ∀ e : Fe, relVal (rs.int x) (sumE e) = e.val rs x
  | [] => rfl
  | [(_, _)] => by simp [sumE, relVal, Fe.val]
  | (_, _) :: _ :: _ => by rw [sumE, relVal, relVal_sumE rs x]; rfl; simp

/-- A number below the order, in nine words. -/
def anyIn : Side := { words := [], sums := [(limbs 64 0 9, ⟨0, params521.n - 1⟩)], elems := [limbs 64 0 9] }
def topIn : Side := { anyIn with words := [(8, ⟨0, 511⟩)] }

def digitRanges : Ranges := upTo 0 ([1, 1] ++ List.replicate 104 31)
def digitSum : Fe := (1, 1) :: (List.range 104).map fun j => (2 + j, 2 ^ (5 * j + 1))

/-- Results: the bit `f` of `k` at `2 ^ 520`, a bit and 104 digits that make `k + f (n - 2 k) + 2 ^ 520`, and `k`. -/
def scalarSpec : Spec where
  m := 0
  inp := topIn
  out := { words := digitRanges, sums := [(limbs 64 106 9 ++ [(0, -2 ^ 520)], ⟨0, 2 ^ 520 - 1⟩)], elems := [limbs 64 106 9]
           rels := [(.sub (sumE digitSum) (.add (.const (2 ^ 520)) (.add (sumE (limbs 64 106 9))
             (.mul (.var 0) (.sub (.const params521.n) (.smul 2 (sumE (limbs 64 106 9))))))), ⟨0, 0⟩)] }
  prog := ⟨1, [], [0]⟩

/-- Each result is an element; the empty sum is there for relations that hold identically. -/
def scalarOut : Side := { words := digitRanges, sums := [([], ⟨0, 0⟩)], elems := (List.range 106).map fun i => [(i, 1)] }

/-- Whether `k` is replaced by `n - k`, whether the result is odd, and the signs in groups of five. -/
def digits (k : Nat) : List Nat :=
  (makeShort 520 params521.n k).2.toNat :: (makeShort 520 params521.n k).1 % 2 ::
    (List.range 104).map fun j => signs k / 32 ^ j % 32

def ScalarRel (a b : List Fp) : Prop := b = (digits (a.getD 0 0).val).map Nat.cast

def ofBase (B : Nat) (l : List Nat) : Nat := l.foldr (fun d r => d + B * r) 0

theorem ofBase_digit {B : Nat} : ∀ {l : List Nat}, (∀ d ∈ l, d < B) → ∀ j, ofBase B l / B ^ j % B = l.getD j 0
  | [], _, j => by simp [ofBase]
  | d :: l, h, 0 => by
    show (d + B * ofBase B l) / B ^ 0 % B = d
    rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h d (List.mem_cons_self ..))]
  | d :: l, h, j + 1 => by
    have := h d (List.mem_cons_self ..)
    rw [List.getD_cons_succ, ← ofBase_digit (fun e he => h e (List.mem_cons_of_mem _ he)) j, pow_succ', ← Nat.div_div_eq_div_mul,
      show ofBase B (d :: l) / B = ofBase B l by
        show (d + B * ofBase B l) / B = _
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this, Nat.zero_add]]

theorem val_digits {rs : Ranges} {y : List W} {g : Nat → Nat} {o w : Nat} : ∀ k s, (∀ j, j < s + k → rs.int y (o + j) = g j) →
    Fe.val rs y ((List.range' s k).map fun j => (o + j, 2 ^ (w * j + 1))) =
      2 * (2 ^ w) ^ s * (ofBase (2 ^ w) ((List.range' s k).map g) : Nat)
  | 0, _, _ => by simp [Fe.val, ofBase]
  | k + 1, s, h => by
    rw [List.range'_succ, List.map_cons, List.map_cons, Fe.val, val_digits k (s + 1) fun j hj => h j (by omega), h s (by omega),
      show ofBase (2 ^ w) (g s :: _) = g s + 2 ^ w * ofBase _ _ from rfl, pow_succ 2, pow_mul]
    push_cast; ring

theorem int_nat {rs : Ranges} (x : List W) {i : Nat} (h : i < vbase) (h0 : (rs.get i).lo = 0) : rs.int x i = (x.getD i 0).toNat := by
  have := (x.getD i 0).isLt
  rw [Ranges.int_lt _ _ h, h0, dec, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem val_append (rs : Ranges) (x : List W) (b : Fe) : ∀ a : Fe, Fe.val rs x (a ++ b) = a.val rs x + b.val rs x
  | [] => by simp [Fe.val]
  | (_, _) :: a => by simp [Fe.val, val_append rs x b a, add_assoc]

theorem any_range {x : List W} (hx : anyIn.InRange x) : topIn.InRange x ∧ ∃ k : Nat, k < params521.n ∧
    Fe.val [] x (limbs 64 0 9) = k ∧ Fe.val topIn.words x (limbs 64 0 9) = k ∧ ((anyIn.res params521.p x).getD 0 0).val = k := by
  have r : 0 ≤ Fe.val [] x (limbs 64 0 9) ∧ Fe.val [] x (limbs 64 0 9) ≤ params521.n - 1 := hx.2.1 _ (List.mem_singleton_self _)
  have same : ∀ i < 9, topIn.words.int x i = Ranges.int [] x i := fun i hi => by
    rw [int_nat x (hi.trans (by decide)) (by revert i; decide), int_nat x (hi.trans (by decide)) rfl]
  have nat : ∀ i < 9, Ranges.int [] x i = (x.getD i 0).toNat := fun i hi => int_nat x (hi.trans (by decide)) rfl
  have e0 : Fe.val topIn.words x (limbs 64 0 9) = Fe.val [] x (limbs 64 0 9) := by
    simp [limbs, List.range_succ, Fe.val, same]
  have top : Ranges.int [] x 8 ≤ 511 := by
    have n9 : (params521.n : Int) < 2 ^ 521 := by decide +kernel
    have := r.2
    simp only [limbs, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      Fe.val, Nat.zero_add, nat 0 (by decide), nat 1 (by decide), nat 2 (by decide), nat 3 (by decide), nat 4 (by decide),
      nat 5 (by decide), nat 6 (by decide), nat 7 (by decide), nat 8 (by decide)] at this ⊢
    omega
  refine ⟨⟨fun e he => by obtain rfl := List.mem_singleton.1 he; exact (same 8 (by decide)).le.trans top,
    fun e he => by obtain rfl := List.mem_singleton.1 he; exact e0 ▸ r, nofun, nofun⟩, ?_⟩
  have ha : (anyIn.res params521.p x).getD 0 0 = ((Fe.val [] x (limbs 64 0 9) : Int) : Fp) := rfl
  obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le r.1
  have np : params521.n < params521.p := by decide +kernel
  rw [e] at r e0 ha
  exact ⟨k, by omega, e, e0, by rw [ha, Int.cast_natCast, ZMod.val_cast_of_lt (by omega)]⟩

theorem scalar_meets {f P} (h : scalarSpec.Holds f P) : Meets params521.p anyIn scalarOut f ScalarRel := by
  intro x hx
  obtain ⟨hx', k, r, -, e0, ha⟩ := any_range hx
  obtain ⟨-, ⟨w, s, q, -⟩, e⟩ := h x hx'
  refine ⟨⟨w, by simp [scalarOut, Fe.val], nofun, nofun⟩, ?_⟩
  have e : Fe.val digitRanges (f x) (limbs 64 106 9) = k := e0 ▸ List.head_eq_of_cons_eq e.eq
  have s := s _ (List.mem_singleton_self _)
  have q := q _ (List.mem_singleton_self _)
  generalize f x = y at *
  have z : ∀ i < 106, digitRanges.int y i = (y.getD i 0).toNat := fun i hi =>
    int_nat y (hi.trans (by decide)) ((by decide +kernel : ∀ i < 106, (digitRanges.get i).lo = 0) i hi)
  have b : ∀ i < 106, ((y.getD i 0).toNat : Int) ≤ (digitRanges.get i).hi := fun i hi => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((by decide +kernel : ∀ i < 106, i ∈ digitRanges.map (·.1)) i hi)
    exact z _ hi ▸ w e he
  have d := val_digits (rs := digitRanges) (y := y) (g := fun j => (y.getD (2 + j) 0).toNat) (o := 2) (w := 5) 104 0 fun j hj => z _ (by omega)
  simp only [scalarSpec, relVal, relVal_sumE, val_append, digitSum, Fe.val, List.range_eq_range', d, e, z 0 (by decide),
    z 1 (by decide)] at s q
  have hd := ofBase_digit (B := 2 ^ 5) (l := (List.range' 0 104).map fun j => (y.getD (2 + j) 0).toNat) fun u hu => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    have hj : j < 104 := by simpa using hj
    have := b (2 + j) (by omega)
    rw [(by decide +kernel : ∀ j < 104, (digitRanges.get (2 + j)).hi = 31) j hj] at this
    omega
  have b0 : ((y.getD 0 0).toNat : Int) ≤ 1 := b 0 (by decide)
  have b1 : ((y.getD 1 0).toNat : Int) ≤ 1 := b 1 (by decide)
  generalize ofBase _ _ = X at *
  have key : (makeShort 520 params521.n k).2.toNat = (y.getD 0 0).toNat ∧ (makeShort 520 params521.n k).1 % 2 = (y.getD 1 0).toNat ∧
      signs k = X := by
    show _ ∧ _ ∧ (makeShort 520 params521.n k).1 / 2 + 2 ^ 519 = X
    rw [makeShort]
    generalize (y.getD 0 0).toNat = u at *
    generalize (y.getD 1 0).toNat = v at *
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    all_goals
      split <;> push_cast at s q <;> first | (exfalso; omega) | exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
  rw [ScalarRel, ha, digits, key.1, key.2.1, key.2.2]
  have : List.range 106 = 0 :: 1 :: (List.range 104).map (2 + ·) := by decide +kernel
  simp only [Side.res, Side.vals, scalarOut, this, List.map_cons, List.map_map, Fe.val, z 0 (by decide), z 1 (by decide)]
  refine List.cons_eq_cons.2 ⟨by simp, List.cons_eq_cons.2 ⟨by simp, List.map_congr_left fun j hj => ?_⟩⟩
  have hj := List.mem_range.1 hj
  simp [Fe.val, z (2 + j) (by omega), show X / 32 ^ j % 32 = _ from hd j, List.getD, hj]

end NistP.Cores.P521Avx2.Mul
