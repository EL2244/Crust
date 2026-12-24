import Refine.Flat.Proof.Held
import Aggregate.Half.Statement.Rounds
import Refine.Aggregate.Proof.Field.MathEq
/-! # A table of leaves as a sum over planes and entries -/
noncomputable section
namespace Refine.Flat
open Finset Aggregate.Iop
open Aggregate.Flat (cat Ext eqR part planeAt)
open Refine.Aggregate.Math.Field (eqv_low eqv_high eqv_congr)
variable {L : Type} [Field L]

/-- The product of the bases from c on, each to a coordinate of f. -/
def baseOf {R : Type} (A : Ext R) (η : ℕ → L) (c : ℕ) (f : R) : L := ∏ t ∈ range A.d, η (c + t) ^ A.coord f t
/-- The sum over entries and parts (plane, segment, weight) of a leaf plus 1. -/
def sideSum (ps : List (ℕ × ℕ × ℕ)) (pl en : ℕ → L) (count : ℕ) (base : ℕ → ℕ → L) : L :=
  ∑ x ∈ range count, en x * (ps.map fun p => pl p.1 * (1 + base p.2.1 x ^ p.2.2)).sum
/-- The parts that f gives to the planes. -/
def listed (f : ℕ → Option (ℕ × ℕ)) (n : ℕ) : List (ℕ × ℕ × ℕ) := (List.range n).filterMap fun π => (f π).map (π, ·)
/-- The leaves of a block with h high bits of a slot: a power of the base where the plane has a part, and 1 elsewhere. -/
def leafTable (h count : ℕ) (f : ℕ → Option (ℕ × ℕ)) (base : ℕ → ℕ → L) (l : ℕ) : L :=
  if l / 4 % 2 ^ (h + 4) < count then (f (l % 4 + 4 * (l / 2 ^ (h + 6)))).elim 1 fun a => base a.1 (l / 4 % 2 ^ (h + 4)) ^ a.2
  else 1
/-- The digit and the weight of a plane among the first n places, with b places a digit. -/
def digitPart (n b π : ℕ) : Option (ℕ × ℕ) := ((List.range n).find? fun i => planeAt i = π).map fun i => (i / b, 2 ^ (i % b))

/-- The same parts, by place. -/
def placed (n b : ℕ) : List (ℕ × ℕ × ℕ) := (List.range n).map fun t => (planeAt t, t / b, 2 ^ (t % b))
/-- The segment and the weight of a plane in the half form. -/
def halfPart (π : ℕ) : Option (ℕ × ℕ) := if π < 220 then some (π / 20, Aggregate.Half.place (π / 20) (π % 20)) else none

theorem placed_whole : (placed 108 7).Perm (listed (digitPart 108 7) 256) := by decide +kernel
theorem placed_half : (placed 100 7).Perm (listed (digitPart 100 7) 256) := by decide +kernel
theorem placed_four : (placed 108 4).Perm (listed (digitPart 108 4) 256) := by decide +kernel
theorem parts_whole : ∀ p ∈ listed part 256, p.1 < 2 ^ 8 ∧ p.2.1 < 12 := by decide +kernel
theorem parts_half : ∀ p ∈ listed halfPart 256, p.1 < 2 ^ 8 ∧ p.2.1 < 11 := by decide +kernel
theorem places_whole : ∀ p ∈ placed 108 7, p.1 < 2 ^ 8 ∧ p.2.1 < 16 := by decide +kernel
theorem places_half : ∀ p ∈ placed 100 7, p.1 < 2 ^ 8 ∧ p.2.1 < 16 := by decide +kernel
theorem places_four : ∀ p ∈ placed 108 4, p.1 < 2 ^ 8 ∧ p.2.1 < 32 := by decide +kernel
theorem digitPart_half : ∀ π, digitPart 100 7 π = if π < 100 then some (π / 7, 2 ^ (π % 7)) else none := fun π => by
  split
  · revert π; decide +kernel
  · rename_i h
    rw [digitPart, List.find?_eq_none.2 fun i hi => by
      rw [planeAt, if_pos (List.mem_range.1 hi)]; have := List.mem_range.1 hi; simp; omega]
    rfl

theorem sideSum_nil (pl en : ℕ → L) (count : ℕ) (base : ℕ → ℕ → L) : sideSum [] pl en count base = 0 := by simp [sideSum]
theorem sideSum_perm {ps qs : List (ℕ × ℕ × ℕ)} (h : ps.Perm qs) (pl en : ℕ → L) (count : ℕ) (base : ℕ → ℕ → L) :
    sideSum ps pl en count base = sideSum qs pl en count base :=
  sum_congr rfl fun _ _ => by rw [(h.map _).sum_eq]

theorem sum_filter_segments (φ : ℕ → ℕ × ℕ × ℕ → L) (c : ℕ) : ∀ ps : List (ℕ × ℕ × ℕ), (∀ p ∈ ps, p.2.1 < c) →
    ∑ m ∈ range c, ((ps.filter fun p => p.2.1 = m).map (φ m)).sum = (ps.map fun p => φ p.2.1 p).sum
  | [], _ => by simp
  | p :: ps, h => by
    have e (m : ℕ) : (((p :: ps).filter fun q => q.2.1 = m).map (φ m)).sum =
        (if p.2.1 = m then φ m p else 0) + ((ps.filter fun q => q.2.1 = m).map (φ m)).sum := by
      rw [List.filter_cons]; split_ifs <;> simp_all
    simp only [e, sum_add_distrib, List.map_cons, List.sum_cons]
    rw [sum_filter_segments φ c ps fun q hq => h q (.tail _ hq), sum_ite_eq, if_pos (mem_range.2 (h p (.head _)))]
theorem sum_segments {ps : List (ℕ × ℕ × ℕ)} {c : ℕ} (h : ∀ p ∈ ps, p.2.1 < c) (pl en : ℕ → L) (count : ℕ) (base : ℕ → ℕ → L) :
    ∑ m ∈ range c, sideSum (ps.filter fun p => p.2.1 = m) pl en count (fun _ => base m) = sideSum ps pl en count base := by
  simp only [sideSum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, sum_filter_segments (fun m p => pl p.1 * (1 + base m x ^ p.2.2)) c ps h]

theorem sum_listed (f : ℕ → Option (ℕ × ℕ)) (φ : ℕ × ℕ × ℕ → L) : ∀ n,
    ((listed f n).map φ).sum = ∑ π ∈ range n, (f π).elim 0 fun a => φ (π, a)
  | 0 => rfl
  | n + 1 => by
    rw [sum_range_succ, ← sum_listed f φ n, listed, List.range_succ, List.filterMap_append, List.map_append, List.sum_append]
    cases h : f n <;> simp [listed, h]

theorem sum_split (g : ℕ → L) (a : ℕ) : ∀ b, ∑ l ∈ range (a * b), g l = ∑ k ∈ range b, ∑ j ∈ range a, g (j + a * k)
  | 0 => by simp
  | b + 1 => by
    rw [Nat.mul_succ, sum_range_add, sum_split g a b, sum_range_succ]
    simp only [Nat.add_comm]
theorem eqv_split (a b : ℕ) (p : ℕ → L) {j : ℕ} (hj : j < 2 ^ a) (k : ℕ) :
    eqv (a + b) p (j + 2 ^ a * k) = eqv a p j * eqv b (drop a p) k := by
  rw [eqv, prod_range_add, eqv, eqv, Nat.add_comm j]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [Nat.testBit_two_pow_mul_add _ hj, if_pos (mem_range.1 hi)]
  · refine prod_congr rfl fun i _ => ?_
    have : (2 ^ a * k + j).testBit (a + i) = k.testBit i := by
      rw [Nat.testBit_two_pow_mul_add _ hj, if_neg (by omega), Nat.add_sub_cancel_left]
    rw [this]; rfl
theorem sum_eqv [CharP L 2] (p : ℕ → L) : ∀ n, ∑ j ∈ range (2 ^ n), eqv n p j = 1
  | 0 => by simp [eqv]
  | n + 1 => by
    rw [pow_succ, Nat.mul_two, sum_range_add, sum_congr rfl fun j hj => eqv_low p (mem_range.1 hj),
      sum_congr rfl fun j hj => eqv_high p (mem_range.1 hj), ← sum_mul, ← sum_mul, sum_eqv p n]
    linear_combination p n * (CharTwo.two_eq_zero (R := L))

theorem ext_leafTable [CharP L 2] (h : ℕ) {count : ℕ} (hc : count ≤ 2 ^ (h + 4)) (f : ℕ → Option (ℕ × ℕ)) (base : ℕ → ℕ → L)
    (p : ℕ → L) : ext (h + 6 + 6) (leafTable h count f base) p =
      1 + sideSum (listed f 256) (eqv 8 (cat 2 p (drop (h + 6) p))) (eqv (h + 4) (drop 2 p)) count base := by
  have two : (2 : L) = 0 := CharTwo.two_eq_zero
  have e1 : ext (h + 6 + 6) (leafTable h count f base) p =
      1 + ∑ l ∈ range (2 ^ (h + 6 + 6)), eqv (h + 6 + 6) p l * (1 + leafTable h count f base l) := by
    simp only [mul_add, mul_one, sum_add_distrib, sum_eqv, ext]
    linear_combination -two
  have e2 : 2 ^ (h + 6) = 4 * 2 ^ (h + 4) := by ring
  rw [e1, pow_add 2 (h + 6) 6, sum_split]
  refine congrArg (1 + ·) ?_
  have key (b d x : ℕ) (hd : d < 4) (hx : x < 2 ^ (h + 4)) :
      eqv (h + 6 + 6) p (d + 4 * x + 2 ^ (h + 6) * b) * (1 + leafTable h count f base (d + 4 * x + 2 ^ (h + 6) * b)) =
      if x < count then eqv (h + 4) (drop 2 p) x * (f (d + 4 * b)).elim 0 fun a =>
        eqv 8 (cat 2 p (drop (h + 6) p)) (d + 4 * b) * (1 + base a.1 x ^ a.2) else 0 := by
    have hl : d + 4 * x < 2 ^ (h + 6) := by omega
    have i1 : (d + 4 * x + 2 ^ (h + 6) * b) / 4 % 2 ^ (h + 4) = x := by
      rw [e2, show (d + 4 * x + 4 * 2 ^ (h + 4) * b) / 4 = x + 2 ^ (h + 4) * b by rw [Nat.mul_assoc]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have i2 : (d + 4 * x + 2 ^ (h + 6) * b) % 4 = d := by rw [e2, Nat.mul_assoc]; omega
    have i3 : (d + 4 * x + 2 ^ (h + 6) * b) / 2 ^ (h + 6) = b := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, Nat.zero_add]
    have q1 : eqv (h + 6) p (d + 4 * x) = eqv 2 p d * eqv (h + 4) (drop 2 p) x := by
      rw [show h + 6 = 2 + (h + 4) by omega]; exact eqv_split 2 (h + 4) p hd x
    have q2 : eqv 8 (cat 2 p (drop (h + 6) p)) (d + 4 * b) = eqv 2 p d * eqv 6 (drop (h + 6) p) b := by
      exact (eqv_split 2 6 _ hd b).trans (congrArg₂ (· * ·) (eqv_congr (fun i hi => if_pos hi) _)
        (eqv_congr (fun i _ => by simp [drop, cat]; omega) _))
    rw [eqv_split (h + 6) 6 p hl, leafTable, i1, i2, i3, q1, q2]
    split
    · cases f (d + 4 * b) with
      | none => simp only [Option.elim]; linear_combination eqv 2 p d * eqv (h + 4) (drop 2 p) x * eqv 6 (drop (h + 6) p) b * two
      | some a => simp only [Option.elim]; ring
    · linear_combination eqv 2 p d * eqv (h + 4) (drop 2 p) x * eqv 6 (drop (h + 6) p) b * two
  have e3 (b : ℕ) : ∑ j ∈ range (2 ^ (h + 6)), eqv (h + 6 + 6) p (j + 2 ^ (h + 6) * b) *
      (1 + leafTable h count f base (j + 2 ^ (h + 6) * b)) = ∑ x ∈ range count, ∑ d ∈ range 4, eqv (h + 4) (drop 2 p) x *
        (f (d + 4 * b)).elim 0 fun a => eqv 8 (cat 2 p (drop (h + 6) p)) (d + 4 * b) * (1 + base a.1 x ^ a.2) := by
    rw [show range (2 ^ (h + 6)) = range (4 * 2 ^ (h + 4)) by rw [e2], sum_split,
      sum_congr rfl fun x hx => sum_congr rfl fun d hd => key b d x (mem_range.1 hd) (mem_range.1 hx),
      ← sum_subset (range_subset_range.2 hc) fun x _ hx => sum_eq_zero fun d _ => if_neg (mem_range.not.1 hx)]
    exact sum_congr rfl fun x hx => sum_congr rfl fun d _ => if_pos (mem_range.1 hx)
  rw [sum_congr rfl fun b _ => e3 b, sum_comm, sideSum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_listed, show 256 = 4 * 2 ^ 6 from rfl, sum_split, mul_sum]
  exact sum_congr rfl fun b _ => (mul_sum ..).symm

/-! ## The tables of the whole form -/

theorem raised_mul {R : Type} (A : Ext R) (l : Tape.Linked L) (c w : ℕ) (f : R) {g : ℕ → ℕ}
    (h : ∀ t < A.d, g (c + t) = w * A.coord f t) : raised l c A.d g = baseOf A l.eta c f ^ w := by
  rw [raised, baseOf, ← prod_pow]
  exact prod_congr rfl fun t ht => by rw [h t (mem_range.1 ht), ← pow_mul, Nat.mul_comm]
theorem raised_zero (l : Tape.Linked L) (c n : ℕ) {g : ℕ → ℕ} (h : ∀ t < n, g (c + t) = 0) : raised l c n g = 1 :=
  prod_eq_one fun t ht => by rw [h t (mem_range.1 ht), pow_zero]

variable {F G : Type} [CommRing F] [CommRing G] (A : Ext F) (B : Ext G) (S : Aggregate.Flat.Digested)
/-- The entries in use. -/
def entries : ℕ := 16 * ((S.slots + 2 ^ (S.r - 4) - 1) / 2 ^ (S.r - 4))
/-- The weight of entry x at the points on coefficients and slots. -/
def entryAt {R : Type} [CommRing R] (xu xs : ℕ → R) (x : ℕ) : R := eqR (S.high + 4) (cat 4 xu fun k => xs (S.r - 4 + k)) x
variable (o : Aggregate.Flat.Sums F G) (l : Tape.Linked L)

theorem raised_ring : (fun i => raised l 0 A.d (S.power A B o i)) =
    leafTable S.high (entries S) part fun m x => baseOf A l.eta 0 (o.weight m * entryAt S o.xu o.xs x) := by
  funext i
  unfold leafTable
  split
  · rename_i hx
    cases hp : part (i % 4 + 4 * (i / 2 ^ (S.high + 6))) with
    | none =>
      refine raised_zero l 0 _ fun t ht => ?_
      simp only [Aggregate.Flat.Digested.power, Aggregate.Flat.Pub.wide, Nat.zero_add, if_pos ht, hp]
      exact if_pos hx
    | some a =>
      refine raised_mul A l 0 _ _ fun t ht => ?_
      simp only [Aggregate.Flat.Digested.power, Aggregate.Flat.Pub.wide, Nat.zero_add, if_pos ht, hp]
      exact if_pos hx
  · rename_i hx
    exact raised_zero l 0 _ fun t _ => if_neg hx
theorem raised_digest : (fun i => raised l A.d B.d (S.power A B o i)) =
    leafTable S.high (entries S) (digitPart 108 7) fun m x => baseOf B l.eta A.d (eqR 4 o.yg m * entryAt S o.yu o.ys x) := by
  funext i
  unfold leafTable digitPart
  split
  · rename_i hx
    cases hp : (List.range 108).find? fun j => planeAt j = i % 4 + 4 * (i / 2 ^ (S.high + 6)) with
    | none =>
      have hp' : ((List.range 108).find? fun j => planeAt j = i % 4 + 4 * (i / 2 ^ S.wide)) = none := hp
      refine raised_zero l _ _ fun t _ => ?_
      simp only [Aggregate.Flat.Digested.power, if_neg (Nat.le_add_right A.d t).not_gt, hp']
      exact if_pos hx
    | some a =>
      have hp' : ((List.range 108).find? fun j => planeAt j = i % 4 + 4 * (i / 2 ^ S.wide)) = some a := hp
      refine raised_mul B l _ _ _ fun t _ => ?_
      simp only [Aggregate.Flat.Digested.power, if_neg (Nat.le_add_right A.d t).not_gt, hp', Nat.add_sub_cancel_left]
      exact if_pos hx
  · rename_i hx
    exact raised_zero l _ _ fun t _ => if_neg hx

end Refine.Flat
