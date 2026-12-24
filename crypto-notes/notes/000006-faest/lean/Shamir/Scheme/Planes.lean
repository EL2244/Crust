import Shamir.Scheme.Poly
import Rep3.Basic.Fields
/-! Each bit of a sharing over K is a vector of elements of the small field. -/
namespace Faest.Shamir.Small
open Rep3
open List (range finRange)
variable {ν n : Nat} {ι : Type} [Ok ν]

def ofB (t : Bool) : Small ν := if t then 1 else 0
def bit (b : Nat) (v : K) : Small ν := ofB (v.val.getLsbD b)
def T (a : Small ν) : Small ν := ofB (trace a)

theorem ofB_xor (s t) : (ofB (s ^^ t) : Small ν) = ofB s + ofB t := by cases s <;> cases t <;> simp [ofB] <;> grind
theorem ofB_and (s t) : (ofB (s && t) : Small ν) = ofB s * ofB t := by cases s <;> cases t <;> simp [ofB] <;> grind
theorem ofB_inj {s t} (h : (ofB s : Small ν) = ofB t) : s = t := by
  have := zero_ne_one (ν := ν)
  cases s <;> cases t <;> simp_all [ofB]
theorem ofB_sq (s) : (ofB s : Small ν) * ofB s = ofB s := by rw [← ofB_and, Bool.and_self]
theorem bit_add (b u v) : (bit b (u + v) : Small ν) = bit b u + bit b v := by simp [bit, ← ofB_xor]
omit [Ok ν] in
theorem bit_zero (b) : (bit b 0 : Small ν) = 0 := by simp [bit, ofB]
theorem bit_total (b) (l : List ι) (f : ι → K) : (bit b (total l f) : Small ν) = sumOf l fun i => bit b (f i) := by
  induction l with
  | nil => exact bit_zero b
  | cons a l ih => rw [total_cons, bit_add, ih]; rfl
theorem bit_sum (b) (f : Fin n → K) : (bit b (sum f) : Small ν) = sumOf (finRange n) fun i => bit b (f i) := bit_total ..
theorem bit_times (b t v) : (bit b (times t v) : Small ν) = ofB t * bit b v := by
  cases t
  · simp only [times, ofB, Bool.false_eq_true, ite_false, bit_zero]; grind
  · simp only [times, ofB, ite_true]; grind
theorem bit_ext {u v : K} (h : ∀ b, b < 128 → (bit b u : Small ν) = bit b v) : u = v :=
  GF.ext (bv_ext fun b l => ofB_inj (h b l))
theorem T_add (a b : Small ν) : T (a + b) = T a + T b := by simp only [T, trace_add, ofB_xor]
theorem T_zero : T (0 : Small ν) = 0 := by simp [T, trace_zero, ofB]
theorem T_sumOf (l : List ι) (f : ι → Small ν) : T (sumOf l f) = sumOf l fun i => T (f i) := by
  induction l with
  | nil => exact T_zero
  | cons a l ih => rw [sumOf_cons, T_add, ih]; rfl
theorem T_ofB (t) (a : Small ν) : T (ofB t * a) = ofB t * T a := by
  cases t
  · have : (0 : Small ν) * a = 0 := by grind
    simp only [ofB, Bool.false_eq_true, ite_false, this, T_zero]; grind
  · have : (1 : Small ν) * a = a := by grind
    simp only [ofB, ite_true, this]; grind
theorem T_bit (b v) (a : Small ν) : T (bit b v * a) = bit b v * T a := T_ofB ..
theorem T_basis {p} (h : p < ν) : T (basis ν p) = 1 := by simp [T, trace_basis h, ofB]
theorem T_inj {a b : Small ν} (h : ∀ p, p < ν → T (basis ν p * a) = T (basis ν p * b)) : a = b := by
  rw [← expand a, ← expand b]
  exact sumOf_congr fun p m => by rw [ofB_inj (h p (List.mem_range.1 m))]
theorem pos : 0 < ν := by have := Ok.two (ν := ν); omega

def raw (b : Nat) (s : Share ν) : Small ν := sumOf (finRange ν) fun p => bit b (s p) * basis ν p
def elem (b : Nat) (x : Sharing n ν) (j : Fin n) : Small ν := raw b (x j) * inverse (scale j)

theorem T_raw (b) (s : Share ν) (c) : T (c * raw b s) = sumOf (finRange ν) fun p => bit b (s p) * T (c * basis ν p) := by
  rw [raw, mul_sumOf, T_sumOf]
  exact sumOf_congr fun p _ => by rw [← T_bit]; congr 1; grind
theorem coord_raw (b) (s : Share ν) (p : Fin ν) : T (basis ν p * raw b s) = bit b (s p) := by
  rw [T_raw, sumOf_single (List.nodup_finRange ν) (List.mem_finRange p) fun q _ e => by
    rw [T, dual p.isLt q.isLt, decide_eq_false fun h => e (Fin.ext h.symm)]; simp only [ofB, Bool.false_eq_true, ite_false]; grind]
  rw [T, dual p.isLt p.isLt]; simp only [ofB, decide_true, ite_true]; grind
theorem raw_eq {b} {s : Share ν} {a} (h : ∀ p : Fin ν, bit b (s p) = T (basis ν p * a)) : raw b s = a :=
  T_inj fun p l => (coord_raw b s ⟨p, l⟩).trans (h ⟨p, l⟩)
theorem dot_raw (b c) (s t : Share ν) : (sumOf (finRange ν) fun p => bit b (s p) * bit c (t p)) = T (raw c t * raw b s) := by
  rw [T_raw]
  exact sumOf_congr fun p _ => by rw [Small.mul_comm (raw c t), coord_raw]

theorem bit_form (b) (c : Fin n → Small ν) (x : Sharing n ν) :
    bit b ((form c).eval x) = T (sumOf (finRange n) fun j => c j * elem b x j) := by
  rw [Table.eval, bit_sum, T_sumOf]
  refine sumOf_congr fun j _ => ?_
  rw [bit_sum, show c j * elem b x j = (c j * inverse (scale j)) * raw b (x j) by unfold elem; grind, T_raw]
  refine sumOf_congr fun q _ => ?_
  rw [bit_times, Small.mul_comm]
  show _ * T _ = _
  congr 2; simp only [mul_eq]; grind

/-! ## Coefficients -/

def C (q : Nat) (a : Small ν) : Small ν := ofB (a.val.getLsbD q)
def pol (b : Nat) (s : Share ν) : Small ν := sumOf (finRange ν) fun p => bit b (s p) * power p

theorem C_add (q) (a b : Small ν) : C q (a + b) = C q a + C q b := by simp [C, val_add, ← ofB_xor]
omit [Ok ν] in
theorem C_zero (q) : C q (0 : Small ν) = 0 := by simp [C, val_zero, ofB]
theorem C_sumOf (q) (l : List ι) (f : ι → Small ν) : C q (sumOf l f) = sumOf l fun i => C q (f i) := by
  induction l with
  | nil => exact C_zero q
  | cons a l ih => rw [sumOf_cons, C_add, ih]; rfl
theorem C_ofB (q t) (a : Small ν) : C q (ofB t * a) = ofB t * C q a := by
  cases t
  · have : (0 : Small ν) * a = 0 := by grind
    simp only [ofB, Bool.false_eq_true, ite_false, this, C_zero]; grind
  · have : (1 : Small ν) * a = a := by grind
    simp only [ofB, ite_true, this]; grind
theorem C_bit (q b v) (a : Small ν) : C q (bit b v * a) = bit b v * C q a := C_ofB ..
omit [Ok ν] in
theorem C_power {p q} (hq : q < ν) : C q (power p : Small ν) = ofB (decide (p = q)) := by
  simp only [C, power, ofNat, BitVec.getLsbD_ofNat, hq, Nat.testBit_two_pow, decide_true, Bool.true_and]
theorem C_inj {a b : Small ν} (h : ∀ p, p < ν → C p a = C p b) : a = b := ext (bv_ext fun p l => ofB_inj (h p l))
theorem C_pol (q b) (s : Share ν) (c) : C q (c * pol b s) = sumOf (finRange ν) fun p => bit b (s p) * C q (c * power p) := by
  rw [pol, mul_sumOf, C_sumOf]
  exact sumOf_congr fun p _ => by rw [← C_bit]; congr 1; grind
theorem coord_pol (b) (s : Share ν) (p : Fin ν) : C p (pol b s) = bit b (s p) := by
  rw [← Small.one_mul (pol b s), C_pol, sumOf_single (List.nodup_finRange ν) (List.mem_finRange p) fun q _ e => by
    rw [Small.one_mul, C_power p.isLt, decide_eq_false fun h => e (Fin.ext h)]; simp only [ofB, Bool.false_eq_true, ite_false]; grind]
  rw [Small.one_mul, C_power p.isLt]; simp only [ofB, decide_true, ite_true]; grind
theorem pol_eq {b} {s : Share ν} {a} (h : ∀ p : Fin ν, bit b (s p) = C p a) : pol b s = a :=
  C_inj fun p l => (coord_pol b s ⟨p, l⟩).trans (h ⟨p, l⟩)
theorem pol_zero (b) : pol b (fun _ : Fin ν => (0 : K)) = 0 := sumOf_zero fun p _ => by rw [bit_zero]; grind
theorem bit_bitForm (b p) (c : Fin n → Small ν) (x : Sharing n ν) :
    bit b ((bitForm p c).eval x) = C p (sumOf (finRange n) fun j => c j * pol b (x j)) := by
  rw [Table.eval, bit_sum, C_sumOf]
  refine sumOf_congr fun j _ => ?_
  rw [bit_sum, C_pol]
  exact sumOf_congr fun q _ => by rw [bit_times, Small.mul_comm]; rfl

/-! ## Points -/

section
variable (hn : n < 2 ^ ν)
include hn
omit [Ok ν] in
theorem point_toNat (i : Fin n) : (point i : Small ν).val.toNat = i.val + 1 := by
  have := i.isLt
  simp only [point, ofNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
omit [Ok ν] in
theorem point_inj {i j : Fin n} (h : (point i : Small ν) = point j) : i = j := by
  have := congrArg (·.val.toNat) h
  simp only [point_toNat hn] at this; exact Fin.ext (by omega)
omit [Ok ν] in
theorem point_ne (i : Fin n) : (point i : Small ν) ≠ 0 := fun h => by
  have := congrArg (·.val.toNat) h
  simp only [point_toNat hn, val_zero] at this; simp at this
omit [Ok ν] in
theorem nodup_points (Q : Members n) : (points Q : List (Small ν)).Nodup :=
  List.pairwise_map.2 (((List.nodup_finRange n).filter Q).imp fun e h => e (point_inj hn h))
omit [Ok ν] in
theorem mem_points {Q : Members n} {i : Fin n} : (point i : Small ν) ∈ points Q ↔ Q i = true := by
  simp only [points, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨fun ⟨j, q, e⟩ => point_inj hn e ▸ q, fun q => ⟨i, q, rfl⟩⟩
omit [Ok ν] in
theorem zero_not_mem (Q : Members n) : (0 : Small ν) ∉ points Q := fun m => by
  obtain ⟨j, -, e⟩ := List.mem_map.1 m
  exact point_ne hn j e
omit hn in
theorem scale_sq (i : Fin n) : (scale i : Small ν) * scale i = basis ν 0 * lagrange (points fun _ : Fin n => true) (point i) 0 := root_sq _
theorem scale_ne (i : Fin n) : (scale i : Small ν) ≠ 0 := fun e => by
  have := scale_sq (ν := ν) i
  rw [e] at this
  refine mul_ne_zero (a := basis ν 0) (fun z => ?_) (lagrange_ne (zero_not_mem hn _)) (by rw [← this]; grind)
  have := T_basis (pos (ν := ν))
  rw [z, T_zero] at this; exact zero_ne_one this
theorem raw_elem (b) (x : Sharing n ν) (i) : raw b (x i) = scale i * elem b x i := by
  have := mul_inverse (scale_ne hn i); unfold elem; grind
theorem coord (b) (x : Sharing n ν) (i p) : bit b (x i p) = T (basis ν p * scale i * elem b x i) := by
  rw [← coord_raw, raw_elem hn]; congr 1; grind
theorem elem_eq {b} {x : Sharing n ν} {i a} (h : ∀ p : Fin ν, bit b (x i p) = T (basis ν p * scale i * a)) : elem b x i = a := by
  have := mul_inverse (scale_ne hn i)
  rw [elem, raw_eq (a := scale i * a) fun p => by rw [h]; congr 1; grind]; grind
theorem share_ext {x y : Sharing n ν} {i} (h : ∀ b, elem b x i = elem b y i) : x i = y i :=
  funext fun p => bit_ext (ν := ν) fun b _ => by rw [coord hn, coord hn, h]
theorem elem_planes (b) (a : Fin n → Small ν) (v i) : elem b (Table.scale (fun i => planes i (a i)) v) i = bit b v * a i :=
  elem_eq hn fun p => by
    rw [Table.scale, bit_times, Small.mul_comm]
    show _ * T _ = _
    rw [← T_bit]; congr 1; simp only [mul_eq]; grind
theorem exists_fun (e : Fin n → Small ν) : ∃ f : Small ν → Small ν, (∀ j, f (point j) = e j) ∧ f 0 = 0 :=
  ⟨fun s => sumOf (finRange n) fun j => if point j = s then e j else 0,
   fun j => by
    show sumOf _ _ = _
    rw [sumOf_single (List.nodup_finRange n) (List.mem_finRange j) fun i _ ne => ite_eq_right fun h => ne (point_inj hn h), ite_eq_left rfl],
   sumOf_zero fun j _ => ite_eq_right (point_ne hn j)⟩
end

theorem elem_zero {b} {x : Sharing n ν} {i} (h : x i = fun _ => 0) : elem b x i = 0 := by
  rw [elem, h, raw, sumOf_zero fun p _ => by rw [bit_zero]; grind]; grind
omit [Ok ν] in
theorem length_points (Q : Members n) : (points Q : List (Small ν)).length = Q.size := by
  simp [points, Members.size, List.countP_eq_length_filter]

theorem sum_points (Q : Members n) (g : Small ν → Small ν) :
    sumOf (points Q) g = sumOf (finRange n) fun j => if Q j then g (point j) else 0 := by rw [points, sumOf_map, sumOf_filter]

theorem sum_through (nodes) (Q : Members n) (w x : Small ν) {e : Fin n → Small ν} {f : Small ν → Small ν}
    (h : ∀ j, Q j → f (point j) = e j) :
    (sumOf (finRange n) fun j => through nodes Q w x j * e j) = w * sumOf (points Q) fun s => lagrange nodes s x * f s := by
  rw [sum_points, mul_sumOf]
  refine sumOf_congr fun j _ => ?_
  unfold through
  split
  · next q => rw [h j q]; simp only [mul_eq]; grind
  · simp only [zero_eq]; grind

/-! ## Products in K, bit by bit -/

def unitVec (b : Nat) : K := ⟨BitVec.twoPow 128 b⟩

theorem expandK (u : K) : u = total (range 128) fun b => times (u.val.getLsbD b) (unitVec b) := by
  haveI := ok (ν := 2) (by omega) (by omega)
  refine bit_ext (ν := 2) fun c l => ?_
  rw [bit_total, sumOf_single List.nodup_range (List.mem_range.2 l) fun b _ e => ?_, bit_times]
  · simp only [bit, unitVec, BitVec.getLsbD_twoPow, l, decide_true, Bool.and_self, ofB, ite_true]; grind
  · rw [bit_times]; simp only [bit, unitVec, BitVec.getLsbD_twoPow, e, decide_false, Bool.and_false, ofB, Bool.false_eq_true, ite_false]; grind

theorem mul_expand (u v : K) : u * v = total (range 128) fun b => total (range 128) fun c =>
    times (u.val.getLsbD b && v.val.getLsbD c) (unitVec b * unitVec c) := by
  conv => lhs; rw [expandK u, total_mul]
  refine total_congr fun b _ => ?_
  conv => lhs; rw [expandK v, mul_total]
  refine total_congr fun c _ => ?_
  cases u.val.getLsbD b <;> cases v.val.getLsbD c <;> simp [times]

theorem product_of_bits {x y : Sharing n ν} {u v : K} (h : ∀ b c,
    (sumOf (finRange n) fun i => sumOf (finRange ν) fun p => bit b (x i p) * bit c (y i p)) = (bit b u * bit c v : Small ν)) :
    (sum fun i => dot (x i) (y i)) = u * v := by
  simp only [sum, dot]
  rw [mul_expand u v, total_congr fun i _ => total_congr fun p _ => mul_expand (x i p) (y i p),
    total_congr fun i _ => total_comm .., total_comm]
  refine total_congr fun b _ => ?_
  rw [total_congr fun i _ => total_comm .., total_comm]
  refine total_congr fun c _ => bit_ext (ν := ν) fun k _ => ?_
  rw [bit_times, ofB_and, bit_total, Small.mul_comm]
  show _ = _ * (bit b u * bit c v)
  rw [← h, mul_sumOf]
  refine sumOf_congr fun i _ => ?_
  rw [bit_total, mul_sumOf]
  exact sumOf_congr fun p _ => by rw [bit_times, ofB_and, Small.mul_comm]; rfl

end Faest.Shamir.Small
