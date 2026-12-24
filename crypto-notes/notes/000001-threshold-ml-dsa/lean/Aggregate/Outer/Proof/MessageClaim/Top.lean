import Aggregate.Outer.Statement.MessageClaim

open Finset Aggregate.Iop.ClaimFold

namespace Aggregate.Iop.MessageClaim

section Eq
variable {E : Type} [Field E]

theorem eqN_congr {n : ℕ} {x y : ℕ → E} (h : ∀ i < n, x i = y i) (j : ℕ) : eqN n x j = eqN n y j :=
  prod_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem eqN_add (a b : ℕ) (x : ℕ → E) (u v : ℕ) (hu : u < 2 ^ a) :
    eqN (a + b) x (u + 2 ^ a * v) = eqN a x u * eqN b (fun i => x (a + i)) v := by
  unfold eqN
  rw [prod_range_add]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [add_comm u, Nat.testBit_two_pow_mul_add _ hu, if_pos (mem_range.1 hi)]
  · refine prod_congr rfl fun i _ => ?_
    rw [add_comm u, Nat.testBit_two_pow_mul_add _ hu, if_neg (show ¬ a + i < a by omega),
      Nat.add_sub_cancel_left]

theorem eqN_pad (a n : ℕ) (x : ℕ → E) (j : ℕ) (hj : j < 2 ^ a) (h : a ≤ n) :
    eqN n x j = eqN a x j * ∏ i ∈ Ico a n, (1 - x i) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := eqN_add a b x j 0 hj
  rw [Nat.mul_zero, Nat.add_zero] at e
  rw [e, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  simp [eqN]

theorem eqN_zero (n : ℕ) (x : ℕ → E) (j i : ℕ) (hi : i < n) (hb : j.testBit i = true) (hx : x i = 0) :
    eqN n x j = 0 :=
  prod_eq_zero (mem_range.2 hi) (by simp [hb, hx])

theorem lt_of_bit {n j i : ℕ} (hj : j < 2 ^ n) (hb : j.testBit i = true) : i < n := by
  by_contra hl
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hl)))] at hb
  exact absurd hb (by simp)

theorem eqN_bits (n c j : ℕ) (hc : c < 2 ^ n) (hj : j < 2 ^ n) :
    eqN n (fun i => (bit (c.testBit i) : E)) j = if j = c then 1 else 0 := by
  split_ifs with h
  · subst h
    exact prod_eq_one fun i _ => by cases h : j.testBit i <;> simp [bit, h]
  · obtain ⟨i, hi⟩ : ∃ i, j.testBit i ≠ c.testBit i := by
      by_contra hn
      exact h (Nat.eq_of_testBit_eq fun i => by by_contra h'; exact hn ⟨i, h'⟩)
    have hn : i < n := by
      cases h1 : j.testBit i
      · cases h2 : c.testBit i
        · exact absurd (h1.trans h2.symm) hi
        · exact lt_of_bit hc h2
      · exact lt_of_bit hj h1
    refine prod_eq_zero (mem_range.2 hn) ?_
    cases h1 : j.testBit i <;> cases h2 : c.testBit i <;> simp [bit, h1, h2] at hi ⊢

theorem MM_congr {ln : ℕ} (tab : ℕ → ℕ → W) {zo zo' zc zc' : ℕ → E} (ho : ∀ i < ln, zo i = zo' i)
    (hc : ∀ i < 20, zc i = zc' i) : MM ln tab zo zc = MM ln tab zo' zc' := by
  simp only [MM, ext, msgAt, eqN_congr ho, eqN_congr hc]

end Eq

section Stack
variable {E : Type} [Field E]

theorem sum_map_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → E) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem sum_map_range (n : ℕ) (f : ℕ → E) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem sum_map_filter {α : Type} (l : List α) (p : α → Bool) (f : α → E) :
    ((l.filter p).map f).sum = (l.map fun b => if p b then f b else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h, ih]

def weigh (MU M : ℕ) (col row sel ty : ℕ → E) (t s x y : ℕ) : E :=
  eqN 4 ty t * eqN 2 sel s * eqN M row x * eqN MU col y

variable [CharP E 2]

theorem factor (x : E) (b : Bool) : 1 + x + bit b = if b then x else 1 - x := by
  cases b
  · simp [bit, CharTwo.sub_eq_add]
  · simp only [bit, if_true]
    rw [add_comm 1 x, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem eqOn_point (MU M : ℕ) (col row sel ty : ℕ → E) (a : Entry E) :
    eqOn univ (point MU M col row sel ty) (fun k => bit (place MU M a k)) =
      weigh MU M col row sel ty a.ty a.sel a.x a.y := by
  let f : ℕ → E := fun i =>
    if i < MU then (if a.y.testBit i then col i else 1 - col i)
    else if i < MU + M then (if a.x.testBit (i - MU) then row (i - MU) else 1 - row (i - MU))
    else if i < MU + M + 2 then
      (if a.sel.testBit (i - (MU + M)) then sel (i - (MU + M)) else 1 - sel (i - (MU + M)))
    else (if a.ty.testBit (i - (MU + M + 2)) then ty (i - (MU + M + 2)) else 1 - ty (i - (MU + M + 2)))
  have h1 : eqOn univ (point MU M col row sel ty) (fun k => bit (place MU M a k)) =
      ∏ k : Fin (MU + M + 6), f k := by
    refine prod_congr rfl fun k _ => ?_
    rw [factor]
    simp only [f, point, place]
    split_ifs <;> rfl
  rw [h1, Fin.prod_univ_eq_prod_range f, show MU + M + 6 = MU + M + 2 + 4 from rfl, prod_range_add,
    prod_range_add, prod_range_add]
  have c1 : ∏ i ∈ range MU, f i = eqN MU col a.y :=
    prod_congr rfl fun i hi => by simp only [f, mem_range.1 hi, if_true]
  have c2 : ∏ i ∈ range M, f (MU + i) = eqN M row a.x :=
    prod_congr rfl fun i hi => by
      have := mem_range.1 hi
      simp only [f, show ¬ MU + i < MU by omega, show MU + i < MU + M by omega, if_true, if_false,
        Nat.add_sub_cancel_left]
  have c3 : ∏ i ∈ range 2, f (MU + M + i) = eqN 2 sel a.sel :=
    prod_congr rfl fun i hi => by
      have := mem_range.1 hi
      simp only [f, show ¬ MU + M + i < MU by omega, show ¬ MU + M + i < MU + M by omega,
        show MU + M + i < MU + M + 2 by omega, if_true, if_false, Nat.add_sub_cancel_left]
  have c4 : ∏ i ∈ range 4, f (MU + M + 2 + i) = eqN 4 ty a.ty :=
    prod_congr rfl fun i _ => by
      simp only [f, show ¬ MU + M + 2 + i < MU by omega, show ¬ MU + M + 2 + i < MU + M by omega,
        show ¬ MU + M + 2 + i < MU + M + 2 by omega, if_false, Nat.add_sub_cancel_left]
  rw [c1, c2, c3, c4, weigh]
  ring

theorem entrySum_point (MU M : ℕ) (es : List (Entry E)) (col row sel ty : ℕ → E) :
    entrySum MU M es (point MU M col row sel ty) =
      (es.map fun a => weigh MU M col row sel ty a.ty a.sel a.x a.y * a.e).sum := by
  simp only [entrySum, eqOn_point]

theorem mt_point (MU M ln k : ℕ) (tab : ℕ → ℕ → ℕ → W) (col row sel ty : ℕ → E) :
    entrySum MU M (mtEntries ln k tab) (point MU M col row sel ty) =
      ∑ c ∈ range k, ∑ j ∈ range (2 ^ ln), ∑ i ∈ range 27, ∑ b ∈ range 64,
        if (tab c j i).getLsbD b then
          weigh MU M col row sel ty 14 (b / 16) (b % 16 + 16 * crOf i + 32 * idxOf i) (c + 4 * j)
        else 0 := by
  rw [entrySum_point, mtEntries]
  simp only [sum_map_flatMap, List.map_map, sum_map_filter, sum_map_range, Function.comp_def, mul_one]

omit [CharP E 2] in
theorem weigh_eq (MU M ln : ℕ) (col row sel ty : ℕ → E) (c j b y : ℕ) (hMU : ln + 2 ≤ MU) (hM : 18 ≤ M)
    (hc : c < 4) (hj : j < 2 ^ ln) (hb : b < 64) (hy : y < 2 ^ 14) :
    weigh MU M col row sel ty 14 (b / 16) (b % 16 + 16 * y) (c + 4 * j) =
      eqN 4 ty 14 * (∏ i ∈ Ico (ln + 2) MU, (1 - col i)) * (∏ i ∈ Ico 18 M, (1 - row i)) *
        (eqN 2 col c * (eqN ln (fun i => col (2 + i)) j *
          eqN 20 (fun i => if i < 4 then row i else if i < 6 then sel (i - 4) else row (i - 2)) (b + 64 * y))) := by
  set q : ℕ → E := fun i => if i < 4 then row i else if i < 6 then sel (i - 4) else row (i - 2) with hq
  have hcol : eqN MU col (c + 4 * j) =
      eqN 2 col c * eqN ln (fun i => col (2 + i)) j * ∏ i ∈ Ico (ln + 2) MU, (1 - col i) := by
    rw [eqN_pad (ln + 2) MU _ _ (by rw [pow_add]; omega) hMU, add_comm ln 2]
    exact congrArg (· * _) (eqN_add 2 ln col c j hc)
  have hrow : eqN M row (b % 16 + 16 * y) =
      eqN 4 row (b % 16) * eqN 14 (fun i => row (4 + i)) y * ∏ i ∈ Ico 18 M, (1 - row i) := by
    rw [eqN_pad 18 M _ _ (by omega) hM]
    exact congrArg (· * _) (eqN_add 4 14 row (b % 16) y (by omega))
  have hq20 : eqN 20 q (b + 64 * y) =
      eqN 4 row (b % 16) * eqN 2 sel (b / 16) * eqN 14 (fun i => row (4 + i)) y := by
    have e1 := eqN_add 6 14 q b y hb
    have e2 := eqN_add 4 2 q (b % 16) (b / 16) (by omega)
    rw [show b % 16 + 2 ^ 4 * (b / 16) = b by omega] at e2
    have c1 : eqN 4 q (b % 16) = eqN 4 row (b % 16) := eqN_congr (fun i hi => by simp [hq, hi]) _
    have c2 : eqN 2 (fun i => q (4 + i)) (b / 16) = eqN 2 sel (b / 16) :=
      eqN_congr (fun i hi => by simp [hq, show 4 + i < 6 by omega]) _
    have c3 : eqN 14 (fun i => q (6 + i)) y = eqN 14 (fun i => row (4 + i)) y :=
      eqN_congr (fun i _ => by
        simp only [hq, show ¬ 6 + i < 4 by omega, show ¬ 6 + i < 6 by omega, if_false, show 6 + i - 2 = 4 + i by omega]) _
    exact e1.trans (by rw [← c1, ← c2, ← c3, ← e2])
  rw [weigh, hcol, hrow, hq20]
  ring

theorem mt_closed (MU M ln k : ℕ) (tab : ℕ → ℕ → ℕ → W) (col row sel ty : ℕ → E) (hk : k ≤ 4)
    (hMU : ln + 2 ≤ MU) (hM : 18 ≤ M) :
    entrySum MU M (mtEntries ln k tab) (point MU M col row sel ty) =
      eqN 4 ty 14 * (∏ i ∈ Ico (ln + 2) MU, (1 - col i)) * (∏ i ∈ Ico 18 M, (1 - row i)) *
        ∑ c ∈ range k, eqN 2 col c * MM ln (tab c) (fun i => col (2 + i))
          (fun i => if i < 4 then row i else if i < 6 then sel (i - 4) else row (i - 2)) := by
  rw [mt_point]
  simp only [MM, ext, msgAt, mul_sum]
  refine sum_congr rfl fun c hc => sum_congr rfl fun j hj => sum_congr rfl fun i hi => sum_congr rfl fun b hb => ?_
  split_ifs
  · have hy : crOf i + 2 * idxOf i < 2 ^ 14 := by
      have := mem_range.1 hi
      unfold crOf idxOf; split_ifs <;> omega
    have e := weigh_eq MU M ln col row sel ty c j b _ hMU hM (lt_of_lt_of_le (mem_range.1 hc) hk)
      (mem_range.1 hj) (mem_range.1 hb) hy
    rw [show b % 16 + 16 * crOf i + 32 * idxOf i = b % 16 + 16 * (crOf i + 2 * idxOf i) by ring,
      show b + 64 * crOf i + 128 * idxOf i = b + 64 * (crOf i + 2 * idxOf i) by ring, e]
  · simp

theorem mt_off (MU M ln k : ℕ) (tab : ℕ → ℕ → ℕ → W) (col row sel ty : ℕ → E)
    (h : ty 1 = 0 ∨ ty 2 = 0) : entrySum MU M (mtEntries ln k tab) (point MU M col row sel ty) = 0 := by
  have z : eqN 4 ty 14 = 0 := by
    rcases h with h | h
    · exact eqN_zero 4 _ 14 1 (by norm_num) (by decide) h
    · exact eqN_zero 4 _ 14 2 (by norm_num) (by decide) h
  rw [mt_point]
  simp only [weigh, z, zero_mul, ite_self, sum_const_zero]

theorem key_off (MU M ln mu sl cut : ℕ) (key : List (Entry E)) (h : KeyOk MU ln mu sl cut key)
    (col row sel : ℕ → E) : entrySum MU M key (point MU M (pad (ln + 2) col) row sel (bits 14)) = 0 := by
  obtain ⟨hmu, htest, hkey⟩ := h
  rw [entrySum_point]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h16, h14⟩ := hkey e he
  by_cases ht : e.ty = 14
  · have hlt : e.y < 2 ^ MU := by
      have h1 : 2 ^ mu ≤ 2 ^ MU := Nat.pow_le_pow_right (by norm_num) hmu
      have h2 : 0 < 2 ^ sl := Nat.two_pow_pos sl
      have h3 : 0 < 2 ^ mu := Nat.two_pow_pos mu
      rw [h14 ht]; omega
    obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (show 2 ^ (ln + 2) ≤ e.y from h14 ht ▸ htest)
    have z : eqN MU (pad (ln + 2) col) e.y = 0 :=
      eqN_zero _ _ _ i (lt_of_bit hlt hb) hb (by simp only [pad, show ¬ i < ln + 2 by omega, if_false])
    rw [weigh, z, mul_zero, zero_mul]
  · have z : eqN 4 (bits 14 : ℕ → E) e.ty = 0 := (eqN_bits 4 14 e.ty (by norm_num) h16).trans (if_neg ht)
    rw [weigh, z, zero_mul, zero_mul, zero_mul, zero_mul]

theorem mt_claim (MU M ln k c : ℕ) (tab : ℕ → ℕ → ℕ → W) (zo zc : ℕ → E) (hk : k ≤ 4) (hc : c < k)
    (hMU : ln + 2 ≤ MU) (hM : 18 ≤ M) :
    entrySum MU M (mtEntries ln k tab)
      (point MU M (pad (ln + 2) fun b => if b < 2 then bits c b else zo (b - 2)) (pad 18 (rowOf zc))
        (selOf zc) (bits 14)) = MM ln (tab c) zo zc := by
  set col : ℕ → E := pad (ln + 2) fun b => if b < 2 then bits c b else zo (b - 2) with hcol
  have hty : eqN 4 (bits 14 : ℕ → E) 14 = 1 :=
    (eqN_bits 4 14 14 (by norm_num) (by norm_num)).trans (if_pos rfl)
  have h1 : ∏ i ∈ Ico (ln + 2) MU, (1 - col i) = 1 := prod_eq_one fun i hi => by
    have := (mem_Ico.1 hi).1
    simp only [hcol, pad, show ¬ i < ln + 2 by omega, if_false, sub_zero]
  have h2 : ∏ i ∈ Ico 18 M, (1 - pad 18 (rowOf zc) i) = 1 := prod_eq_one fun i hi => by
    have := (mem_Ico.1 hi).1
    simp only [pad, show ¬ i < 18 by omega, if_false, sub_zero]
  have hleaf : ∀ d < k, eqN 2 col d = if d = c then 1 else 0 := fun d hd =>
    (eqN_congr (fun i hi => by simp only [hcol, pad, hi, show i < ln + 2 by omega, if_true, bits]) d).trans
      (eqN_bits 2 c d (by omega) (by omega))
  rw [mt_closed MU M ln k tab _ _ _ _ hk hMU hM, hty, h1, h2, one_mul, one_mul, one_mul,
    sum_eq_single c (fun d hd hne => by rw [hleaf d (mem_range.1 hd), if_neg hne, zero_mul])
      (fun h => absurd (mem_range.2 hc) h), hleaf c hc, if_pos rfl, one_mul]
  refine MM_congr _ (fun i hi => ?_) fun i hi => ?_
  · simp only [hcol, pad, show ¬ 2 + i < 2 by omega, show 2 + i < ln + 2 by omega, if_false, if_true,
      Nat.add_sub_cancel_left]
  · simp only [pad, rowOf, selOf]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

omit [CharP E 2] in
theorem held_point (MU M Cz n : ℕ) (col row sel ty : ℕ → E) (hn : n ≤ Cz) (h3 : ty 3 = 1) :
    Held (zOf MU M Cz) (point MU M (pad n col) (pad 18 row) sel ty) := by
  intro x b hx
  have hlt := x.isLt
  unfold zOf at hx
  split_ifs at hx with h1 h2
  · obtain rfl : false = b := Option.some.inj hx
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · simp only [point, pad, a2, if_true, show ¬ x.val < n by omega, if_false, bit, Bool.false_eq_true]
    · simp only [point, pad, show ¬ x.val < MU by omega, a2, if_true, show ¬ x.val - MU < 18 by omega,
        if_false, bit, Bool.false_eq_true]
  · obtain rfl : true = b := Option.some.inj hx
    simp only [point, show ¬ x.val < MU by omega, show ¬ x.val < MU + M by omega,
      show ¬ x.val < MU + M + 2 by omega, if_false, show x.val - (MU + M + 2) = 3 by omega, h3, bit, if_true]

end Stack

theorem message_claim : ClaimStmt := by
  intro E _ _ MU M Cz ln k mu sl cut key tab c L hk hc hln hCz hM hkey
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [claim, Holds, table, show ¬ (5 = 0) by omega, show ¬ (5 < 5) by omega, if_false]
    rw [key_off MU M ln mu sl cut key hkey, mt_claim MU M ln k c tab _ _ hk hc (by omega) hM, zero_add]
    exact eq_comm
  · have : entrySum MU M (mtEntries ln k tab) (claim MU M Cz ln c L i).1 = 0 := by
      interval_cases i <;> simp only [claim] <;> norm_num <;> apply mt_off <;> simp [bits, bit] <;> decide
    simp only [Holds, table, this, add_zero]
  · interval_cases i <;> simp only [claim] <;> norm_num <;> apply held_point <;>
      first | omega | (simp [bits, bit]; try decide)

theorem message_closed : ClosedStmt := by
  intro E _ _ MU M ln k tab col row sel ty hk hMU hM
  simpa only [CharTwo.sub_eq_add] using mt_closed MU M ln k tab col row sel ty hk hMU hM

theorem message_pins : PinsStmt := by
  intro MU M Cz ln mu sl cut h
  simp only [pins, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h <;> norm_num

def leNat (c : List Octet) : ℕ := ∑ i ∈ range c.length, (c.getD i 0).val * 256 ^ i

theorem leNat_cons (x : Octet) (c : List Octet) : leNat (x :: c) = x.val + 256 * leNat c := by
  simp only [leNat, List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, mul_sum]
  rw [pow_zero, mul_one, add_comm]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

theorem leNat_lt : ∀ c : List Octet, leNat c < 256 ^ c.length
  | [] => by simp [leNat]
  | x :: c => by
    have := leNat_lt c
    have := x.isLt
    rw [leNat_cons, List.length_cons, pow_succ]; omega

theorem leNat_inj : ∀ a b : List Octet, a.length = b.length → leNat a = leNat b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, hl, h => by
    have := x.isLt
    have := y.isLt
    rw [leNat_cons, leNat_cons] at h
    rw [Fin.ext (show x.val = y.val by omega), leNat_inj a b (by simpa using hl) (by omega)]

theorem leWord_inj (a b : List Octet) (hl : a.length = b.length) (h8 : a.length ≤ 8)
    (h : leWord a = leWord b) : a = b := by
  have small : ∀ c : List Octet, c.length ≤ 8 → leNat c < 2 ^ 64 := fun c hc =>
    lt_of_lt_of_le (leNat_lt c) (le_trans (Nat.pow_le_pow_right (by norm_num) hc) (by norm_num))
  have e : leNat a % 2 ^ 64 = leNat b % 2 ^ 64 := by
    simpa only [leWord, leNat, BitVec.toNat_ofNat] using congrArg BitVec.toNat h
  rw [Nat.mod_eq_of_lt (small a h8), Nat.mod_eq_of_lt (small b (hl ▸ h8))] at e
  exact leNat_inj a b hl e

theorem chunks8_length (n : ℕ) : ∀ bs : List Octet, bs.length = n → (chunks8 bs).length = (n + 7) / 8 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro bs hn
    cases bs with
    | nil => subst hn; simp [chunks8]
    | cons b rest =>
      rw [List.length_cons] at hn
      rw [chunks8, List.length_cons, ih (n - 8) (by omega) _ (by simp; omega)]
      omega

theorem chunks8_inj (n : ℕ) : ∀ a b : List Octet, a.length = n → b.length = n → chunks8 a = chunks8 b → a = b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb h
    cases a with
    | nil => exact (List.length_eq_zero_iff.1 (hb.trans ha.symm)).symm
    | cons x a =>
      cases b with
      | nil => exact List.length_eq_zero_iff.1 (ha.trans hb.symm)
      | cons y b =>
        rw [chunks8, chunks8, List.cons.injEq] at h
        have h1 := leWord_inj _ _ (by rw [List.length_take, List.length_take, ha, hb])
          (by rw [List.length_take]; omega) h.1
        have h2 := ih (n - 8) (by rw [List.length_cons] at ha; omega) _ _
          (by rw [List.length_drop, ha]) (by rw [List.length_drop, hb]) h.2
        rw [← List.take_append_drop 8 (x :: a), h1, h2, List.take_append_drop]

def spread (l : List (ℕ × List Octet)) : MsgList := l.flatMap fun x => List.replicate x.1 x.2

theorem spread_runs : ∀ R : MsgList, spread (runs R) = R
  | [] => rfl
  | m :: R => by
    have ih := spread_runs R
    unfold runs
    split
    · rename_i r m' rest h
      rw [h] at ih
      split_ifs with hm
      · subst hm; rw [← ih]; simp [spread, List.replicate_succ]
      · rw [← ih]; simp [spread]
    · rename_i h
      rw [h] at ih
      rw [← ih]; simp [spread]

theorem runs_bound : ∀ R : MsgList, ∀ x ∈ runs R, 0 < x.1 ∧ x.1 ≤ R.length ∧ x.2 ∈ R
  | [] => by simp [runs]
  | m :: R => by
    have ih := runs_bound R
    unfold runs
    split
    · rename_i r m' rest h
      rw [h] at ih
      have h1 := ih (r, m') (by simp)
      split_ifs with hm
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by simp, by simpa using h1.2.1, by simp⟩
        · have := ih x (List.mem_cons_of_mem _ hx)
          exact ⟨this.1, by simp; omega, List.mem_cons_of_mem _ this.2.2⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by simp, by simp, by simp⟩
        · have := ih x hx
          exact ⟨this.1, by simp; omega, List.mem_cons_of_mem _ this.2.2⟩
    · simp

theorem words_inj : ∀ l l' : List (ℕ × List Octet), (∀ x ∈ l, x.1 < 2 ^ 16 ∧ x.2.length ≤ 207) →
    (∀ x ∈ l', x.1 < 2 ^ 16 ∧ x.2.length ≤ 207) →
    (l.flatMap fun x => BitVec.ofNat 64 (x.1 + 2 ^ 16 * x.2.length) :: chunks8 x.2) =
      (l'.flatMap fun x => BitVec.ofNat 64 (x.1 + 2 ^ 16 * x.2.length) :: chunks8 x.2) → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | (r, m) :: l, (r', m') :: l', h1, h2, h => by
    obtain ⟨a1, a2⟩ := h1 (r, m) (by simp)
    obtain ⟨b1, b2⟩ := h2 (r', m') (by simp)
    simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at h a1 a2 b1 b2
    have e := congrArg BitVec.toNat h.1
    simp only [BitVec.toNat_ofNat] at e
    have hr : r = r' ∧ m.length = m'.length := by omega
    obtain ⟨hc, ht⟩ := List.append_inj h.2
      (by rw [chunks8_length _ m rfl, chunks8_length _ m' rfl, hr.2])
    rw [hr.1, chunks8_inj _ m m' rfl hr.2.symm hc, words_inj l l' (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) ht]

theorem message_code : CodeStmt := fun R R' h h' e => by
  have fit : ∀ R, Fits R → ∀ x ∈ runs R, x.1 < 2 ^ 16 ∧ x.2.length ≤ 207 := fun R h x hx =>
    ⟨lt_of_le_of_lt (runs_bound R x hx).2.1 h.1, h.2 _ (runs_bound R x hx).2.2⟩
  rw [← spread_runs R, ← spread_runs R', words_inj _ _ (fit R h) (fit R' h') e]

end Aggregate.Iop.MessageClaim
