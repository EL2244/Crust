import Refine.Aggregate.Proof.Opening.MathCode

open Finset Aggregate.Iop Refine.Aggregate.Math.Field

namespace Refine.Aggregate.Math.Opening

variable {K E : Type} [Field K] [Field E]

theorem dotL_ofFn {n : ℕ} (a b : Fin n → E) : dotL (List.ofFn a) (List.ofFn b) = ∑ s, a s * b s := by
  rw [dotL_eq_sum _ _ (n := n) (by simp), sum_range]
  refine sum_congr rfl fun s _ => ?_
  rw [pt_lt (by simp), pt_lt (by simp), List.getElem_ofFn, List.getElem_ofFn]

theorem dotL_eq_sum_fin (a b : List E) {n : ℕ} (h : min a.length b.length ≤ n) :
    dotL a b = ∑ s : Fin n, pt a s * pt b s := by
  rw [dotL_eq_sum _ _ h, sum_range]

theorem sum_take_succ {A : Type} (f : A → E) (l : List A) {i : ℕ} (h : i < l.length) :
    ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append, List.sum_append]
  simp

def padded (row : List E) (n : ℕ) : List E := row.take n ++ List.replicate (n - row.length) 0

@[simp] theorem padded_length (row : List E) (n : ℕ) : (padded row n).length = n := by
  simp only [padded, List.length_append, List.length_take, List.length_replicate]
  omega

theorem pt_padded (row : List E) {n j : ℕ} (h : j < n) : pt (padded row n) j = pt row j := by
  by_cases hj : j < row.length
  · rw [pt_lt (by simpa using h), pt_lt hj]
    simp only [padded]
    rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [pt_lt (by simpa using h), pt_ge (not_lt.1 hj)]
    simp only [padded]
    rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

def halveTo (row : List E) (half : ℕ) (keep take : E) (j : ℕ) : List E :=
  (List.range row.length).map fun i =>
    if i < j then keep * pt row i + take * pt row (i + half) else pt row i

@[simp] theorem halveTo_length (row : List E) (half : ℕ) (keep take : E) (j : ℕ) :
    (halveTo row half keep take j).length = row.length := by simp [halveTo]

theorem pt_halveTo (row : List E) (half : ℕ) (keep take : E) (j : ℕ) {i : ℕ} (h : i < row.length) :
    pt (halveTo row half keep take j) i =
      if i < j then keep * pt row i + take * pt row (i + half) else pt row i := by
  rw [pt_lt (by simpa using h)]
  simp [halveTo]

theorem pt_halveTo_ge (row : List E) (half : ℕ) (keep take : E) {j i : ℕ} (h : j ≤ i) :
    pt (halveTo row half keep take j) i = pt row i := by
  by_cases hi : i < row.length
  · rw [pt_halveTo _ _ _ _ _ hi, if_neg (not_lt.2 h)]
  · rw [pt_ge (by simpa using hi), pt_ge (not_lt.1 hi)]

theorem halveTo_zero (row : List E) (half : ℕ) (keep take : E) : halveTo row half keep take 0 = row := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [← pt_lt h1, ← pt_lt h2, pt_halveTo_ge _ _ _ _ (Nat.zero_le i)]

theorem halveTo_succ (row : List E) (half : ℕ) (keep take : E) (j : ℕ) :
    halveTo row half keep take (j + 1) = (halveTo row half keep take j).set j
      (keep * pt (halveTo row half keep take j) j + take * pt (halveTo row half keep take j) (j + half)) := by
  rw [pt_halveTo_ge _ _ _ _ le_rfl, pt_halveTo_ge _ _ _ _ (Nat.le_add_right j half)]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < row.length := by simpa using h1
  rw [List.getElem_set, ← pt_lt h1, ← pt_lt, pt_halveTo _ _ _ _ _ hi, pt_halveTo _ _ _ _ _ hi]
  by_cases h : j = i
  · subst h
    simp
  · rw [if_neg h]
    have : i < j + 1 ↔ i < j := by omega
    simp only [this]

def foldTo (r β : List E) (x : E) (row : List E) : ℕ → List E
  | 0 => padded row (2 ^ r.length)
  | i + 1 => halveTo (foldTo r β x row i) (2 ^ (r.length - (i + 1))) (1 + pt r i) (pt r i + pt β i * x)
      (2 ^ (r.length - (i + 1)))

@[simp] theorem foldTo_length (r β : List E) (x : E) (row : List E) :
    ∀ i, (foldTo r β x row i).length = 2 ^ r.length
  | 0 => padded_length _ _
  | i + 1 => by rw [foldTo, halveTo_length, foldTo_length r β x row i]

theorem half_step {k i : ℕ} (h : i < k) : 2 ^ (k - i) / 2 = 2 ^ (k - (i + 1)) := by
  rw [show k - i = k - (i + 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]

def foldOf (r β : List E) (x : E) (row : List E) : E := pt (foldTo r β x row r.length) 0

def pairsOf (r β : List E) : List (E × E) := (r.zip β).reverse

omit [Field E] in
theorem pairsOf_push {r β : List E} (h : r.length = β.length) (a b : E) :
    pairsOf (r ++ [a]) (β ++ [b]) = (a, b) :: pairsOf r β := by
  simp [pairsOf, List.zip_append h]

theorem pairsOf_getD {r β : List E} (h : r.length = β.length) {b : ℕ} (hb : b < r.length) :
    (pairsOf r β).getD b 0 = (pt r (r.length - (b + 1)), pt β (r.length - (b + 1))) := by
  rw [List.getD_eq_getElem _ _ (by simp [pairsOf]; omega), pt_lt (by omega), pt_lt (by omega)]
  simp only [pairsOf, List.getElem_reverse, List.getElem_zip, List.length_zip, ← h, min_self]
  congr 2 <;> omega

theorem cj_pairsOf {r β : List E} (h : r.length = β.length) (x : E) (j : ℕ) :
    cj r.length (pairsOf r β) x j =
      pick r.length (fun b => pt r (r.length - (b + 1)) + pt β (r.length - (b + 1)) * x)
        (fun b => 1 + pt r (r.length - (b + 1))) j :=
  prod_congr rfl fun b hb => by rw [pairsOf_getD h (mem_range.1 hb)]

theorem foldOf_eq {r β : List E} (h : r.length = β.length) (x : E) (row : List E) :
    foldOf r β x row = ∑ j ∈ range (2 ^ r.length), cj r.length (pairsOf r β) x j * pt row j := by
  set hi := fun b => pt r (r.length - (b + 1)) + pt β (r.length - (b + 1)) * x with hhi
  set lo := fun b => 1 + pt r (r.length - (b + 1)) with hlo
  have key : ∀ i ≤ r.length, ∑ j ∈ range (2 ^ (r.length - i)), pick (r.length - i) hi lo j *
      pt (foldTo r β x row i) j = ∑ j ∈ range (2 ^ r.length), pick r.length hi lo j * pt row j := by
    intro i
    induction i with
    | zero => exact fun _ => sum_congr rfl fun j hj => by rw [foldTo, pt_padded _ (mem_range.1 hj)]; rfl
    | succ i ih =>
      intro hle
      rw [← ih (by omega), show r.length - i = r.length - (i + 1) + 1 by omega, foldTo]
      have e : r.length - (r.length - (i + 1) + 1) = i := by omega
      have hm : 2 ^ (r.length - (i + 1)) ≤ 2 ^ r.length := Nat.pow_le_pow_right (by norm_num) (by omega)
      have eh : hi (r.length - (i + 1)) = pt r i + pt β i * x := by simp only [hhi, e]
      have el : lo (r.length - (i + 1)) = 1 + pt r i := by simp only [hlo, e]
      generalize r.length - (i + 1) = m at hm eh el ⊢
      rw [pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [pt_halveTo _ _ _ _ _ (by rw [foldTo_length]; omega), if_pos hj, pick_low _ _ _ hj,
        pick_high _ _ _ hj, eh, el, Nat.add_comm (2 ^ m) j]
      ring
  have := key r.length le_rfl
  simp only [cj_pairsOf h]
  rw [← this, foldOf]
  simp [pick]

def firstWeightTo (r : List E) (i : ℕ) : E := ∏ j ∈ range i, (1 + pt r j)

theorem firstWeightTo_zero (r : List E) : firstWeightTo r 0 = 1 := rfl

theorem firstWeightTo_succ (r : List E) (i : ℕ) :
    firstWeightTo r (i + 1) = firstWeightTo r i * (1 + pt r i) := prod_range_succ _ _

theorem firstWeight_eq {r β : List E} (h : r.length = β.length) (x : E) :
    firstWeightTo r r.length = cj r.length (pairsOf r β) x 0 := by
  rw [cj_pairsOf h, pick, firstWeightTo, ← prod_range_reflect]
  exact prod_congr rfl fun b _ => by simp [Nat.sub_sub, Nat.add_comm]

variable [Algebra K E]

def queryValue (r β o : List E) (f : List K) (row : List E) : E :=
  foldOf r β (algebraMap K E (pt f 0)) row + overL o f

theorem queryValue_eq {r β o : List E} {k n : ℕ} (hr : r.length = k) (hβ : β.length = k) (ho : o.length = k)
    (hk : k ≤ 2 ^ (n + 1)) (z : K) (row : List E) :
    queryValue r β o (sbList z (n + 1)) row = above n k (pt o) (algebraMap K E z) +
      ∑ j ∈ range (2 ^ k), cj k (pairsOf r β) (algebraMap K E z) j * pt row j := by
  rw [queryValue, foldOf_eq (hr.trans hβ.symm), overL_eq_above _ _ (ho ▸ hk), pt_sbList _ (Nat.succ_pos n),
    hr, ho, add_comm]
  rfl

def firstTerm (r β table o : List E) (f : List K) (rest : List E) : E :=
  encoded table f + overL o f + foldOf r β (algebraMap K E (pt f 0)) (0 :: rest)

theorem firstTerm_eq {r β table o : List E} {k n : ℕ} (hr : r.length = k) (hβ : β.length = k)
    (ho : o.length = k) (hk : k ≤ 2 ^ (n + 1)) (ht : table.length = 2 ^ n) (z : K) (a : E) (rest : List E) :
    firstTerm r β table o (sbList z (n + 1)) rest * (firstWeightTo r r.length)⁻¹ =
      (enc n (pt table) (algebraMap K E z) + above n k (pt o) (algebraMap K E z) +
        ∑ j ∈ Ico 1 (2 ^ k), cj k (pairsOf r β) (algebraMap K E z) j * pt (a :: rest) j) /
          cj k (pairsOf r β) (algebraMap K E z) 0 := by
  rw [firstTerm, foldOf_eq (hr.trans hβ.symm), overL_eq_above _ _ (ho ▸ hk), encoded_eq_enc _ _ ht,
    pt_sbList _ (Nat.succ_pos n), firstWeight_eq (hr.trans hβ.symm) (algebraMap K E z), hr, ho, div_eq_mul_inv,
    range_eq_Ico, sum_eq_sum_Ico_succ_bot (by positivity), pt_cons_zero, mul_zero, zero_add]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (mem_Ico.1 hj).1; omega⟩
  rfl

def weightTo (g : E) (s p : List E) (i : ℕ) : E := g * ∏ b ∈ range i, (1 + pt p b + pt p b * pt s b)

omit [Algebra K E] in
theorem weightTo_zero (g : E) (s p : List E) : weightTo g s p 0 = g := by simp [weightTo]

omit [Algebra K E] in
theorem weightTo_succ (g : E) (s p : List E) (i : ℕ) :
    weightTo g s p (i + 1) = weightTo g s p i * (1 + pt p i + pt p i * pt s i) := by
  rw [weightTo, weightTo, prod_range_succ, mul_assoc]

theorem weightTo_succ_map (g : E) (x : List K) (p : List E) (i : ℕ) :
    weightTo g (x.map (algebraMap K E)) p (i + 1) = weightTo g (x.map (algebraMap K E)) p i *
      (1 + pt p i + pt p i * algebraMap K E (pt x i)) := by
  rw [weightTo_succ, pt_map]

def sampleWeight (g : E) (s p : List E) : E := weightTo g s p p.length
def queryWeight (g : E) (x : List K) (p : List E) : E := weightTo g (x.map (algebraMap K E)) p p.length

def term (p : ℕ → E) (e : ℕ × E × E) : E := e.2.1 * ∏ b ∈ range e.1, (1 + p b + p b * sb e.2.2 b)

omit [Algebra K E] in
theorem pt_take (p : List E) {n b : ℕ} (h : b < n) : pt (p.take n) b = pt p b := by
  simp [pt, List.getD_eq_getElem?_getD, h]

omit [Algebra K E] in
theorem sampleWeight_eq (g z : E) {p : List E} {n : ℕ} (h : n ≤ p.length) :
    sampleWeight g (sbList z (n + 1)) (p.take n) = term (pt p) (n, g, z) := by
  rw [sampleWeight, weightTo, term, List.length_take, min_eq_left h]
  congr 1
  refine prod_congr rfl fun b hb => ?_
  have hb := mem_range.1 hb
  rw [pt_take _ hb, pt_sbList _ (by omega)]

theorem queryWeight_eq (g : E) (z : K) {p : List E} {n : ℕ} (h : n ≤ p.length) :
    queryWeight g (sbList z (n + 1)) (p.take n) = term (pt p) (n, g, algebraMap K E z) := by
  rw [queryWeight, map_sbList]
  exact sampleWeight_eq g _ h

structure Batch (K E : Type) where
  n : ℕ
  samples : List (E × List E)
  queries : List (E × List K)

def Batch.weight (b : Batch K E) (p : List E) : E :=
  (b.samples.map fun e => sampleWeight e.1 e.2 (p.take b.n)).sum +
    (b.queries.map fun e => queryWeight e.1 e.2 (p.take b.n)).sum

def batchOf (n : ℕ) (mer : List (E × E × E)) (qs : List (E × K)) : Batch K E :=
  ⟨n, mer.map fun e => (e.1, sbList e.2.1 (n + 1)), qs.map fun e => (e.1, sbList e.2 (n + 1))⟩

def outOf (n : ℕ) (mer : List (E × E × E)) (qs : List (E × K)) : List (ℕ × E × E) :=
  (mer.map fun e => (n, e.1, e.2.1)) ++ qs.map fun e => (n, e.1, algebraMap K E e.2)

theorem batchOf_weight {n : ℕ} (mer : List (E × E × E)) (qs : List (E × K)) {p : List E} (h : n ≤ p.length) :
    (batchOf n mer qs).weight p = ((outOf n mer qs).map (term (pt p))).sum := by
  simp only [Batch.weight, batchOf, outOf, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    sampleWeight_eq _ _ h, queryWeight_eq _ _ h]

def Weighs (N : ℕ) (bs : List (Batch K E)) (out : List (ℕ × E × E)) : Prop :=
  (∀ b ∈ bs, b.n ≤ N ∧ (∀ e ∈ b.samples, b.n ≤ e.2.length) ∧ ∀ e ∈ b.queries, b.n ≤ e.2.length) ∧
    ∀ p : List E, N ≤ p.length → (bs.map fun b => b.weight p).sum = (out.map (term (pt p))).sum

theorem weighs_nil (N : ℕ) : Weighs (K := K) (E := E) N [] [] := ⟨by simp, fun _ _ => rfl⟩

theorem Weighs.push {N n : ℕ} {bs : List (Batch K E)} {out : List (ℕ × E × E)} (h : Weighs N bs out)
    (hn : n ≤ N) (mer : List (E × E × E)) (qs : List (E × K)) :
    Weighs N (bs ++ [batchOf n mer qs]) (out ++ outOf n mer qs) := by
  refine ⟨fun b hb => ?_, fun p hp => ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact h.1 b hb
    · obtain rfl := List.mem_singleton.1 hb
      refine ⟨hn, fun e he => ?_, fun e he => ?_⟩ <;>
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 he <;> simp [batchOf]
  · simp only [List.map_append, List.sum_append, h.2 p hp, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, batchOf_weight _ _ (hn.trans hp)]

theorem outOf_ofFn (n : ℕ) (out : List (ℕ × E × E)) (mer : List (E × E × E)) {t : ℕ} (c : Fin t → E)
    (z : Fin t → K) : out ++ outOf n mer (List.ofFn fun h => (c h, z h)) =
      (out ++ mer.map fun e => (n, e.1, e.2.1)) ++ List.ofFn fun h => (n, c h, algebraMap K E (z h)) := by
  simp [outOf, List.map_ofFn, Function.comp_def]

theorem outOf_nil (n : ℕ) (mer : List (E × E × E)) :
    outOf (K := K) n mer [] = mer.map fun e => (n, e.1, e.2.1) := by simp [outOf]

def found (om0 : E) (bs : List (Batch K E)) (p table : List E) (n : ℕ) : E :=
  (om0 + (bs.map fun b => b.weight p).sum) * dotL (eqTab 1 (p.take n).length (pt (p.take n))) table

theorem found_eq {N n : ℕ} {bs : List (Batch K E)} {out : List (ℕ × E × E)} (h : Weighs N bs out)
    (om0 : (ℕ → E) → E) {p : List E} (hp : N ≤ p.length) (hn : n ≤ p.length) (table : List E) :
    found (om0 (pt p)) bs p table n =
      (om0 (fun b => p.getD b 0) + (out.map fun e => e.2.1 * ∏ b ∈ range e.1,
        (1 + p.getD b 0 + p.getD b 0 * sb e.2.2 b)).sum) *
          ∑ j ∈ range (2 ^ n), eqv n (fun b => p.getD b 0) j * pt table j := by
  rw [found, h.2 p hp, List.length_take, min_eq_left hn,
    dotL_eq_sum _ _ (n := 2 ^ n) (by rw [length_eqTab]; exact min_le_left _ _)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [pt_eqTab _ _ (mem_range.1 hj), one_mul, eqv_congr (fun b hb => pt_take p hb)]
  rfl

end Refine.Aggregate.Math.Opening
