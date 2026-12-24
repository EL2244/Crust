import Refine.Aggregate.Proof.Field.MathEq

open Finset Aggregate.Iop Refine.Aggregate.Math.Field

namespace Refine.Aggregate.Math.Opening

section Pick
variable {R : Type} [CommRing R]

def pick (n : ℕ) (hi lo : ℕ → R) (j : ℕ) : R := ∏ b ∈ range n, if j.testBit b then hi b else lo b

theorem pick_congr {n : ℕ} {hi lo hi' lo' : ℕ → R} (h : ∀ b < n, hi b = hi' b)
    (l : ∀ b < n, lo b = lo' b) (j : ℕ) : pick n hi lo j = pick n hi' lo' j :=
  prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb), l b (mem_range.1 hb)]

theorem pick_split (a n : ℕ) (hi lo : ℕ → R) (q : ℕ) {i : ℕ} (h : i < 2 ^ a) :
    pick (a + n) hi lo (q * 2 ^ a + i) =
      pick a hi lo i * pick n (fun b => hi (a + b)) (fun b => lo (a + b)) q := by
  unfold pick
  rw [prod_range_add, Nat.mul_comm q]
  congr 1
  · refine prod_congr rfl fun b hb => ?_
    rw [Nat.testBit_two_pow_mul_add _ h, if_pos (mem_range.1 hb)]
  · refine prod_congr rfl fun b _ => ?_
    rw [Nat.testBit_two_pow_mul_add _ h, if_neg (show ¬ a + b < a by omega), Nat.add_sub_cancel_left]

theorem pick_low (n : ℕ) (hi lo : ℕ → R) {j : ℕ} (h : j < 2 ^ n) :
    pick (n + 1) hi lo j = pick n hi lo j * lo n := by
  have := pick_split n 1 hi lo 0 h
  simpa [pick] using this

theorem pick_high (n : ℕ) (hi lo : ℕ → R) {j : ℕ} (h : j < 2 ^ n) :
    pick (n + 1) hi lo (2 ^ n + j) = pick n hi lo j * hi n := by
  have := pick_split n 1 hi lo 1 h
  simpa [pick] using this

theorem pick_one_le {n m : ℕ} (hi : ℕ → R) {j : ℕ} (h : j < 2 ^ n) (hm : n ≤ m) :
    pick m hi (fun _ => 1) j = pick n hi (fun _ => 1) j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have := pick_split n d hi (fun _ => 1) 0 h
  simpa [pick] using this

end Pick

section Dot
variable {K E : Type} [Field K] [Field E]

theorem pt_ge {l : List E} {k : ℕ} (h : l.length ≤ k) : pt l k = 0 := by
  simp [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem dotL_eq_sum (a b : List E) {n : ℕ} (h : min a.length b.length ≤ n) :
    dotL a b = ∑ i ∈ range n, pt a i * pt b i := by
  rw [dotL_eq, dotN]
  refine sum_subset (range_subset_range.2 h) fun i _ hi => ?_
  rw [mem_range, not_lt, min_le_iff] at hi
  rcases hi with hi | hi <;> rw [pt_ge hi] <;> simp

theorem pt_map (f : K →+* E) (k : List K) (i : ℕ) : pt (k.map f) i = f (pt k i) := by
  simp only [pt]
  rw [← map_zero f, List.getD_map]

variable [Algebra K E]

def dotK (a : List E) (k : List K) : E := dotL a (k.map (algebraMap K E))

theorem dotK_eq_sum (a : List E) (k : List K) {n : ℕ} (h : min a.length k.length ≤ n) :
    dotK a k = ∑ i ∈ range n, pt a i * algebraMap K E (pt k i) := by
  rw [dotK, dotL_eq_sum _ _ (by simpa using h)]
  simp only [pt_map]

end Dot

section Factors
variable {K E : Type} [Field K] [Field E]

def sbList (z : E) (i : ℕ) : List E := (List.range i).map (sb z)

theorem sbList_zero (z : E) : sbList z 0 = [] := rfl

theorem sbList_succ (z : E) (i : ℕ) : sbList z (i + 1) = sbList z i ++ [sb z i] := by
  simp [sbList, List.range_succ]

theorem sb_succ (z : E) (i : ℕ) : sb z (i + 1) = sb z i ^ 2 + sb z i := rfl

theorem sb_succ_mul (z : E) (i : ℕ) : sb z (i + 1) = sb z i + sb z i * sb z i := by
  rw [sb_succ]; ring

@[simp] theorem sbList_length (z : E) (i : ℕ) : (sbList z i).length = i := by simp [sbList]

theorem pt_sbList (z : E) {i b : ℕ} (h : b < i) : pt (sbList z i) b = sb z b := by
  simp [pt, sbList, List.getD_eq_getElem?_getD, h]

theorem map_sb (f : K →+* E) (z : K) (b : ℕ) : f (sb z b) = sb (f z) b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [sb, ih]

theorem map_sbList (f : K →+* E) (z : K) (i : ℕ) : (sbList z i).map f = sbList (f z) i := by
  simp [sbList, map_sb]

theorem bas_eq_pick (z : E) {n j : ℕ} (h : j < 2 ^ n) : bas z j = pick n (sb z) (fun _ => 1) j := by
  have hs : j.bitIndices.toFinset = (range n).filter fun b => j.testBit b = true := by
    ext b
    simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
    refine ⟨fun hb => ⟨?_, hb⟩, fun hb => hb.2⟩
    by_contra hn
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hn)))] at hb
    exact Bool.false_ne_true hb
  rw [bas, ← List.prod_toFinset _ Nat.bitIndices_nodup, hs, prod_filter, pick]

theorem map_bas (f : K →+* E) (z : K) (j : ℕ) : f (bas z j) = bas (f z) j := by
  simp only [bas, map_list_prod, List.map_map]
  congr 2
  funext b
  exact map_sb f z b

end Factors

theorem pow_lt_iff_lt_clog (len b : ℕ) : 2 ^ b < len ↔ b < Nat.clog 2 len :=
  (Nat.lt_clog_iff_pow_lt (by norm_num)).symm

theorem le_pow_clog_two (len : ℕ) : len ≤ 2 ^ Nat.clog 2 len := Nat.le_pow_clog (by norm_num) len

theorem clog_le_of_le_pow {len n : ℕ} (h : len ≤ 2 ^ n) : Nat.clog 2 len ≤ n := by
  by_contra hn
  exact absurd ((pow_lt_iff_lt_clog len n).2 (not_le.1 hn)) (not_lt.2 h)

theorem eq_clog {len b : ℕ} (hb : b ≤ Nat.clog 2 len) (h : ¬ 2 ^ b < len) : b = Nat.clog 2 len :=
  le_antisymm hb (clog_le_of_le_pow (not_lt.1 h))

section Doubling
variable {R : Type} [Field R]

def doubling (t : List R) (u : R) (i : ℕ) : List R := t ++ (t.take i).map (· * u)

theorem doubling_zero (t : List R) (u : R) : doubling t u 0 = t := by simp [doubling]

theorem doubling_length (t : List R) (u : R) {i : ℕ} (h : i ≤ t.length) :
    (doubling t u i).length = t.length + i := by simp [doubling, h]

theorem pt_doubling (t : List R) (u : R) (i : ℕ) {j : ℕ} (h : j < t.length) :
    pt (doubling t u i) j = pt t j := List.getD_append _ _ _ _ h

theorem doubling_succ (t : List R) (u : R) {i : ℕ} (h : i < t.length) :
    doubling t u (i + 1) = doubling t u i ++ [pt t i * u] := by
  rw [doubling, doubling, List.take_add_one, List.getElem?_eq_getElem h, pt_lt h, List.map_append,
    List.append_assoc]
  rfl

def tensorL (c : R) (p : List R) : ℕ → List R
  | 0 => [c]
  | b + 1 => doubling (tensorL c p b) (pt p b) (tensorL c p b).length

@[simp] theorem tensorL_length (c : R) (p : List R) (b : ℕ) : (tensorL c p b).length = 2 ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [tensorL, doubling_length _ _ le_rfl, ih]; ring

theorem pt_tensorL (c : R) (p : List R) {b i : ℕ} (h : i < 2 ^ b) :
    pt (tensorL c p b) i = c * pick b (pt p) (fun _ => 1) i := by
  induction b generalizing i with
  | zero =>
    obtain rfl : i = 0 := by simpa using h
    simp [tensorL, pick, pt]
  | succ b ih =>
    rw [tensorL]
    by_cases hi : i < 2 ^ b
    · rw [pt_doubling _ _ _ (by simpa using hi), ih hi, pick_low _ _ _ hi, mul_one]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
      have hj : j < 2 ^ b := by rw [pow_succ] at h; omega
      rw [pick_high _ _ _ hj, ← mul_assoc, ← ih hj, doubling, pt, List.getD_append_right _ _ _ _ (by simp),
        List.take_length]
      simp [pt, List.getD_eq_getElem?_getD, hj]

theorem tensorL_sbList (c z : R) {m b i : ℕ} (hb : b ≤ m) (h : i < 2 ^ b) :
    pt (tensorL c (sbList z m) b) i = c * bas z i := by
  rw [pt_tensorL _ _ h, bas_eq_pick z h,
    pick_congr (fun j hj => pt_sbList z (lt_of_lt_of_le hj hb)) (fun _ _ => rfl)]

def tensor (p : List R) (bits : ℕ) : List R := tensorL 1 p (min bits p.length)

end Doubling

section Encoded
variable {K E : Type} [Field K] [Field E] [Algebra K E]

def lowBits (len : ℕ) : ℕ := min (Nat.clog 2 len) 4
def blocks (len : ℕ) : ℕ := (len + 2 ^ lowBits len - 1) / 2 ^ lowBits len

def block (a : List E) (low q : ℕ) : List E :=
  (a.drop (q * 2 ^ low)).take (min a.length (q * 2 ^ low + 2 ^ low) - q * 2 ^ low)

def near (len : ℕ) (f : List K) : List K := tensor f (lowBits len)
def far (len : ℕ) (f : List K) : List K := tensor (f.drop (lowBits len)) (Nat.clog 2 (blocks len))

def encodedTo (a : List E) (f : List K) (q : ℕ) : E :=
  ∑ i ∈ range q, dotK (block a (lowBits a.length) i) (near a.length f) * algebraMap K E (pt (far a.length f) i)

theorem encodedTo_succ (a : List E) (f : List K) (q : ℕ) : encodedTo a f (q + 1) = encodedTo a f q +
    dotK (block a (lowBits a.length) q) (near a.length f) * algebraMap K E (pt (far a.length f) q) :=
  sum_range_succ _ _

def encoded (a : List E) (f : List K) : E := encodedTo a f (min (blocks a.length) (far a.length f).length)

theorem lowBits_le (len : ℕ) : lowBits len ≤ Nat.clog 2 len ∧ lowBits len ≤ 4 :=
  ⟨min_le_left _ _, min_le_right _ _⟩

theorem lt_blocks_iff (len q : ℕ) : q < blocks len ↔ q * 2 ^ lowBits len < len := by
  have h : 0 < 2 ^ lowBits len := by positivity
  rw [blocks, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le h, Nat.add_mul]
  omega

theorem blocks_le (len : ℕ) : blocks len ≤ len := by
  by_contra h
  have := (lt_blocks_iff len len).1 (not_le.1 h)
  have h2 : len * 1 ≤ len * 2 ^ lowBits len := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  omega

theorem le_blocks_mul (len : ℕ) : len ≤ blocks len * 2 ^ lowBits len :=
  not_lt.1 fun h => lt_irrefl _ ((lt_blocks_iff len _).2 h)

theorem clog_blocks_le (len : ℕ) : lowBits len + Nat.clog 2 (blocks len) ≤ Nat.clog 2 len := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (lowBits_le len).1
  have : blocks len ≤ 2 ^ d := by
    by_contra h
    have h1 := (lt_blocks_iff len _).1 (not_le.1 h)
    have h2 := le_pow_clog_two len
    rw [hd, pow_add, Nat.mul_comm] at h2
    omega
  have := clog_le_of_le_pow this
  omega

theorem pt_block (a : List E) (low q : ℕ) {i : ℕ} (h : i < 2 ^ low) :
    pt (block a low q) i = pt a (q * 2 ^ low + i) := by
  simp only [pt, block, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]

theorem sum_blocks (F : ℕ → E) (s : ℕ) : ∀ n : ℕ,
    ∑ q ∈ range n, ∑ i ∈ range s, F (q * s + i) = ∑ j ∈ range (n * s), F j
  | 0 => by simp
  | n + 1 => by rw [sum_range_succ, sum_blocks F s n, Nat.succ_mul, sum_range_add]

theorem encoded_eq_pick (a : List E) (f : List K) (h : Nat.clog 2 a.length ≤ f.length) :
    encoded a f = ∑ j ∈ range a.length,
      pt a j * algebraMap K E (pick (Nat.clog 2 a.length) (pt f) (fun _ => 1) j) := by
  have hl := (lowBits_le a.length).1
  have hb := clog_blocks_le a.length
  have hn : near a.length f = tensorL 1 f (lowBits a.length) := by
    rw [near, tensor, min_eq_left (by omega)]
  have hf : far a.length f = tensorL 1 (f.drop (lowBits a.length)) (Nat.clog 2 (blocks a.length)) := by
    rw [far, tensor, min_eq_left (by rw [List.length_drop]; omega)]
  have hc := le_pow_clog_two (blocks a.length)
  rw [encoded, encodedTo, hn, hf, tensorL_length, min_eq_left hc]
  set low := lowBits a.length
  set d := Nat.clog 2 (blocks a.length)
  have step : ∀ q ∈ range (blocks a.length), dotK (block a low q) (tensorL 1 f low) *
      algebraMap K E (pt (tensorL 1 (f.drop low) d) q) = ∑ i ∈ range (2 ^ low),
        pt a (q * 2 ^ low + i) * algebraMap K E (pick (low + d) (pt f) (fun _ => 1) (q * 2 ^ low + i)) := by
    intro q hq
    rw [dotK_eq_sum _ _ (n := 2 ^ low) (by simp), sum_mul,
      pt_tensorL _ _ (lt_of_lt_of_le (mem_range.1 hq) hc)]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have hd : pt (f.drop low) = fun b => pt f (low + b) := by
      funext b
      simp [pt, List.getD_eq_getElem?_getD]
    rw [pt_block _ _ _ hi, pt_tensorL _ _ hi, pick_split _ _ _ _ _ hi, hd, map_mul, map_mul, map_mul, map_one]
    ring
  rw [sum_congr rfl step,
    sum_blocks (fun j => pt a j * algebraMap K E (pick (low + d) (pt f) (fun _ => 1) j))]
  symm
  have hle : a.length ≤ blocks a.length * 2 ^ low := le_blocks_mul a.length
  refine (sum_congr rfl fun j hj => ?_).trans
    (sum_subset (range_subset_range.2 hle) fun j _ hj => ?_)
  · have hj : j < 2 ^ (low + d) := by
      have h1 := mem_range.1 hj
      have h2 : blocks a.length * 2 ^ low ≤ 2 ^ d * 2 ^ low := Nat.mul_le_mul_right _ hc
      rw [pow_add, Nat.mul_comm]
      omega
    rw [pick_one_le _ hj hb]
  · rw [pt_ge (not_lt.1 fun h => hj (mem_range.2 h)), zero_mul]

theorem encoded_sbList (a : List E) (z : K) {m : ℕ} (h : Nat.clog 2 a.length ≤ m) :
    encoded a (sbList z m) = ∑ j ∈ range a.length, pt a j * bas (algebraMap K E z) j := by
  rw [encoded_eq_pick _ _ (by simpa using h)]
  refine sum_congr rfl fun j hj => ?_
  rw [← map_bas, bas_eq_pick z (lt_of_lt_of_le (mem_range.1 hj) (le_pow_clog_two _)),
    pick_congr (fun b hb => pt_sbList z (lt_of_lt_of_le hb h)) (fun _ _ => rfl)]

theorem encoded_eq_enc (a : List E) (z : K) {n : ℕ} (h : a.length = 2 ^ n) :
    encoded a (sbList z (n + 1)) = enc n (pt a) (algebraMap K E z) := by
  rw [encoded_sbList _ _ (by rw [h, Nat.clog_pow _ _ (by norm_num)]; omega), h, enc]

def overL (o : List E) (f : List K) : E := encoded o f * algebraMap K E (pt f (f.length - 1))

theorem overL_eq_above (o : List E) (z : K) {n : ℕ} (h : o.length ≤ 2 ^ (n + 1)) :
    overL o (sbList z (n + 1)) = above n o.length (pt o) (algebraMap K E z) := by
  rw [overL, encoded_sbList _ _ (clog_le_of_le_pow h), sbList_length, Nat.add_sub_cancel,
    pt_sbList _ (Nat.lt_succ_self n), map_sb, above, mul_comm]

def overAt (o s : List E) : E :=
  dotL o (tensorL (pt s (s.length - 1)) s (min (Nat.clog 2 o.length) s.length))

theorem overAt_eq_above (o : List E) (z : E) {n : ℕ} (h : o.length ≤ 2 ^ (n + 1)) :
    overAt o (sbList z (n + 1)) = above n o.length (pt o) z := by
  have hc := clog_le_of_le_pow h
  rw [overAt, sbList_length, min_eq_left hc, Nat.add_sub_cancel, pt_sbList _ (Nat.lt_succ_self n),
    dotL_eq_sum _ _ (min_le_left _ _), above, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [tensorL_sbList _ _ hc (lt_of_lt_of_le (mem_range.1 hj) (le_pow_clog_two _))]
  ring

end Encoded

end Refine.Aggregate.Math.Opening
