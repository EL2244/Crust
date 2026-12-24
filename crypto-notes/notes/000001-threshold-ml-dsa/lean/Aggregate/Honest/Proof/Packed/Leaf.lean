import Aggregate.Honest.Proof.Packed.Values
import Aggregate.Honest.Proof.RegTree

/-! # The words of a leaf -/

namespace Aggregate.Honest.Packed
open Finset Aggregate.Honest.Reg

/-- The count of columns before the powers, the count of powers, and their exponents. -/
structure Kind where
  (first count : ℕ)
  ex : ℕ → ℕ

variable (K : Kind) (R : Rows) (n h : ℕ)

/-- The column that value v reads. -/
def Kind.col (v : ℕ) : ℕ := if v < K.first then 148 + v else v - K.first - K.count
/-- Value v of leaf i in half h, and the first m words, as the programs compute them. -/
def value (i v : ℕ) : ℕ :=
  let z := point h i
  if K.first ≤ v ∧ v < K.first + K.count then power (prime h) 24 1 z (K.ex (v - K.first)) % prime h else
    total (fun k => ((columns R n h (power (prime h) 24 1 z 64)).getD (K.col v) #[]).getD k 0 * (powers (prime h) z 64 1 #[]).getD k 0) 64 0 % prime h
@[inherit_doc value]
def leaf (i m : ℕ) : List UInt64 := (List.range m).map fun w => (value K R n h i (2 * w) + 2 ^ 32 * value K R n h i (2 * w + 1)).toUInt64

/-- The coefficient of z^k in value v, where y is z^64. -/
noncomputable def coef (y : ZMod (prime h)) (k v : ℕ) : ZMod (prime h) :=
  if K.first ≤ v ∧ v < K.first + K.count then (if K.ex (v - K.first) % 64 = k then y ^ (K.ex (v - K.first) / 64) else 0) else
    (∑ s ∈ range (256 - n), y ^ (n + s)) * R.at h n (K.col v / 4) (64 * (K.col v % 4) + k) +
      ∑ s ∈ range n, y ^ s * R.at h s (K.col v / 4) (64 * (K.col v % 4) + k)

variable {K R n h}
theorem value_cast (hn : n ≤ 256) (i : ℕ) {v : ℕ} (hc : K.col v < 292) (he : ∀ j < K.count, K.ex j < 2 ^ 24) :
    (value K R n h i v : ZMod (prime h)) = ∑ k ∈ range 64, coef K R n h ((point h i : ℕ) ^ 64) k v * (point h i : ℕ) ^ k := by
  simp only [value, coef]
  split_ifs with a
  · rw [ZMod.natCast_mod, power_eq _ _ _ _ _ (he _ (by omega)), sum_eq_single (K.ex (v - K.first) % 64)
      (fun k _ b => by rw [if_neg b.symm, zero_mul]) fun b => absurd (mem_range.2 (Nat.mod_lt _ (by norm_num))) b,
      if_pos rfl, ← pow_mul, ← pow_add, Nat.div_add_mod]
    simp
  · rw [ZMod.natCast_mod, total_eq, zero_add, Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    have hy : ((power (prime h) 24 1 (point h i) 64 : ℕ) : ZMod (prime h)) = (point h i : ℕ) ^ 64 := by
      rw [power_eq _ _ _ _ _ (by norm_num)]; simp
    rw [Nat.cast_mul, powers_get _ _ _ hk]
    simp only [columns, mul_eq, Array.getD_eq_getD_getElem? (xs := Array.ofFn _), Array.getElem?_ofFn, hc, hk, dif_pos, Option.getD_some,
      ZMod.natCast_mod, total_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, zero_add]
    refine congrArg (· * _) (congrArg₂ _ (congrArg (· * _) (sum_congr rfl fun s hs => ?_)) (sum_congr rfl fun s hs => ?_)) <;>
      rw [powers_get _ _ _ (by have := mem_range.1 hs; omega), hy]

/-- What lane v of row s holds for coefficient k: ones for the small powers, then the rows of the last offset and of the keys. -/
def entry (K : Kind) (R : Rows) (n h m s k v : ℕ) : ℕ :=
  if 2 * m ≤ v then 0 else if K.first ≤ v ∧ v < K.first + K.count then (if s = 0 ∧ K.ex (v - K.first) = k then 1 else 0) else
    if s = 0 then 0 else R.at h (if s = 1 then n else s - 2) (K.col v / 4) (64 * (K.col v % 4) + k)
/-- The leaf among 64 that number r stands for. -/
def turned (r : ℕ) : ℕ := 16 * (r % 4) + 4 * (r / 4 % 4) + r / 16

/-- The packed data hold the rows, the exponents and the steps between points. -/
structure Fits (K : Kind) (R : Rows) (h : ℕ) (F : Form) (H : Half) : Prop where
  sized : H.Sized
  q : H.q = prime h
  sizes : F.n ≤ 64 ∧ F.first = K.first ∧ F.count = K.count ∧ K.first + K.count ≤ 2 * H.words ∧ H.words ≤ 256 ∧ K.first ≤ 144 ∧
    2 * H.words ≤ K.first + K.count + 292
  high : ∀ j < K.count, if K.ex j < 64 then dig 32 F.high j = 256 else K.ex j % 64 = 0 ∧ dig 32 F.high j = K.ex j / 64 ∧ K.ex j / 64 < 256
  rows : H.rows.length = 64 ∧ ∀ k < 64, (H.rows.getD k []).length = F.n + 2 ∧ ∀ s < F.n + 2, ∀ v,
    dig 64 ((H.rows.getD k []).getD s 0) v = entry K R F.n h H.words s k v ∧ entry K R F.n h H.words s k v < 2 ^ 23
  steps : ∀ r < 64, (dig 32 H.steps r : ZMod (prime h)) ^ 64 = 1 ∧
    ∀ a, (point h (64 * a + turned r) : ZMod (prime h)) = (point h (64 * a) : ℕ) * (dig 32 H.steps r : ℕ)

variable {F : Form} {H : Half} {m t : ℕ}

theorem zip_sum (f : ℕ → ℕ) : ∀ (a r : List ℕ), r.length = a.length →
    (List.zipWith (fun x y => x * f y) a r).sum = ∑ s ∈ range a.length, a.getD s 0 * f (r.getD s 0)
  | [], _, _ => by simp
  | x :: a, y :: r, l => by
    rw [List.zipWith_cons_cons, List.sum_cons, zip_sum f a r (by simpa using l), List.length_cons, sum_range_succ', add_comm]; rfl

theorem columns_spec (g : Fits K R h F H) (hm : Has 128 m fun i => if i < 256 then 18446744073709551615 else 0)
    (ht : Has 128 t fun i => if i < 256 then 2251799813685247 else 0) {z : ℕ} {k : List ℕ → Bool} (hk : columnsK false F H m t z k = true) :
    ∃ c, k c = true ∧ c.length = 64 ∧ ∀ j < 64, ∀ v, dig 64 (c.getD j 0) v < prime h ∧ (2 * H.words ≤ v → dig 64 (c.getD j 0) v = 0) ∧
      (v < 2 * H.words → (dig 64 (c.getD j 0) v : ZMod (prime h)) = coef K R F.n h ((z : ZMod (prime h)) ^ 64) j v) := by
  obtain ⟨sz, hq, ⟨n64, e1, e2, s1, s2, s3, s4⟩, high, ⟨len, rows⟩, -⟩ := g
  have q1 : 1 < prime h := hq ▸ sz.1
  have q2 : prime h < 2 ^ 23 := hq ▸ sz.2.1
  simp only [columnsK, now_eq, keep_eq, hq] at hk
  generalize hy : dig 32 (powersK (prime h) z 65 1) 64 = y at hk
  have y64 : (y : ZMod (prime h)) = z ^ 64 := by simpa [hy] using (powersK_spec q2 z 65 1 q1 64).2
  generalize hP : powersK (prime h) y 256 1 = P at hk
  have p : ∀ i, dig 32 P i < prime h ∧ (dig 32 P i : ZMod (prime h)) = if i < 256 then ((z : ZMod (prime h)) ^ 64) ^ i else 0 := fun i => by
    simpa [hP, y64] using powersK_spec q2 y 256 1 q1 i
  generalize hl : Nat.mod (sumK (dig 32 P) (Nat.sub 256 F.n) F.n) (prime h) = last at hk
  have l1 : last < prime h := hl ▸ Nat.mod_lt _ (by omega)
  have l2 : (last : ZMod (prime h)) = ∑ s ∈ range (256 - F.n), ((z : ZMod (prime h)) ^ 64) ^ (F.n + s) := by
    rw [← hl]
    refine (ZMod.natCast_mod _ _).trans ?_
    rw [sumK_eq, Nat.cast_sum]
    exact sum_congr rfl fun s hs => by rw [(p _).2, if_pos (by have : s < 256 - F.n := mem_range.1 hs; omega)]
  generalize he : sumK _ F.count 0 = e at hk
  have eh : Has 64 e fun v => if K.first ≤ v ∧ v < K.first + K.count then dig 32 P (dig 32 F.high (v - K.first)) else 0 := by
    have one : ∀ v, ∑ j ∈ range F.count, (if v = F.first + (0 + j) then dig 32 P (dig 32 F.high (0 + j)) else 0) =
        if K.first ≤ v ∧ v < K.first + K.count then dig 32 P (dig 32 F.high (v - K.first)) else 0 := fun v => by
      simp only [zero_add, e1, e2]
      split_ifs with a
      · rw [sum_eq_single (v - K.first) (fun j _ b => if_neg (by omega)) fun b => absurd (mem_range.2 (by omega)) b, if_pos (by omega)]
      · exact sum_eq_zero fun j hj => if_neg (by have := mem_range.1 hj; omega)
    rw [← he, sumK_eq]
    refine (has_sum _ (fun j _ => has_one ((p _).1.trans (by omega)) _) fun v => ?_).cast one
    refine (one v).trans_lt ?_
    split_ifs
    · exact (p _).1.trans (by omega)
    · norm_num
  generalize ha : 1 :: last :: (List.range' 0 F.n).map (dig 32 P) = a at hk
  have al : a.length = F.n + 2 := by simp [← ha]
  have ab : ∀ x ∈ a, x < 2 ^ 23 := by
    simp only [← ha, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨by norm_num, l1.trans q2, fun s _ => (p s).1.trans q2⟩
  have mixed : ∀ j < 64, Has 64 (mix a (H.rows.getD j [])) (fun v => ∑ s ∈ range (F.n + 2), a.getD s 0 * entry K R F.n h H.words s j v) ∧
      ∀ v, ∑ s ∈ range (F.n + 2), a.getD s 0 * entry K R F.n h H.words s j v ≤ 66 * 2 ^ 46 := fun j hj => by
    obtain ⟨r1, r2⟩ := rows j hj
    obtain ⟨m1, m2⟩ := mix_has a (H.rows.getD j []) ab (fun y hy v => by
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hy
      rw [← List.getD_eq_getElem _ 0, (r2 s (by omega) v).1]; exact (r2 s (by omega) v).2) (by omega)
    have : ∀ v, (List.zipWith (fun x y => x * dig 64 y v) a (H.rows.getD j [])).sum =
        ∑ s ∈ range (F.n + 2), a.getD s 0 * entry K R F.n h H.words s j v := fun v =>
      (zip_sum (dig 64 · v) a _ (r1.trans al.symm)).trans (by rw [al]; exact sum_congr rfl fun s hs => by rw [(r2 s (mem_range.1 hs) v).1])
    exact ⟨m1.cast this, fun v => (this v).symm.trans_le ((m2 v).trans (Nat.mul_le_mul_right _ (by omega)))⟩
  have zero : ∀ j v, 2 * H.words ≤ v → ∑ s ∈ range (F.n + 2), a.getD s 0 * entry K R F.n h H.words s j v = 0 := fun j v hv =>
    sum_eq_zero fun s _ => by rw [entry, if_pos hv, mul_zero]
  have cast : ∀ j v, v < 2 * H.words → ((∑ s ∈ range (F.n + 2), a.getD s 0 * entry K R F.n h H.words s j v : ℕ) : ZMod (prime h)) =
      if K.first ≤ v ∧ v < K.first + K.count then (if K.ex (v - K.first) = j then 1 else 0) else coef K R F.n h ((z : ZMod (prime h)) ^ 64) j v := by
    intro j v hv
    rw [sum_range_succ', sum_range_succ', ← ha]
    simp only [entry, if_neg (not_le.2 hv), coef, List.getD_cons_succ, List.getD_cons_zero]
    by_cases b : K.first ≤ v ∧ v < K.first + K.count
    · simp [b]
    · simp only [if_neg b, Nat.succ_ne_zero, if_false, if_true, zero_add, mul_zero, add_zero, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, l2,
        Nat.add_eq_right, Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel]
      rw [add_comm]
      refine congrArg _ (sum_congr rfl fun s hs => ?_)
      have : s < F.n := mem_range.1 hs
      rw [List.getD_eq_getElem _ _ (by simpa using this), if_neg (by omega)]
      simp [(p s).2, show s < 256 by omega]
  obtain ⟨r, rs, er⟩ : ∃ r rs, H.rows = r :: rs := by cases hr : H.rows with
    | nil => simp [hr] at len
    | cons r rs => exact ⟨r, rs, rfl⟩
  rw [er] at hk
  replace hk := (each_eq ..).symm.trans hk
  refine ⟨_, hk, by simpa [er] using len, fun j hj v => ?_⟩
  have lt : ∀ x, x % H.q < prime h := fun x => hq ▸ Nat.mod_lt _ (by omega)
  cases j with
  | zero =>
    have m0 := mixed 0 hj
    rw [er, List.getD_cons_zero] at m0
    have pb : ∀ v, (if K.first ≤ v ∧ v < K.first + K.count then dig 32 P (dig 32 F.high (v - K.first)) else 0) < 2 ^ 23 := fun v => by
      split_ifs
      exacts [(p _).1.trans q2, by norm_num]
    have := reduce_low sz hm ht (eh.add m0.1 fun v => by have := pb v; have := m0.2 v; omega) (fun v => by have := pb v; have := m0.2 v; omega)
      (fun v hv => by rw [if_neg (by omega), zero _ _ (by omega)]) v
    rw [List.getD_cons_zero, show dig 64 (reduce H m t 64 (Nat.add e (mix a r))) v = _ from this]
    dsimp only
    refine ⟨lt _, fun hv => by rw [if_neg (by omega), zero _ _ hv]; simp, fun hv => ?_⟩
    rw [hq, ZMod.natCast_mod, Nat.cast_add, cast _ _ hv]
    split_ifs with b c
    · have := high (v - K.first) (by omega)
      rw [if_pos (by omega)] at this
      simp [coef, b, c, this, (p 256).2]
    · have := high (v - K.first) (by omega)
      rw [coef, if_pos b]
      split_ifs at this with d
      · rw [this, (p 256).2, if_neg (by omega), if_neg (by omega)]; simp
      · rw [this.2.1, (p _).2, if_pos this.2.2, if_pos this.1]; simp
    · simp
  | succ j =>
    have m0 := mixed _ hj
    have lj : j < rs.length := by rw [er] at len; simp at len; omega
    rw [er, List.getD_cons_succ, List.getD_eq_getElem _ _ lj] at m0
    have := reduce_low sz hm ht m0.1 (fun v => by have := m0.2 v; omega) (fun v hv => zero _ _ (by omega)) v
    rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using lj), List.getElem_map,
      show dig 64 (reduce H m t 64 (mix a rs[j])) v = _ from this]
    dsimp only
    refine ⟨lt _, fun hv => by rw [zero _ _ hv]; simp, fun hv => ?_⟩
    rw [hq, ZMod.natCast_mod, cast _ _ hv]
    split_ifs with b c d
    · simp [coef, b, c, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
    · have := high (v - K.first) (by omega)
      rw [coef, if_pos b, if_neg (by split_ifs at this <;> omega)]
    · rfl

theorem words_spec (g : Fits K R h F H) (hm : Has 128 m fun i => if i < 256 then 18446744073709551615 else 0)
    (ht : Has 128 t fun i => if i < 256 then 2251799813685247 else 0) {a r : ℕ} (hr : r < 64) {c : List ℕ} (lc : c.length = 64)
    (hc : ∀ j < 64, ∀ v, dig 64 (c.getD j 0) v < prime h ∧ (2 * H.words ≤ v → dig 64 (c.getD j 0) v = 0) ∧ (v < 2 * H.words →
      (dig 64 (c.getD j 0) v : ZMod (prime h)) = coef K R F.n h (((point h (64 * a) : ℕ) : ZMod (prime h)) ^ 64) j v)) :
    Has 128 (wordsK H m t (point h (64 * a)) c r) fun w => if w < H.words then
      value K R F.n h (64 * a + turned r) (2 * w) + 2 ^ 32 * value K R F.n h (64 * a + turned r) (2 * w + 1) else 0 := by
  have hq := g.q
  have q1 : 1 < prime h := hq ▸ g.sized.1
  have q2 : prime h < 2 ^ 23 := hq ▸ g.sized.2.1
  obtain ⟨n64, e1, e2, s1, s2, s3, s4⟩ := g.sizes
  have mem : ∀ y ∈ c, ∃ j < 64, y = c.getD j 0 := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact ⟨j, by omega, (List.getD_eq_getElem _ _ hj).symm⟩
  have sp := horner_spec q2 (point h (64 * a) * dig 32 H.steps r % prime h) c 1 q1
    (fun y hy v => by obtain ⟨j, hj, rfl⟩ := mem y hy; exact (hc j hj v).1.trans q2) (by omega)
  have zero : ∀ v, 2 * H.words ≤ v → _ = 0 := fun v hv => (sp v).2.1 fun y hy => by obtain ⟨j, hj, rfl⟩ := mem y hy; exact (hc j hj v).2.1 hv
  have val : ∀ v < 2 * H.words, dig 64 (horner (prime h) (point h (64 * a) * dig 32 H.steps r % prime h) c 1) v % prime h =
      value K R F.n h (64 * a + turned r) v := fun v hv => by
    have lt : value K R F.n h (64 * a + turned r) v % prime h = value K R F.n h (64 * a + turned r) v := by
      simp only [value]; split_ifs <;> exact Nat.mod_mod _ _
    rw [← lt, ← ZMod.natCast_eq_natCast_iff', (sp v).2.2, value_cast (by omega) _ (by unfold Kind.col; split_ifs <;> omega)
      (fun j hj => by have := g.high j hj; split_ifs at this <;> omega), (g.steps r hr).2, mul_pow, (g.steps r hr).1, lc]
    simp only [Nat.cast_one, one_mul, mul_one, ZMod.natCast_mod, Nat.cast_mul]
    exact sum_congr rfl fun k hk => by rw [(hc k (mem_range.1 hk) v).2.2 hv]
  have := reduce_has g.sized hm ht (Has.self 64 _) (fun v => by have := (sp v).1; omega) (fun v hv => zero v (by omega)) (s := 32) (by norm_num)
  rw [wordsK, now_eq, hq]
  refine this.cast fun w => ?_
  rw [hq]
  split_ifs with b
  · rw [val _ (by omega), val _ (by omega)]
  · rw [zero _ (by omega), zero _ (by omega)]; simp

end Aggregate.Honest.Packed
