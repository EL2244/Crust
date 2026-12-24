import NistP.Small.Extra.Given
/-! # A group of claims: rows, strips and their sum -/
namespace NistP.Small.Batch
open Classical NistP.SmallBase Expect Expect.Batch Finset
open NistP.SmallBase.Trace (real RTree)
variable [Routines] {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ} {c : Case} {x : ℕ → ℕ} {z : ℕ → Bytes}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R
set_option exponentiation.threshold 600

omit [Routines] in
theorem foldl_range {σ : Type} {f : σ → ℕ → σ} (I : ℕ → σ → Prop) {s} (h : I 0 s) : ∀ {n}, (∀ i < n, ∀ s, I i s → I (i + 1) (f s i)) → I n ((List.range n).foldl f s)
  | 0, _ => h
  | n + 1, step => by rw [List.range_succ, List.foldl_append]; exact step n (by omega) _ (foldl_range I h fun i hi => step i (by omega))

/-- The number with the bytes y 0 to y (n − 1), the highest first -/
def big (y : ℕ → ℕ) (n : ℕ) : ℕ := ((List.range n).map y).foldl (256 * · + ·) 0
theorem big_real (y n) : f (S) "load" ((List.range n).map fun j => [y j]) = [big y n] := by
  show [((List.range n).map fun j => [y j]).flatten.foldl _ 0] = _
  rw [big, ← List.flatMap_def, ← List.map_eq_flatMap]
omit [Routines] in
theorem big_bit {y : ℕ → ℕ} (h : ∀ j, y j < 256) : ∀ n i, i < 8 * n → (big y n).testBit i = (y (n - 1 - i / 8)).testBit (i % 8)
  | n + 1, i, hi => by
    rw [big, List.range_succ, List.map_append, List.foldl_append, ← big, List.map_singleton, List.foldl_cons, List.foldl_nil, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ (h n)]
    split
    · rw [show n + 1 - 1 - i / 8 = n by omega, Nat.mod_eq_of_lt ‹_›]
    · rw [big_bit h n _ (by omega), show n - 1 - (i - 8) / 8 = n + 1 - 1 - i / 8 by omega, show (i - 8) % 8 = i % 8 by omega]

omit [Routines] in
theorem digit_lt (k u j : ℕ) : digitAt k 0 6 u j / 2 < 64 := by
  have := (index_bit ⟨k, 0, 0, 0, 0⟩ u j 6 0).1
  simp only [digitAt, Nat.sub_zero]; split <;> omega

omit [Routines] in
theorem listed_get {l : List (C.F × C.F)} {j} (h : j < l.length) : (listed l).getD (2 * j) [0] = [l[j].1.val] ∧ (listed l).getD (2 * j + 1) [0] = [l[j].2.val] := by
  induction l generalizing j with
  | nil => cases h
  | cons a l ih => cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j => exact ih (by simpa using h)
omit [Routines] in
theorem listed_again (l : List (C.F × C.F)) : ((List.range (2 * l.length)).map fun e => (listed l).getD e [0]) = listed l := by
  have : (listed l).length = 2 * l.length := by induction l with | nil => rfl | cons a l ih => simp only [listed, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
  exact List.ext_getElem (by simp [this]) fun i _ h => by simp [h]

theorem pairs_laid {l : List (ℕ × List ℕ)} (hl : ∀ e ∈ l, e.1 < 1000) (a : ℕ → List ℕ) (p q : List (C.F × C.F)) (le : p.length < 500) :
    let ι' := laid l fun h => if h < 1000 then a h else if h < 2000 then nth (S) (listed p) (h - 1000) else nth (S) (listed q) (h - 2000)
    Pairs ι' 1000 p ∧ Pairs ι' 2000 q := by
  have n (h) (hh : 1000 ≤ h) : l.lookup h = none := List.lookup_eq_none_iff.2 fun e m => by have := hl e m; simp; omega
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩ <;> rw [laid, n _ (by omega), Option.getD_none, if_neg (by omega)]
  · rw [if_pos (by omega), Nat.add_sub_cancel_left]; exact (listed_get hj).1
  · rw [if_pos (by omega), add_assoc, Nat.add_sub_cancel_left]; exact (listed_get hj).2
  · rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact (listed_get hj).1
  · rw [if_neg (by omega), add_assoc, Nat.add_sub_cancel_left]; exact (listed_get hj).2

/-- Row r at place j -/
def cell (bits : ℕ → ℕ) (T : ℕ → C.Point) (r j : ℕ) : C.Point := ∑ v ∈ range 7, sg ((bits (7 * r + v)).testBit j) • T (7 * r + v)
def Tabs (c : Case) (tab : ℕ → List (C.F × C.F)) (T : ℕ → C.Point) : Prop := ∀ t < c.all, Plain (tableF (fun v => T (7 * t + v)) (T (7 * t + 6)) 6) 64 (tab t)

section
variable (k : K.Of C R) (cv : C.bits = 384 ∧ C.bytes = 48 ∨ C.bits = 521 ∧ C.bytes = 66) {l : List (RTree (List ℕ))} {bits : ℕ → ℕ} (sb : ∀ q, ∀ b < C.bytes, signByte (real C.p (ideal C R) ι) K c l q b = [bits q / 256 ^ b % 256])
  {ts : List (List ℕ × List ℕ)} {tab : ℕ → List (C.F × C.F)} (ht : ∀ t < c.all, (tab t).length = 64 ∧ ts.getD t ([0], [0]) = ((tab t).map (·.1.val), (tab t).map (·.2.val)))
include k cv sb ht

theorem picked_real {low r} (le : low + strip K / 8 ≤ C.bytes) (hr : r < c.all) : Fine C R (picked (S) K c l ts low r).1 ∧ ∃ p, (picked (S) K c l ts low r).2 = listed p ∧ p.length = strip K ∧
    ∀ T, Tabs c tab T → Plain (fun j => cell bits T r (8 * low + j)) (strip K) p := by
  obtain ⟨n, en, hn⟩ : ∃ n, strip K = 48 + 8 * n ∧ (n = 5 ∨ n = 6) := by unfold strip stripOf; split; exacts [⟨5, rfl, .inl rfl⟩, ⟨6, rfl, .inr rfl⟩]
  have piece (first n) (hn : n = 5 ∨ n = 6) (le : first + n ≤ C.bytes) : ∃ u, f (S) "load" ((List.range (7 * n)).map fun y => signByte (S) K c l (7 * r + (6 - y / n)) (first + n - 1 - y % n)) = [u] ∧
      ∀ v < 7, ∀ j < 8 * n, u.testBit (8 * n * v + j) = (bits (7 * r + v)).testBit (8 * first + j) := by
    refine ⟨_, (congrArg _ (List.map_congr_left fun y _ => sb (7 * r + (6 - y / n)) (first + n - 1 - y % n) (by omega))).trans (big_real ..), fun v hv j hj => ?_⟩
    rw [big_bit (fun _ => Nat.mod_lt _ (by decide)) _ _ (by rcases hn with rfl | rfl <;> omega), show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow,
      decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and]
    have a1 : (7 * n - 1 - (8 * n * v + j) / 8) / n = 6 - v := by rcases hn with rfl | rfl <;> omega
    have a2 : (7 * n - 1 - (8 * n * v + j) / 8) % n = n - 1 - j / 8 := by rcases hn with rfl | rfl <;> omega
    have a3 : (8 * n * v + j) % 8 = j % 8 := by rcases hn with rfl | rfl <;> omega
    rw [a1, a2, a3, show 6 - (6 - v) = v by omega]
    congr 1; omega
  obtain ⟨a, ea, ba⟩ := piece low 6 (.inr rfl) (by omega)
  obtain ⟨b, eb, bb⟩ := piece (low + 6) n hn (by omega)
  obtain ⟨len, et⟩ := ht r hr
  simp only [picked, num_real, et, show strip K / 8 - 6 = n by omega, ea, eb, call_real]
  obtain ⟨d1, d2⟩ := ran (ι := laid [(10, [a]), (11, [b])] fun h => if h < 1000 then [0] else if h < 2000 then [0] else [0]) k 7 (Q := fun r => r = _) (fun r s => s a b rfl rfl) nofun
  let d (j : ℕ) := if j < 48 then digitAt 48 0 6 a j else digitAt (8 * n) 0 6 b (j - 48)
  have dj (j) (hj : j < strip K) : nth (S) (vals (tree (real C.p (D) (laid [(10, [a]), (11, [b])] fun h => if h < 1000 then [0] else if h < 2000 then [0] else [0])) K 7)) (1 + j) = [d j] := by
    rw [d1, nth_real, add_comm, List.getD_cons_succ, show stripOf K.bits - 48 = 8 * n by unfold strip at en; omega]
    by_cases c : j < 48
    · simp [d, c, List.getElem?_append_left]
    · simp [d, c, List.getElem?_append, show j - 48 < 8 * n by omega]
  have dl (j) : d j / 2 < (tab r).length := by rw [len]; unfold d; split <;> exact digit_lt ..
  have pm : ((C.p - 1 : ℕ) : C.F) = -1 := by rw [Nat.cast_sub C.p_prime.one_lt.le]; simp
  refine ⟨List.forall_mem_append.2 ⟨d2, ?_⟩, (List.range (strip K)).map fun j => (ops C).entry (tab r) (d j), ?_, by simp, fun T hT => ⟨by simp, fun j hj => ?_⟩⟩
  · simp only [List.forall_mem_flatMap, List.mem_range]
    intro j hj
    rw [dj j hj]
    cases K.apart <;> simp [pre_x, pre_n, dl]
  · rw [listed, List.flatMap_map]
    refine List.flatMap_congr fun j hj => ?_
    have := dl j
    rw [dj j (List.mem_range.1 hj), with_real]
    simp only [fetched, inp_real, show ∀ a b r, laid [(100, a), (101, b)] r 100 = a from fun _ _ _ => rfl, show ∀ a b r, laid [(100, a), (101, b)] r (100 + 1) = b from fun _ _ _ => rfl, x_real, n_real, sg_real, cast_real, get_real, Ops.entry]
    cases K.apart <;> by_cases o : d j % 2 = 1 <;> simp [o, this, List.getD_eq_getElem?_getD, Ops.neg, ops_real, ops, ringOps, pm]
  · have hj : j < strip K := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, d, cell]
    split
    · rw [sum_congr rfl fun v hv => by rw [← ba v (mem_range.1 hv) j ‹_›]]
      exact (entry_plain (t := 6) (hT r hr) 48 a j).2
    · rw [show 8 * low + j = 8 * (low + 6) + (j - 48) by omega, sum_congr rfl fun v hv => by rw [← bb v (mem_range.1 hv) (j - 48) (by omega)]]
      exact (entry_plain (t := 6) (hT r hr) (8 * n) b (j - 48)).2

/-- All rows of a strip -/
theorem rows_real {low n} (le : low + strip K / 8 ≤ C.bytes) (hn : n < c.all) {N} (hN : Fine C R N) (met : C.F) :
    let u := (List.range n).foldl (addRow (S) K c l ts low) (N ++ (picked (S) K c l ts low 0).1, [met.val], (picked (S) K c l ts low 0).2)
    Fine C R u.1 ∧ ∃ (met' : C.F) (p : List (C.F × C.F)), u.2 = ([met'.val], listed p) ∧ p.length = strip K ∧
      (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Tabs c tab T → Plain (fun j => ∑ r ∈ range (n + 1), cell bits T r (8 * low + j)) (strip K) p) := by
  have lt : strip K ≤ 96 := by unfold strip stripOf; split <;> decide
  refine foldl_range (fun n (u : Added (List ℕ)) => Fine C R u.1 ∧ ∃ (met' : C.F) (p : List (C.F × C.F)), u.2 = ([met'.val], listed p) ∧ p.length = strip K ∧
      (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Tabs c tab T → Plain (fun j => ∑ r ∈ range (n + 1), cell bits T r (8 * low + j)) (strip K) p)) ?_ fun i hi ⟨M, _⟩ ⟨a, m, p, e, lp, h⟩ => ?_
  · obtain ⟨a, p, e, lp, h⟩ := picked_real k cv sb ht le (show 0 < c.all by omega)
    exact ⟨List.forall_mem_append.2 ⟨hN, a⟩, met, p, by rw [e], lp, fun z => ⟨z, by simpa using h⟩⟩
  cases e
  obtain ⟨b, q, e, lq, h'⟩ := picked_real k cv sb ht le (show i + 1 < c.all by omega)
  simp only [addRow, e, call_real]
  obtain ⟨⟨y, s, ls, g, ev⟩, d⟩ := ran (ι := laid [(31, [m.val])] fun h => if h < 1000 then (S).num 0 else if h < 2000 then nth (S) (listed p) (h - 1000) else nth (S) (listed q) (h - 2000)) k 8
    (fun r s => s m p q rfl lp lq (pairs_laid (by simp) _ p q (by omega)).1 (pairs_laid (by simp) _ p q (by omega)).2) (by rintro ⟨_, _, -, -, ⟨⟩⟩)
  refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨a, b⟩, d⟩, m * y, s, ?_, ls, fun z => ⟨(h (left_ne_zero_of_mul z)).1, fun T hT => ?_⟩⟩
  · rw [ev]
    refine Prod.ext rfl (Eq.trans ?_ (listed_again s))
    rw [ls]
    exact List.map_congr_left fun e _ => by rw [kept_real, add_comm]; rfl
  · simp only [sum_range_succ _ (i + 1)]; exact g _ _ ((h (left_ne_zero_of_mul z)).2 T hT) (h' T hT) (right_ne_zero_of_mul z)

/-- The column at place j -/
def column (K : Consts) (c : Case) (bits : ℕ → ℕ) (T : ℕ → C.Point) (j : ℕ) : C.Point := ∑ r ∈ range (if j < 2 * strip K then c.all else c.rows), cell bits T r j

theorem total_real (met : C.F) {A : C.Point} {v} (hv : Over 1 A v) :
    let s := (List.range (8 * K.size / strip K)).foldl (addStrip (S) K c l ts) ([], [met.val], listed [v, (1, 1)])
    Fine C R s.1 ∧ ∃ (met' E : C.F) (v' : C.F × C.F), s.2 = ([met'.val], listed [v', (E ^ 2, E ^ 3)]) ∧
      (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Tabs c tab T → Arrived (climb (column K c bits T) (8 * C.bytes) A) E v') := by
  obtain ⟨m, n, ek, eb, hm⟩ : ∃ m n, strip K = 8 * m ∧ C.bytes = m * n ∧ (m = 12 ∧ n = 4 ∨ m = 11 ∧ n = 6) := by
    unfold strip stripOf; rw [k.bits]; rcases cv with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; exacts [⟨12, 4, rfl, rfl, by simp⟩, ⟨11, 6, rfl, rfl, by simp⟩]
  have rows : 0 < c.rows ∧ c.rows ≤ c.all := by unfold Case.all Case.rows Case.keys; omega
  rw [show 8 * K.size / strip K = n by rw [k.size, ek, eb]; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl]
  have := foldl_range (f := addStrip (S) K c l ts) (n := n) (s := ([], [met.val], listed [v, (1, 1)])) (fun i (s : Added (List ℕ)) => Fine C R s.1 ∧ ∃ (met' E : C.F) (v' : C.F × C.F), s.2 = ([met'.val], listed [v', (E ^ 2, E ^ 3)]) ∧
      (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Tabs c tab T → Arrived (climb (fun j => column K c bits T (8 * (C.bytes - m * i) + j)) (8 * m * i) A) E v'))
    ⟨nofun, met, 1, v, by simp, fun z => ⟨z, fun _ _ _ => hv⟩⟩ fun i hi ⟨M, _⟩ ⟨a, y, E, w, e, h⟩ => ?_
  · simpa only [mul_assoc, ← eb, Nat.sub_self, mul_zero, zero_add] using this
  cases e
  have e8 : strip K / 8 = m := by omega
  have le : C.bytes - m * (i + 1) + strip K / 8 ≤ C.bytes := by rw [e8, eb]; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨b, y', p, e, lp, h'⟩ := rows_real k cv sb ht le (n := (if C.bytes - m * (i + 1) < strip K / 4 then c.all else c.rows) - 1) (by split <;> omega) a y
  simp only [addStrip, k.size, e8] at b e ⊢
  generalize List.foldl _ _ _ = u at b e ⊢
  obtain ⟨M', _⟩ := u
  cases e
  simp only [call_real]
  obtain ⟨⟨w', E', g, ev⟩, d⟩ := ran (ι := laid ((List.range 4).map fun j => (20 + j, nth (S) (listed [w, (E ^ 2, E ^ 3)]) j)) fun h => if h < 1000 then (S).num 0 else if h < 2000 then nth (S) (listed p) (h - 1000) else (S).num 0) k 9
    (fun r s => s w E p ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ lp (pairs_laid (R := R) (ι := ι) (by simp; omega) _ p [] (by rw [lp, ek]; omega)).1) (by rintro ⟨_, _, -, ⟨⟩⟩)
  refine ⟨List.forall_mem_append.2 ⟨b, d⟩, y', E', w', by rw [ev]; rfl, fun z => ⟨(h (h' z).1).1, fun T hT => ?_⟩⟩
  have := g _ _ ((h (h' z).1).2 T hT) ((h' z).2 T hT)
  rw [show 8 * m * (i + 1) = strip K + 8 * m * i by rw [ek]; ring, climb_add, climb_eq _ (strip K)]
  rw [show stripOf K.bits = strip K from rfl, climb_eq _ (strip K)] at this
  refine cast (congrArg (Arrived · E' w') (congrArg₂ _ (congrArg _ (congrArg (climb · _ A) (funext fun j => congrArg _ ?_))) (sum_congr rfl fun j hj => congrArg _ (Eq.symm ?_)))) this
  · rw [ek, eb]; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have := mem_range.1 hj
    rw [column, Nat.sub_add_cancel (by split <;> omega)]
    congr 2
    refine if_congr ?_ rfl rfl
    rw [ek] at this ⊢; rw [eb]; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
end

end NistP.Small.Batch
