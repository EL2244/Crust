import Refine.Pingo.Statement.Draws
/-! # The premise on queues reads one stream and no centre

A try in the first stream is *sure* if its word names a value of the table and its coin lies below 2/5. A sure try is kept at each
centre, and each kept try takes one place out of the line. So the line of 2,816 places is served within n turns, at all centres,
if these turns hold 2,816 sure tries. Prompt follows if 2^14 turns do so on each seed. This stays a premise on cSHAKE256. A try on
uniform bytes is sure with chance over 2/5 - 2^-100, so by Chernoff's bound a uniform stream misses the premise with chance under
2^-2875, and a random function misses it on some seed of 64 bytes with chance under 2^-2363. No claim here states these two figures. -/
noncomputable section
namespace Refine.Pingo
open Rust Classical
open Common (Bytes)
open _root_.Pingo
open Refine.Mldsa (read)

/-- A turn does not lengthen what is left of the line, and shortens it if the first try is kept. -/
theorem Queue.step_left (try' : ℕ → ℕ → ℕ → Option ℤ) (q : Queue) (h : q.pos ≤ q.line.length) :
    (q.step try').pos ≤ (q.step try').line.length ∧ (q.step try').turn = q.turn + 1 ∧
    (q.step try').line.length - (q.step try').pos ≤ q.line.length - q.pos ∧
    (q.pos < q.line.length → (∀ p, (try' p q.turn 0).isSome) →
      (q.step try').line.length - (q.step try').pos < q.line.length - q.pos) := by
  have hl : ((q.line.drop q.pos).take 4).length ≤ q.line.length - q.pos := by simp
  simp only [Queue.step, List.length_append, List.length_map, List.length_mapIdx]
  generalize hn : (q.line.drop q.pos).take 4 = now at hl
  have hf := List.length_filter_le (fun x : ℕ × Option ℤ => x.2.isNone) (now.mapIdx fun l p => (p, try' p q.turn l))
  rw [List.length_mapIdx] at hf
  refine ⟨by omega, trivial, by omega, fun hp ht => ?_⟩
  cases now with
  | nil => have := congrArg List.length hn; simp at this; omega
  | cons p rest =>
    have e : (try' p q.turn 0).isNone = false := by have := ht p; cases hx : try' p q.turn 0 <;> simp_all
    have hr := List.length_filter_le (fun x : ℕ × Option ℤ => x.2.isNone) (rest.mapIdx fun l p => (p, try' p q.turn (l + 1)))
    rw [List.length_mapIdx] at hr
    rw [List.mapIdx_cons, List.filter_cons]
    simp only [e, Bool.false_eq_true, if_false, List.length_cons] at hl ⊢
    omega

/-- After n turns the line is served, or it is shorter by the number of turns whose first try is kept at every place. -/
theorem Queue.after (try' : ℕ → ℕ → ℕ → Option ℤ) (sure : ℕ → Prop) (hs : ∀ t, sure t → ∀ p, (try' p t 0).isSome) (l : List ℕ) (o : ℕ → ℤ) (n : ℕ) :
    let q := (Queue.step try')^[n] ⟨l, 0, 0, o⟩
    q.pos ≤ q.line.length ∧ q.turn = n ∧ (q.pos = q.line.length ∨ q.line.length - q.pos + Nat.count sure n ≤ l.length) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨a, b, c, d⟩ := Queue.step_left try' _ h1
    refine ⟨a, by omega, ?_⟩
    rw [Nat.count_succ]
    rcases h3 with h3 | h3
    · left; omega
    · by_cases e : ((Queue.step try')^[n] ⟨l, 0, 0, o⟩).pos < ((Queue.step try')^[n] ⟨l, 0, 0, o⟩).line.length
      · split_ifs with u
        · have := d e (by rw [h2]; exact hs n u); right; omega
        · right; omega
      · left; omega

theorem horner_nonneg {x : ℤ} (hx : 0 ≤ x) : ∀ l : List ℤ, (∀ a ∈ l, 0 ≤ a) → 0 ≤ Squares.horner l x 80
  | [], _ => le_rfl
  | a :: l, h => add_nonneg (h a (by simp)) (Int.ediv_nonneg (mul_nonneg (horner_nonneg hx l fun b hb => h b (by simp [hb])) hx) (by norm_num))

/-- At each centre, the chance to keep a value of the table is at least 2/5. -/
theorem keepOf_least (c v : ℤ) (hv : |v| ≤ 224) : 2 / 5 ≤ Scores.keepOf c v := by
  simp only [Scores.keepOf]
  generalize hf : c - (c + 2 ^ 63) / 2 ^ 64 * 2 ^ 64 = f
  replace hf : -2 ^ 63 ≤ f ∧ f ≤ 2 ^ 63 := by omega
  have hx : 0 ≤ (2 * v * f * 2 ^ 64 - f ^ 2 + 897 * 2 ^ 126) / 2 ^ 57 := by
    refine Int.ediv_nonneg ?_ (by norm_num)
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    have a : -(224 * 2 ^ 63) ≤ v * f := by
      have := abs_mul v f ▸ mul_le_mul hv (abs_le.2 hf) (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 224)
      exact (abs_le.1 this).1
    have b : f ^ 2 ≤ (2 ^ 63) ^ 2 := sq_le_sq' hf.1 hf.2
    nlinarith
  generalize (2 * v * f * 2 ^ 64 - f ^ 2 + 897 * 2 ^ 126) / 2 ^ 57 = x at hx
  have e : (1000 : ℝ) / 2418 ≤ Real.exp (-7 / 8 - 1 / 2048) := by
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.add_one_le_exp (255 / 2048 : ℝ)
    have h3 : Real.exp (-7 / 8 - 1 / 2048) * Real.exp 1 = Real.exp (255 / 2048) := by rw [← Real.exp_add]; norm_num
    have h4 := Real.exp_pos (-7 / 8 - 1 / 2048)
    nlinarith
  rw [List.ofFn_succ]
  have r := horner_nonneg hx (List.ofFn fun k : Fin 21 => ⌊2 ^ 80 * Real.exp (-7 / 8 - 1 / 2048) / (k.succ.val.factorial : ℝ)⌋) (by
    intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact Int.floor_nonneg.2 (by positivity))
  have s := Int.ediv_nonneg (mul_nonneg r hx) (by norm_num : (0 : ℤ) ≤ 2 ^ 80)
  have u := Int.lt_floor_add_one (2 ^ 80 * Real.exp (-7 / 8 - 1 / 2048) / ((0 : Fin 22).val.factorial : ℝ))
  rw [le_div_iff₀ (by positivity)]
  change _ ≤ ((_ + Squares.horner _ x 80 * x / 2 ^ 80 : ℤ) : ℝ)
  have s' := (Int.cast_le (R := ℝ)).2 s
  rw [Int.cast_add]
  simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, div_one, Int.cast_zero] at u s' ⊢
  nlinarith

/-- The try of this turn in the first stream gives a value of the table, and its coin lies below 2/5. It reads no centre. -/
def Sure (s : Bytes) (turn : ℕ) : Prop :=
  let w (k : ℕ) := number (read (lanes "pingo/round" s 0) (136 * (turn / 5) + 8 * k) 8)
  let n := turn % 5
  (JointTest.table (.ofNat _ (w (3 * n) * 2 ^ 64 + w (3 * n + 1)))).isSome ∧
    5 * (w (15 + n / 4) / 2 ^ (16 * (n % 4)) % 2 ^ 16 * 2 ^ 64 + w (3 * n + 2)) < 2 * 2 ^ 80

theorem table_le (x) (v : ℤ) (h : JointTest.table x = some v) : |v| ≤ 224 := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.1 hj
  have := List.mem_range.1 (List.mem_of_find?_eq_some ha)
  obtain rfl : (a : ℤ) = j := Option.some.inj e
  rw [abs_le]; omega

theorem below_keep {k : ℝ} (h : 2 / 5 ≤ k) {m : ℕ} (hm : 5 * m < 2 * 2 ^ 80) : (m : ℝ) < 2 ^ 80 * k := by
  have : ((5 * m : ℕ) : ℝ) < ((2 * 2 ^ 80 : ℕ) : ℝ) := Nat.cast_lt.2 hm
  push_cast at this
  linarith

theorem kept_of {x : Option ℤ} {m : ℕ} {k : ℤ → ℝ} {g : ℤ → ℤ} (h : x.isSome) (hk : ∀ v, x = some v → 2 / 5 ≤ k v) (hm : 5 * m < 2 * 2 ^ 80) :
    (x.bind fun y => if (m : ℝ) < 2 ^ 80 * k y then some (g y) else none).isSome := by
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 h
  rw [Option.bind_some, if_pos (below_keep (hk v rfl) hm)]
  rfl

theorem Sure.kept {s : Bytes} {turn : ℕ} (h : Sure s turn) (c : ℤ) : (tryAt s c turn 0).isSome :=
  kept_of h.1 (fun v hv => keepOf_least c v (table_le _ v hv)) h.2

/-- If the first n turns hold 2,816 sure tries, for some n below 2^56, the rounding has a value at all centres. -/
theorem rounding_of_sure (s : Bytes) (n : ℕ) (hn : n < 2 ^ 56) (h : 2816 ≤ Nat.count (Sure s) n) (c : Nonce) : (rounding s c).isSome := by
  have a := Queue.after (fun p => tryAt s (if h : p < 11 * 256 then c ⟨p, h⟩ else 0)) (Sure s) (fun t u p => u.kept _) (List.range 2816) 0 n
  simp only [List.length_range] at a
  unfold rounding
  rw [dif_pos ⟨n, hn, by beta_reduce; omega⟩]
  rfl

/-- The premise on queues follows from a premise on one stream for each seed. -/
theorem prompt_of_sure (h : ∀ s : Bytes, s.length = 64 → 2816 ≤ Nat.count (Sure s) (2 ^ 14)) : Prompt :=
  fun s c hs _ => rounding_of_sure s (2 ^ 14) (by norm_num) (h s hs) c

end Refine.Pingo
