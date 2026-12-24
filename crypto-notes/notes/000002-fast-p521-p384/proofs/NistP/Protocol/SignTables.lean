import NistP.Protocol.ApiEight
import NistP.Protocol.BatchColumns
import NistP.Protocol.BatchPlanExec

/-!
# Tables of signs

This file has affine sums of many points with one inversion (Montgomery's trick, `NistP.Field.Batch`), in one
chain or in vector lanes; the tables `P₀ ± P₁ … ± P₇` that the lists of `NistP.Protocol.BatchPlanExec` make from
them; and the choice of an entry. The group identity behind such tables is `signTable_sum` of
`NistP.Protocol.Variants`; it is not used here.

A row is the place of one affine point in memory. A job reads two rows and writes their sum and their
difference. A turn is a part of a list of jobs that shares one inversion. The flag says that the results
are not to be used: the models here set it when a denominator is zero, the contracts allow it at any time.

The results are also stated for relations between states (`Adds`, `Turn`, `DoesJobs`). These are for proofs
about the design, which need not compute what the models compute where the flag is set or an operand is no
point. This directory has no such proof.
-/
namespace NistP.Vartime
open Finset Api Curve
variable {C : Curve}

/-- Affine coordinates. -/
abbrev Aff (C : Curve) := C.F × C.F

/-- The first `m` pairs are the coordinates of the first `m` points. -/
def AllAff (m : ℕ) (P : ℕ → C.Point) (p : ℕ → Aff C) : Prop := ∀ i < m, IsAff (P i) (p i).1 (p i).2

/-- Affine sums of many pairs at once, and sums together with differences. If the flag is not set, the
results are right; `sums` leaves the pairs from `m` on alone. -/
structure AffOps (C : Curve) where
  sums : ℕ → (ℕ → Aff C) → (ℕ → Aff C) → (ℕ → Aff C) × Bool
  sums_exact : ∀ {m P Q p q}, AllAff m P p → AllAff m Q q → (sums m p q).2 = false →
    AllAff m (fun i => P i + Q i) (sums m p q).1
  sums_keep : ∀ m p q, ∀ i ≥ m, (sums m p q).1 i = p i
  both : ℕ → (ℕ → Aff C) → (ℕ → Aff C) → (ℕ → Aff C) × (ℕ → Aff C) × Bool
  both_exact : ∀ {m P Q p q}, AllAff m P p → AllAff m Q q → (both m p q).2.2 = false →
    AllAff m (fun i => P i + Q i) (both m p q).1 ∧ AllAff m (fun i => P i - Q i) (both m p q).2.1

/-- The number of columns of a batch: 390 for P-384 and 521 for P-521. -/
def columns (c : Params) : ℕ := max (groupSize c * 130) c.bits

example : columns params384 = 390 ∧ columns params521 = 521 := by decide

/-- A round as a relation: the first `n` pairs become the sums if the operands are points, the other columns
stay. -/
def Adds (n : ℕ) (p q p' : ℕ → Aff C) : Prop :=
  (∀ P Q, AllAff n P p → AllAff n Q q → AllAff n (fun i => P i + Q i) p') ∧
    ∀ i, n ≤ i → i < columns C.toParams → p' i = p i

theorem AffOps.adds (o : AffOps C) {n : ℕ} {p q : ℕ → Aff C} (hz : (o.sums n p q).2 = false) :
    Adds n p q (o.sums n p q).1 :=
  ⟨fun _ _ hP hQ => o.sums_exact hP hQ hz, fun i hi _ => o.sums_keep n p q i hi⟩

/-! ## With one inversion for a round -/

/-- The inverses of `d i`, `i < m`, by Montgomery's trick, and whether their product is zero. -/
def sharedInv (inv : C.F → C.F) (m : ℕ) (d : ℕ → C.F) : (ℕ → C.F) × Bool :=
  let l := (List.range m).map d
  let r := (Limbs.batchGo inv 1 l).2
  (fun i => r.getD i 0, l.prod = 0)

theorem sharedInv_exact {inv : C.F → C.F} (h : ∀ x ≠ 0, inv x = x⁻¹) {m : ℕ} {d : ℕ → C.F}
    (hz : (sharedInv inv m d).2 = false) {i : ℕ} (hi : i < m) :
    d i ≠ 0 ∧ (sharedInv inv m d).1 i = (d i)⁻¹ := by
  have hne : ∀ x ∈ (List.range m).map d, x ≠ 0 := fun x hx h0 =>
    of_decide_eq_false hz (List.prod_eq_zero (h0 ▸ hx))
  refine ⟨hne _ (List.mem_map_of_mem (List.mem_range.2 hi)), ?_⟩
  simp only [sharedInv, Limbs.batchGo_eq h one_ne_zero hne]
  simp [hi]

/-- The third point of the line with slope `l` through `p` and a point with x-coordinate `x`, mirrored. -/
def fromSlope (l : C.F) (p : Aff C) (x : C.F) : Aff C :=
  let x' := l ^ 2 - p.1 - x
  (x', l * (p.1 - x') - p.2)

/-- A routine that inverts many elements, unless it sets the flag. -/
def InvertsMany (many : ℕ → (ℕ → C.F) → (ℕ → C.F) × Bool) : Prop :=
  ∀ {m d}, (many m d).2 = false → ∀ {i}, i < m → d i ≠ 0 ∧ (many m d).1 i = (d i)⁻¹

/-- STATUS: Given a routine that inverts many elements, chords whose denominators are inverted together, one
inverse serving the sum and the difference of a pair, meet the contract for affine sums of many pairs. -/
def chordOps (many : ℕ → (ℕ → C.F) → (ℕ → C.F) × Bool) (h : InvertsMany many) : AffOps C where
  sums m p q :=
    let u := many m fun i => (q i).1 - (p i).1
    (fun i => if i < m then fromSlope (u.1 i * ((q i).2 - (p i).2)) (p i) (q i).1 else p i, u.2)
  sums_exact hP hQ hz i hi := by
    obtain ⟨h1, h2⟩ := h hz hi
    simp only [hi, ite_true, h2]
    exact (hP i hi).add (hQ i hi) (sub_ne_zero.1 h1).symm (by field_simp; ring)
  sums_keep m p q i hi := ite_eq_right (by omega)
  both m p q :=
    let u := many m fun i => (q i).1 - (p i).1
    (fun i => fromSlope (u.1 i * ((q i).2 - (p i).2)) (p i) (q i).1,
      fun i => fromSlope (-(u.1 i * ((p i).2 + (q i).2))) (p i) (q i).1, u.2)
  both_exact hP hQ hz := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> obtain ⟨h1, h2⟩ := h hz hi <;> simp only [h2]
    · exact (hP i hi).add (hQ i hi) (sub_ne_zero.1 h1).symm (by field_simp; ring)
    · rw [sub_eq_add_neg]
      exact (hP i hi).add (hQ i hi).neg (sub_ne_zero.1 h1).symm (by field_simp; ring)

/-- STATUS: Given an inversion that is right on non-zero elements, with Montgomery's trick for the inverses
and the flag set if the product of the denominators is zero, chords meet the contract for affine sums of
many pairs. -/
def sharedOps (inv : C.F → C.F) (h : ∀ x ≠ 0, inv x = x⁻¹) : AffOps C :=
  chordOps (sharedInv inv) fun hz _ hi => sharedInv_exact h hz hi

/-! ## The same in vector lanes -/

/-- Products across `2^k` lanes: at step `j` each lane takes in the lane whose number differs in bit `j`. -/
def acrossLanes (a : ℕ → C.F) : (k : ℕ) → ℕ → C.F
  | 0 => a
  | k + 1 => let t := acrossLanes a k; fun l => t l * t (l ^^^ 2 ^ k)

/-- The way back: `r` times the product of the other lanes, by the partial products of `acrossLanes`. -/
def backLanes (a : ℕ → C.F) (r : ℕ → C.F) : (k : ℕ) → ℕ → C.F
  | 0 => r
  | k + 1 => backLanes a (fun l => r l * acrossLanes a k (l ^^^ 2 ^ k)) k

/-- Montgomery's trick in each of `2^k` lanes, element `i` being in lane `i mod 2^k` and 1 standing in for
elements that are not there; the products of the lanes are inverted together. -/
def laneInv (k : ℕ) (inv : C.F → C.F) (m : ℕ) (d : ℕ → C.F) : (ℕ → C.F) × Bool :=
  let groups := (List.range ((m + 2 ^ k - 1) / 2 ^ k)).map fun g l =>
    if 2 ^ k * g + l < m then d (2 ^ k * g + l) else 1
  let r := (Limbs.batchGo (fun a => backLanes a (fun _ => inv (acrossLanes a k 0)) k) 1 groups).2
  (fun i => r.getD (i / 2 ^ k) 0 (i % 2 ^ k), acrossLanes groups.prod k 0 = 0)

private theorem backLanes_mul (a r : ℕ → C.F) (k l : ℕ) :
    backLanes a r k l * a l = r l * acrossLanes a k l := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [backLanes, ih, acrossLanes]; ring

private theorem acrossLanes_eq (a : ℕ → C.F) (k : ℕ) :
    ∃ g : ℕ → C.F, ∀ l, acrossLanes a k l = g (l >>> k) := by
  induction k with
  | zero => exact ⟨a, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨fun y => g (2 * y) * g (2 * y + 1), fun l => ?_⟩
    have : 2 ^ k >>> k = 1 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_self (by positivity)]
    simp only [acrossLanes, hg, Nat.shiftRight_xor_distrib, this, Nat.shiftRight_succ]
    generalize l >>> k = x
    have h1 : (x ^^^ 1) / 2 = x / 2 := by simp [Nat.xor_div_two]
    have h2 : (x ^^^ 1) % 2 = 1 ↔ x % 2 ≠ 1 := by simp [Nat.xor_mod_two_eq_one]
    by_cases h : x % 2 = 1
    · rw [mul_comm, show 2 * (x / 2) = x ^^^ 1 by omega, show (x ^^^ 1) + 1 = x by omega]
    · rw [show 2 * (x / 2) = x by omega, show x + 1 = x ^^^ 1 by omega]

private theorem batchGo_lane {inv : (ℕ → C.F) → ℕ → C.F} {l : ℕ} {acc : ℕ → C.F} {xs : List (ℕ → C.F)}
    (h : inv (acc * xs.prod) l * (acc * xs.prod) l = 1) : (Limbs.batchGo inv acc xs).1 l * acc l = 1 ∧
      ∀ g (hg : g < xs.length), (Limbs.batchGo inv acc xs).2.getD g 0 l * xs[g] l = 1 := by
  induction xs generalizing acc with
  | nil => simpa [Limbs.batchGo] using h
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (acc := acc * x) (by simpa only [List.prod_cons, mul_assoc] using h)
    simp only [Limbs.batchGo, Pi.mul_apply] at h1 ⊢
    refine ⟨by linear_combination h1, fun g hg => ?_⟩
    cases g with
    | zero => simpa only [List.getD_cons_zero, List.getElem_cons_zero, Pi.mul_apply, mul_assoc] using h1
    | succ g => exact h2 g (by simpa using hg)

/-- STATUS: Montgomery's trick in `2^k` vector lanes, with one right inversion for all lanes, gives all inverses
unless it sets its flag. -/
theorem laneInv_exact (k : ℕ) {inv : C.F → C.F} (h : ∀ x ≠ 0, inv x = x⁻¹) : InvertsMany (laneInv k inv) := by
  intro m d hz i hi
  have hk : 0 < 2 ^ k := by positivity
  simp only [laneInv, decide_eq_false_iff_not] at hz ⊢
  generalize hG : List.map _ _ = G at hz ⊢
  obtain ⟨g, hg⟩ := acrossLanes_eq G.prod k
  have hl : i / 2 ^ k < G.length := by
    rw [← hG, List.length_map, List.length_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hk, add_mul]
    have := Nat.div_mul_le_self i (2 ^ k)
    omega
  have := (batchGo_lane (inv := fun a => backLanes a (fun _ => inv (acrossLanes a k 0)) k)
    (l := i % 2 ^ k) (acc := 1) (xs := G) (by
      rw [one_mul, backLanes_mul, h _ hz, hg (i % _), hg 0, Nat.shiftRight_eq_zero _ _ (Nat.mod_lt _ hk),
        Nat.zero_shiftRight]
      exact inv_mul_cancel₀ (by simpa [hg] using hz))).2 _ hl
  have e : G[i / 2 ^ k] (i % 2 ^ k) = d i := by subst hG; simp [Nat.div_add_mod, hi]
  rw [e] at this
  exact ⟨right_ne_zero_of_mul_eq_one this, eq_inv_of_mul_eq_one_left this⟩

/-- STATUS: The inversion in lanes does not set its flag if no element is zero. -/
theorem laneInv_flag (k : ℕ) (inv : C.F → C.F) {m : ℕ} {d : ℕ → C.F} (h : ∀ i < m, d i ≠ 0) :
    (laneInv k inv m d).2 = false := by
  have across {a : ℕ → C.F} (ha : ∀ l, a l ≠ 0) (k l) : acrossLanes a k l ≠ 0 := by
    induction k generalizing l with
    | zero => exact ha l
    | succ k ih => exact mul_ne_zero (ih _) (ih _)
  refine decide_eq_false (across (fun l => ?_) _ _)
  rw [Pi.list_prod_apply, List.map_map]
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨g, -, e⟩ := List.mem_map.1 h0
  simp only [Function.comp] at e
  split at e
  exacts [h _ ‹_› e, one_ne_zero e]

/-- The pair of the point, or of its negative. -/
def signed (p : Aff C) (minus : Bool) : Aff C := (p.1, if minus then 0 - p.2 else p.2)

theorem signed_ok {P : C.Point} {p : Aff C} (h : IsAff P p.1 p.2) (minus : Bool) :
    IsAff (sgn minus • P) (signed p minus).1 (signed p minus).2 := by
  cases minus
  · simpa [sgn, signed] using h
  · simpa [sgn, signed] using h.neg

/-! ## Jobs on a memory of rows -/

variable (o : AffOps C)

/-- Numbered affine points (rows of memory, or the columns of a batch) and the flag. -/
abbrev Rows (C : Curve) := (ℕ → Aff C) × Bool

/-- Writes, one after another. -/
def store (mem : ℕ → Aff C) (w : List (ℕ × Aff C)) : ℕ → Aff C :=
  w.foldl (fun m x => Function.update m x.1 x.2) mem

/-- All operands are read, then all results are written. -/
def runTurn (L : List Job) (s : Rows C) : Rows C :=
  if L.length = 0 then s else
    let r := o.both L.length (fun i => s.1 (L.getD i default).s) fun i => s.1 (L.getD i default).t
    (store s.1 ((List.range L.length).flatMap fun i =>
      [((L.getD i default).plus, r.1 i), ((L.getD i default).minus, r.2.1 i)]), s.2 || r.2.2)

/-- A list in two turns of at most `chunk` jobs. -/
def runList (chunk : ℕ) (s : Rows C) (L : List Job) : Rows C :=
  runTurn o ((L.drop chunk).take chunk) (runTurn o (L.take chunk) s)

/-- A list in vector lanes: the inverses for all jobs are made first; then, for `N` jobs at a time, the
operands are read again and the sums and the differences are written. -/
def runLanes (many : ℕ → (ℕ → C.F) → (ℕ → C.F) × Bool) (N : ℕ) (s : Rows C) (L : List Job) : Rows C :=
  if L.length = 0 then s else
    let job := fun i => L.getD i default
    let u := many L.length fun i => (s.1 (job i).t).1 - (s.1 (job i).s).1
    ((List.range (L.length / N)).foldl (fun mem g =>
      let p := fun l => mem (job (N * g + l)).s
      let q := fun l => mem (job (N * g + l)).t
      store mem (((List.range N).map fun l => ((job (N * g + l)).plus,
          fromSlope (u.1 (N * g + l) * ((q l).2 - (p l).2)) (p l) (q l).1)) ++
        (List.range N).map fun l => ((job (N * g + l)).minus,
          fromSlope (-(u.1 (N * g + l) * ((p l).2 + (q l).2))) (p l) (q l).1))) s.1, s.2 || u.2)

/-- The tables: each first point is copied to entry 0, then the four lists are run. -/
def makeTables (run : Rows C → List Job → Rows C) (q : ℕ) (sizes : ℕ → ℕ) (mem : ℕ → Aff C) : Rows C :=
  ((List.range 4).map (allJobs q sizes)).foldl run
    (store mem ((List.range (2 * q)).map fun t => (128 * t, mem (256 * q + 8 * t))), false)

private theorem store_ok {Q : Aff C → Prop} {r : ℕ} {w : List (ℕ × Aff C)} {mem : ℕ → Aff C}
    (h : ∀ x ∈ w, x.1 = r → Q x.2) (h' : (∃ x ∈ w, x.1 = r) ∨ Q (mem r)) : Q (store mem w r) := by
  induction w generalizing mem with
  | nil => simpa [store] using h'
  | cons x w ih =>
    refine ih (mem := Function.update mem x.1 x.2) (fun y hy => h y (List.mem_cons_of_mem _ hy)) ?_
    by_cases e : x.1 = r
    · exact .inr (by rw [← e, Function.update_self]; exact h x List.mem_cons_self e)
    · rw [Function.update_of_ne (Ne.symm e)]
      exact h'.imp_left fun ⟨y, hy, ey⟩ =>
        ⟨y, (List.mem_cons.1 hy).resolve_left fun e' => e (e' ▸ ey), ey⟩

/-- The operands of the job are points, and what it writes to row `r` is `P`. -/
def Gives (mem : ℕ → Aff C) (r : ℕ) (P : C.Point) (j : Job) : Prop :=
  ∃ A B, IsAff A (mem j.s).1 (mem j.s).2 ∧ IsAff B (mem j.t).1 (mem j.t).2 ∧
    (j.plus = r → P = A + B) ∧ (j.minus = r → P = A - B)

/-- The job writes to row `r`. -/
def Job.writes (j : Job) (r : ℕ) : Prop := j.plus = r ∨ j.minus = r

private theorem getD_mem {L : List Job} {i : ℕ} (hi : i < L.length) : L.getD i default ∈ L := by
  simp [hi]

/-- If the operands of all jobs are points in `s`, a row below `bound` holds in `s'` the point that the jobs
writing to it agree on, and keeps its point if none writes. -/
def DoesJobs (bound : ℕ) (L : List Job) (s s' : ℕ → Aff C) : Prop :=
  ∀ r < bound, ∀ P, (∀ j ∈ L, Gives s r P j) → ((∃ j ∈ L, j.writes r) ∨ IsAff P (s r).1 (s r).2) →
    IsAff P (s' r).1 (s' r).2

/-- One turn as a relation: results that are right if the operands are points are written in order. -/
def Turn (L : List Job) (s s' : ℕ → Aff C) : Prop :=
  ∃ p q : ℕ → Aff C, s' = store s ((List.range L.length).flatMap fun i =>
      [((L.getD i default).plus, p i), ((L.getD i default).minus, q i)]) ∧
    ∀ P Q, AllAff L.length P (fun i => s (L.getD i default).s) →
      AllAff L.length Q (fun i => s (L.getD i default).t) →
      AllAff L.length (fun i => P i + Q i) p ∧ AllAff L.length (fun i => P i - Q i) q

private theorem Turn.keep {L : List Job} {s s' : ℕ → Aff C} (ht : Turn L s s') {r : ℕ}
    (h : ∀ j ∈ L, ¬ j.writes r) : s' r = s r := by
  obtain ⟨p, q, rfl, -⟩ := ht
  refine store_ok (Q := (· = s r)) (fun x hx e => ?_) (.inr rfl)
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨i, hi, rfl | rfl⟩ := hx
  exacts [absurd (.inl e) (h _ (getD_mem hi)), absurd (.inr e) (h _ (getD_mem hi))]

private theorem Turn.does {L : List Job} {s s' : ℕ → Aff C} (ht : Turn L s s') (b : ℕ) :
    DoesJobs b L s s' := by
  obtain ⟨p, q, rfl, ht⟩ := ht
  intro r _ P h h'
  choose! A B hA hB h1 h2 using h
  obtain ⟨e1, e2⟩ := ht (fun i => A (L.getD i default)) (fun i => B (L.getD i default))
    (fun i hi => hA _ (getD_mem hi)) fun i hi => hB _ (getD_mem hi)
  refine store_ok (Q := fun p => IsAff P p.1 p.2) (fun x hx e => ?_) (h'.imp_left ?_)
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨i, hi, rfl | rfl⟩ := hx
    exacts [h1 _ (getD_mem hi) e ▸ e1 i hi, h2 _ (getD_mem hi) e ▸ e2 i hi]
  · rintro ⟨j, hj, hw⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    rcases hw with hw | hw
    exacts [⟨_, ⟨i, hi, .inl rfl⟩, by simpa [hi] using hw⟩, ⟨_, ⟨i, hi, .inr rfl⟩, by simpa [hi] using hw⟩]

private theorem runTurn_ok {L : List Job} {s : Rows C} (hz : (runTurn o L s).2 = false) :
    s.2 = false ∧ Turn L s.1 (runTurn o L s).1 := by
  unfold runTurn at hz ⊢
  split
  · rename_i e
    rw [ite_eq_left e] at hz
    exact ⟨hz, s.1, s.1, by simp [e, store], fun _ _ _ _ => e ▸ ⟨nofun, nofun⟩⟩
  rename_i e
  rw [ite_eq_right e, Bool.or_eq_false_iff] at hz
  exact ⟨hz.1, _, _, rfl, fun _ _ hP hQ => o.both_exact hP hQ hz.2⟩

private theorem two_turns {c : ℕ} {L : List Job} {s s' s'' : ℕ → Aff C} (h1 : Turn (L.take c) s s')
    (h2 : Turn ((L.drop c).take c) s' s'')
    (hL : L.length ≤ c ∨ L.length ≤ 2 * c ∧ ∀ j ∈ L, ∀ k ∈ L, ¬ j.writes k.s ∧ ¬ j.writes k.t) (b : ℕ) :
    DoesJobs b L s s'' := by
  intro r hr P h h'
  rcases hL with hL | ⟨hL, hd⟩
  · rw [List.drop_eq_nil_of_le hL, List.take_nil] at h2
    rw [List.take_of_length_le hL] at h1
    rw [h2.keep nofun]
    exact h1.does b r hr P h h'
  rw [List.take_of_length_le (l := L.drop c) (by rw [List.length_drop]; omega)] at h2
  refine h2.does b r hr P (fun k hk => ?_) ?_
  · have hk := List.mem_of_mem_drop hk
    unfold Gives
    rw [h1.keep fun j hj => (hd j (List.mem_of_mem_take hj) k hk).1,
      h1.keep fun j hj => (hd j (List.mem_of_mem_take hj) k hk).2]
    exact h k hk
  · have one := h1.does b r hr P fun j hj => h j (List.mem_of_mem_take hj)
    rcases h' with ⟨j, hj, hw⟩ | h'
    · rw [← List.take_append_drop c L, List.mem_append] at hj
      exact hj.symm.imp (⟨j, ·, hw⟩) fun hj => one (.inl ⟨j, hj, hw⟩)
    · exact .inr (one (.inr h'))

private theorem runLanes_ok {many : ℕ → (ℕ → C.F) → (ℕ → C.F) × Bool} (hm : InvertsMany many) {N : ℕ}
    {L : List Job} (hN : N ∣ L.length) {s : Rows C} (hz : (runLanes many N s L).2 = false) {r : ℕ}
    (hL : ∀ i k, i < k → k < L.length → (L.getD k default).writes r →
      ¬ (L.getD i default).writes (L.getD k default).s ∧ ¬ (L.getD i default).writes (L.getD k default).t)
    {P : C.Point} (h : ∀ j ∈ L, Gives s.1 r P j)
    (h' : (∃ j ∈ L, j.writes r) ∨ IsAff P (s.1 r).1 (s.1 r).2) :
    IsAff P ((runLanes many N s L).1 r).1 ((runLanes many N s L).1 r).2 := by
  unfold runLanes at hz ⊢
  split
  · rename_i e
    obtain rfl := List.length_eq_zero_iff.1 e
    simpa using h'
  rename_i e
  rw [ite_eq_right e] at hz
  obtain ⟨G, hG⟩ := hN
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => e (by simp [hG, h0])
  have hu := fun i => hm (Bool.or_eq_false_iff.1 hz).2 (i := i)
  simp only at hu ⊢
  generalize many _ _ = u at hu
  generalize hf : (fun (mem : ℕ → Aff C) (g : ℕ) => store mem _) = f
  have key : ∀ g ≤ G, let mem := (List.range g).foldl f s.1
      (∀ a, (∀ i < N * g, ¬ (L.getD i default).writes a) → mem a = s.1 a) ∧
      ((∃ i, N * g ≤ i ∧ i < L.length ∧ (L.getD i default).writes r) ∨ IsAff P (mem r).1 (mem r).2) := by
    intro g hg
    induction g with
    | zero =>
      refine ⟨fun _ _ => rfl, h'.imp_left fun ⟨j, hj, hw⟩ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
      exact ⟨i, by omega, hi, by simpa [hi] using hw⟩
    | succ g ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hlt (l) (hl : l < N) : N * g + l < L.length := by
        have := Nat.mul_le_mul_left N hg
        rw [Nat.mul_succ] at this
        omega
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range g).foldl f s.1 = mem at h1 h2
      subst hf
      rw [Nat.mul_succ]
      refine ⟨fun a ha => store_ok (Q := (· = s.1 a)) (fun x hx e => ?_)
        (.inr (h1 a fun i hi => ha i (by omega))), ?_⟩
      · simp only [List.mem_append, List.mem_map, List.mem_range] at hx
        obtain ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ := hx
        exacts [absurd (.inl e) (ha _ (by omega)), absurd (.inr e) (ha _ (by omega))]
      by_cases later : ∃ i, N * g + N ≤ i ∧ i < L.length ∧ (L.getD i default).writes r
      · exact .inl later
      refine .inr (store_ok (Q := fun p => IsAff P p.1 p.2) (fun x hx e => ?_) (h2.imp_left ?_))
      · have same (l) (hl : l < N) (hw : (L.getD (N * g + l) default).writes r) := And.intro
          (h1 _ fun i hi => (hL i _ (by omega) (hlt l hl) hw).1)
          (h1 _ fun i hi => (hL i _ (by omega) (hlt l hl) hw).2)
        simp only [List.mem_append, List.mem_map, List.mem_range] at hx
        obtain ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ := hx <;>
          obtain ⟨A, B, hA, hB, e1, e2⟩ := h _ (getD_mem (hlt l hl)) <;>
          obtain ⟨d1, d2⟩ := hu _ (hlt l hl)
        · rw [(same l hl (.inl e)).1, (same l hl (.inl e)).2, d2, e1 e]
          exact hA.add hB (sub_ne_zero.1 d1).symm (by field_simp; ring)
        · rw [(same l hl (.inr e)).1, (same l hl (.inr e)).2, d2, e2 e, sub_eq_add_neg A]
          exact hA.add hB.neg (sub_ne_zero.1 d1).symm (by field_simp; ring)
      · rintro ⟨i, h3, h4, hw⟩
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h3
        have hl : l < N := by by_contra hl; exact later ⟨_, by omega, h4, hw⟩
        simp only [List.mem_append, List.mem_map, List.mem_range]
        rcases hw with hw | hw
        exacts [⟨_, .inl ⟨l, hl, rfl⟩, hw⟩, ⟨_, .inr ⟨l, hl, rfl⟩, hw⟩]
  rw [hG, Nat.mul_div_cancel_left _ hN]
  exact (key G le_rfl).2.resolve_left fun ⟨i, h1, h2, _⟩ => by omega

/-! ## What the slots of a table hold -/

/-- The coefficients of `P₀, …, P₇` in place `r` before list `l`, if the place has been filled. -/
private def held (size : ℕ) : (l r : ℕ) → Option (Fin 8 → ℤ)
  | 0, r =>
    if r = 0 ∧ 0 < size then some (Pi.single 0 1)
    else if 128 ≤ r ∧ r < 128 + size then some fun i => if 128 + i = r then 1 else 0 else none
  | l + 1, r =>
    match (tableJobs size l).find? fun j => j.plus = r ∨ j.minus = r with
    | some j => Option.map₂ (if j.plus = r then (· + ·) else (· - ·)) (held size l j.s) (held size l j.t)
    | none => held size l r

private theorem jobs_fit : ∀ size < 9, ∀ l < 4, ∀ j ∈ tableJobs size l,
    (j.s < 152 ∧ j.t < 152 ∧ j.plus < 152 ∧ j.minus < 152) ∧
    (held size l j.s).isSome ∧ (held size l j.t).isSome ∧
    held size (l + 1) j.plus = Option.map₂ (· + ·) (held size l j.s) (held size l j.t) ∧
    held size (l + 1) j.minus = Option.map₂ (· - ·) (held size l j.s) (held size l j.t) := by
  decide +kernel

private theorem jobs_count : ∀ size < 9, (∀ l < 3, (tableJobs size l).length ≤ 2 ^ (l + 1)) ∧
    (tableJobs size 3).length ≤ 64 ∧
    ∀ j ∈ tableJobs size 3, 128 ≤ j.s ∧ 128 ≤ j.t ∧ j.plus < 128 ∧ j.minus < 128 := by
  decide +kernel

private theorem held_last : ∀ size < 9, 0 < size → ∀ e < 2 ^ (size - 1), held size 4 e =
    some fun i : Fin 8 => if i = 0 then 1 else if i < size then sgn (e.testBit (i - 1)) else 0 := by
  decide +kernel

private theorem rowOf_inj {q t t' r r' : ℕ} (ht : t < 2 * q) (ht' : t' < 2 * q) (hr : r < 152)
    (hr' : r' < 152) (h : rowOf q t r = rowOf q t' r') : t = t' ∧ r = r' := by
  unfold rowOf at h
  split_ifs at h <;> omega

private theorem rowOf_lt {q t r : ℕ} (ht : t < 2 * q) (hr : r < 152) : rowOf q t r < 304 * q := by
  unfold rowOf
  split_ifs <;> omega

private theorem mem_allJobs {q l : ℕ} {sizes : ℕ → ℕ} {k : Job} (h : k ∈ allJobs q sizes l) :
    ∃ t < 2 * q, ∃ j ∈ tableJobs (sizes t) l, k = j.placed q t ∨
      ∃ i < 8, k = { j.placed q t with plus := 304 * q + i, minus := 304 * q + i } := by
  simp only [allJobs] at h
  generalize hL : List.flatMap _ _ = L at h
  have key (k) (hk : k ∈ L) : ∃ t < 2 * q, ∃ j ∈ tableJobs (sizes t) l, k = j.placed q t := by
    simp only [← hL, List.mem_flatMap, List.mem_range, List.mem_map] at hk
    obtain ⟨t, ht, j, hj, rfl⟩ := hk
    exact ⟨t, ht, j, hj, rfl⟩
  rcases List.mem_append.1 h with h | h
  · obtain ⟨t, ht, j, hj, e⟩ := key k h
    exact ⟨t, ht, j, hj, .inl e⟩
  · obtain ⟨i, h0, rfl⟩ := List.mem_map.1 h
    have hne : L ≠ [] := by rintro rfl; simp at h0
    obtain ⟨t, ht, j, hj, e⟩ := key _ (List.getLast_mem hne)
    refine ⟨t, ht, j, hj, .inr ⟨_, Nat.mod_lt (L.length + i) (by decide), ?_⟩⟩
    rw [← e, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]

private theorem length_allJobs {q l b : ℕ} {sizes : ℕ → ℕ}
    (h : ∀ t < 2 * q, (tableJobs (sizes t) l).length ≤ b) :
    (allJobs q sizes l).length % 8 = 0 ∧ (allJobs q sizes l).length ≤ 2 * (q * b) + 7 := by
  have : ∀ m ≤ 2 * q, ((List.range m).flatMap fun t =>
      (tableJobs (sizes t) l).map (Job.placed q t)).length ≤ m * b := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have := h m hm
      have := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        List.length_map, add_mul m 1 b, one_mul]
      omega
  have := this _ le_rfl
  simp only [allJobs, List.length_append, List.length_map, List.length_range]
  rw [Nat.mul_assoc] at this
  omega

/-- STATUS: The four lists have multiples of eight jobs, the first three at most `16 q` and the last at most
`128 q`, and all together fit into the room of `156 q + 32` words that the design has for them. -/
theorem allJobs_length {q : ℕ} {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8) :
    let n := fun l => (allJobs q sizes l).length
    (∀ l < 4, n l % 8 = 0) ∧ (∀ l < 3, n l ≤ 16 * q) ∧ n 3 ≤ 128 * q ∧
      n 0 + n 1 + n 2 + n 3 ≤ 2 * q * 78 + 32 := by
  have cnt (t) (ht : t < 2 * q) := jobs_count _ (Nat.lt_succ_of_le (hs t ht))
  have h0 := length_allJobs (b := 2) fun t ht => (cnt t ht).1 0 (by decide)
  have h1 := length_allJobs (b := 4) fun t ht => (cnt t ht).1 1 (by decide)
  have h2 := length_allJobs (b := 8) fun t ht => (cnt t ht).1 2 (by decide)
  have h3 := length_allJobs (b := 64) fun t ht => (cnt t ht).2.1
  simp only
  refine ⟨fun l hl => ?_, fun l hl => ?_, by omega, by omega⟩ <;> interval_cases l <;> omega

private def Holds (q : ℕ) (sizes : ℕ → ℕ) (P : ℕ → ℕ → C.Point) (l : ℕ) (mem : ℕ → Aff C) : Prop :=
  ∀ t < 2 * q, ∀ r < 152, ∀ v, held (sizes t) l r = some v →
    IsAff (∑ i : Fin 8, v i • P t i) (mem (rowOf q t r)).1 (mem (rowOf q t r)).2

set_option synthInstance.maxSize 512 in
/-- STATUS: In each of the four lists no job reads a row that another job writes, the jobs that fill the list up
left aside. -/
theorem jobs_independent {q l : ℕ} (hl : l < 4) {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8) :
    ((List.range (2 * q)).flatMap fun t => (tableJobs (sizes t) l).map (Job.placed q t)).Pairwise fun j k =>
      (∀ r ∈ [j.plus, j.minus], r ∉ [k.s, k.t]) ∧ ∀ r ∈ [k.plus, k.minus], r ∉ [j.s, j.t] := by
  have one : ∀ size < 9, ∀ l < 4, (tableJobs size l).Pairwise fun j k =>
      ((j.plus ≠ k.s ∧ j.plus ≠ k.t) ∧ j.minus ≠ k.s ∧ j.minus ≠ k.t) ∧
        (k.plus ≠ j.s ∧ k.plus ≠ j.t) ∧ k.minus ≠ j.s ∧ k.minus ≠ j.t := by
    decide +kernel
  have fit (t) (ht : t < 2 * q) (j) (hj) := (jobs_fit _ (Nat.lt_succ_of_le (hs t ht)) l hl j hj).1
  rw [List.pairwise_flatMap]
  refine ⟨fun t ht => ?_, List.pairwise_lt_range.imp_of_mem fun {t t'} ht ht' h x hx y hy => ?_⟩
  · have ht := List.mem_range.1 ht
    rw [List.pairwise_map]
    refine (one _ (Nat.lt_succ_of_le (hs t ht)) l hl).imp_of_mem fun {j k} hj hk h => ?_
    have h1 := fit t ht j hj
    have h2 := fit t ht k hk
    simp only [Job.placed, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      not_or]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> intro e <;>
      have := rowOf_inj ht ht (by omega) (by omega) e <;> omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    have ht := List.mem_range.1 ht
    have ht' := List.mem_range.1 ht'
    have h1 := fit t ht j hj
    have h2 := fit t' ht' k hk
    simp only [Job.placed, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_or]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> intro e <;>
      have := rowOf_inj (by assumption) (by assumption) (by omega) (by omega) e <;> omega

private theorem turns_fit {q c l : ℕ} (hc : 64 * q ≤ c) (hl : l < 4) {sizes : ℕ → ℕ}
    (hs : ∀ t < 2 * q, sizes t ≤ 8) : let L := allJobs q sizes l
    L.length ≤ c ∨ L.length ≤ 2 * c ∧ ∀ j ∈ L, ∀ k ∈ L, ¬ j.writes k.s ∧ ¬ j.writes k.t := by
  intro L
  have fit (t) (ht : t < 2 * q) := jobs_fit _ (Nat.lt_succ_of_le (hs t ht)) l hl
  have cnt (t) (ht : t < 2 * q) := jobs_count _ (Nat.lt_succ_of_le (hs t ht))
  rcases (Nat.lt_succ_iff.1 hl).lt_or_eq with hl | rfl
  · exact .inl (((allJobs_length hs).2.1 l hl).trans (by omega))
  refine .inr ⟨(allJobs_length hs).2.2.1.trans (by omega), fun j hj k hk => ?_⟩
  obtain ⟨t, ht, j, hj', ej⟩ := mem_allJobs hj
  obtain ⟨t', ht', k, hk', ek⟩ := mem_allJobs hk
  have h1 := (cnt t ht).2.2 j hj'
  have h2 := (cnt t' ht').2.2 k hk'
  have h3 := (fit t ht j hj').1
  have h4 := (fit t' ht' k hk').1
  have h5 := rowOf_lt ht' h4.1
  have h6 := rowOf_lt ht' h4.2.1
  have no {a b} (ha : a < 128) (hb : 128 ≤ b) (hb' : b < 152) : rowOf q t a ≠ rowOf q t' b :=
    fun e => by have := rowOf_inj ht ht' (by omega) hb' e; omega
  have := no h1.2.2.1 h2.1 h4.1
  have := no h1.2.2.2 h2.1 h4.1
  have := no h1.2.2.1 h2.2.1 h4.2.1
  have := no h1.2.2.2 h2.2.1 h4.2.1
  rcases ej with rfl | ⟨_, _, rfl⟩ <;> rcases ek with rfl | ⟨_, _, rfl⟩ <;>
    simp only [Job.writes, Job.placed] <;> omega

private theorem lanes_do {many : ℕ → (ℕ → C.F) → (ℕ → C.F) × Bool} (hm : InvertsMany many) {N : ℕ}
    (hN : N ∣ 8) {q l : ℕ} (hl : l < 4) {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8) {s : Rows C}
    (hz : (runLanes many N s (allJobs q sizes l)).2 = false) : s.2 = false ∧
      DoesJobs (304 * q) (allJobs q sizes l) s.1 (runLanes many N s (allJobs q sizes l)).1 := by
  refine ⟨?_, fun r hr _ => runLanes_ok hm
    (hN.trans (Nat.dvd_of_mod_eq_zero ((allJobs_length hs).1 l hl))) hz fun i k hik hk hw => ?_⟩
  · unfold runLanes at hz
    split at hz
    exacts [hz, (Bool.or_eq_false_iff.1 hz).1]
  have := List.pairwise_iff_getElem.1 (jobs_independent hl hs)
  simp only [allJobs] at hk hw ⊢
  generalize List.flatMap _ _ = U at *
  by_cases h : k < U.length
  · have e (i) (h : i < U.length) (V) : (U ++ V).getD i default = U[i] := by
      simp [List.getElem?_append_left h, h]
    rw [e _ h, e _ (hik.trans h)]
    have := (this i k (hik.trans h) h hik).1
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_or] at this
    exact ⟨not_or.2 ⟨this.1.1, this.2.1⟩, not_or.2 ⟨this.1.2, this.2.2⟩⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      List.getElem_append_right (by omega), List.getElem_map] at hw
    simp only [Job.writes, or_self] at hw
    omega

private theorem list_ok {q l : ℕ} (hl : l < 4) {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8)
    {P : ℕ → ℕ → C.Point} {s s' : ℕ → Aff C} (hd : DoesJobs (304 * q) (allJobs q sizes l) s s')
    (h : Holds q sizes P l s) : Holds q sizes P (l + 1) s' := by
  intro t ht r hr v hv
  have fit (t) (ht : t < 2 * q) := jobs_fit _ (Nat.lt_succ_of_le (hs t ht)) l hl
  refine hd _ (rowOf_lt ht hr) _ (fun k hk => ?_) ?_
  · obtain ⟨t', ht', j, hj, e⟩ := mem_allJobs hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := fit t' ht' j hj
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h3
    have hA := h t' ht' _ h1.1 a ha
    have hB := h t' ht' _ h1.2.1 b hb
    have := rowOf_lt ht hr
    rcases e with rfl | ⟨_, _, rfl⟩
    · refine ⟨_, _, hA, hB, fun e => ?_, fun e => ?_⟩
      · obtain ⟨rfl, rfl⟩ := rowOf_inj ht' ht h1.2.2.1 hr e
        rw [hv, ha, hb] at h4
        cases h4
        simp only [Pi.add_apply, add_zsmul, sum_add_distrib]
      · obtain ⟨rfl, rfl⟩ := rowOf_inj ht' ht h1.2.2.2 hr e
        rw [hv, ha, hb] at h5
        cases h5
        simp [sub_smul, sum_sub_distrib]
    · exact ⟨_, _, hA, hB, fun e => absurd e (this.trans_le le_self_add).ne',
        fun e => absurd e (this.trans_le le_self_add).ne'⟩
  · rw [held] at hv
    split at hv
    · rename_i j hj
      have := List.find?_some hj
      refine .inl ⟨j.placed q t, List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht,
        List.mem_map_of_mem (List.mem_of_find?_eq_some hj)⟩), ?_⟩
      exact (of_decide_eq_true this).imp (congrArg (rowOf q t)) (congrArg (rowOf q t))
    · exact .inr (h t ht r hr v hv)

/-- Entry `e` is `P₀ ± P₁ … ± P_(size-1)`, with minus `P_m` where bit `m - 1` of `e` is set. -/
def IsSignTable (size : ℕ) (P : ℕ → C.Point) (T : ℕ → Aff C) : Prop :=
  AllAff (2 ^ (size - 1)) (fun e => P 0 + ∑ m ∈ range (size - 1), sgn (e.testBit m) • P (m + 1)) T

/-- From `2 q` lists of at most eight points in their rows, `make` makes every table of signs, whatever the
other rows held before, or sets the flag. -/
def MakesSignTables (q : ℕ) (make : (ℕ → ℕ) → (ℕ → Aff C) → Rows C) : Prop :=
  ∀ {sizes : ℕ → ℕ} {P : ℕ → ℕ → C.Point} {mem : ℕ → Aff C}, (∀ t < 2 * q, sizes t ≤ 8) →
    (∀ t < 2 * q, AllAff (sizes t) (P t) fun i => mem (256 * q + 8 * t + i)) →
    (make sizes mem).2 = false → ∀ t < 2 * q, 0 < sizes t →
      IsSignTable (sizes t) (P t) fun e => (make sizes mem).1 (128 * t + e)

/-- STATUS: Let the points of `2 q` tables, at most eight each, be in their rows, and each first point be
copied to entry 0. Any four steps that change the rows below `304 q` as the four lists of jobs say leave
every table of signs in its rows. -/
theorem tables_of_jobs {q : ℕ} {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8) {P : ℕ → ℕ → C.Point}
    {mem : ℕ → Aff C} (h : ∀ t < 2 * q, AllAff (sizes t) (P t) fun i => mem (256 * q + 8 * t + i))
    {s : ℕ → ℕ → Aff C}
    (hs0 : s 0 = store mem ((List.range (2 * q)).map fun t => (128 * t, mem (256 * q + 8 * t))))
    (hd : ∀ l < 4, DoesJobs (304 * q) (allJobs q sizes l) (s l) (s (l + 1))) :
    ∀ t < 2 * q, 0 < sizes t → IsSignTable (sizes t) (P t) fun e => s 4 (128 * t + e) := by
  intro t ht h0
  have start : Holds q sizes P 0
      (store mem ((List.range (2 * q)).map fun t => (128 * t, mem (256 * q + 8 * t)))) := by
    intro t ht r hr v hv
    have := hs t ht
    refine store_ok (Q := fun p => IsAff _ p.1 p.2) (fun x hx e => ?_) ?_
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hx
      obtain ⟨rfl, rfl⟩ := rowOf_inj (r := 0) (List.mem_range.1 ht') ht (by omega) hr e
      simp only [held, true_and] at hv
      split_ifs at hv with h1 h2
      · cases hv
        simpa [Pi.single_apply] using h t' ht 0 h1
      · omega
    · simp only [held] at hv
      split_ifs at hv with h1 h2
      · exact .inl ⟨_, List.mem_map_of_mem (List.mem_range.2 ht), by simp [h1.1, rowOf]⟩
      · cases hv
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2.1
        have := h t ht i (by omega)
        right
        rw [rowOf, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
          sum_eq_single ⟨i, by omega⟩ (fun b _ hb => by
            beta_reduce
            rw [ite_eq_right fun e => hb (Fin.ext (by simpa using e)), zero_zsmul]) (by simp)]
        simpa using this
  have last : Holds q sizes P 4 (s 4) :=
    list_ok (by decide) hs (hd 3 (by decide)) (list_ok (by decide) hs (hd 2 (by decide))
      (list_ok (by decide) hs (hd 1 (by decide)) (list_ok (by decide) hs (hd 0 (by decide)) (hs0 ▸ start))))
  intro e he
  have h8 := hs t ht
  have he' : e < 128 := he.trans_le (Nat.pow_le_pow_right two_pos (show _ ≤ 7 by omega))
  have := last t ht e (by omega) _ (held_last _ (by omega) h0 e he)
  rw [rowOf, ite_eq_left he'] at this
  convert this using 1
  generalize sizes t = s at h0 h8
  interval_cases s <;> simp [Fin.sum_univ_succ, sum_range_succ, add_assoc]

/-- STATUS: Let the points of `2 q` tables, at most eight each, be in their rows of memory, and each first point
be copied to entry 0, and let `c ≥ 64 q`. Eight steps, two for each list of jobs (its first `c` jobs, then the
next `c`), each reading its operands before it writes its results, leave every table of signs in its rows. -/
theorem tables_rel {q c : ℕ} (hc : 64 * q ≤ c) {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8)
    {P : ℕ → ℕ → C.Point} {mem : ℕ → Aff C}
    (h : ∀ t < 2 * q, AllAff (sizes t) (P t) fun i => mem (256 * q + 8 * t + i)) {s : ℕ → ℕ → Aff C}
    (hs0 : s 0 = store mem ((List.range (2 * q)).map fun t => (128 * t, mem (256 * q + 8 * t))))
    (hd : ∀ l < 4, Turn ((allJobs q sizes l).take c) (s (2 * l)) (s (2 * l + 1)) ∧
      Turn (((allJobs q sizes l).drop c).take c) (s (2 * l + 1)) (s (2 * l + 2))) :
    ∀ t < 2 * q, 0 < sizes t → IsSignTable (sizes t) (P t) fun e => s 8 (128 * t + e) :=
  tables_of_jobs hs h (s := fun l => s (2 * l)) hs0 fun l hl =>
    two_turns (hd l hl).1 (hd l hl).2 (turns_fit hc hl hs) _

private theorem makes {q : ℕ} {run : Rows C → List Job → Rows C}
    (hrun : ∀ {l sizes s}, l < 4 → (∀ t < 2 * q, sizes t ≤ 8) → (run s (allJobs q sizes l)).2 = false →
      s.2 = false ∧ DoesJobs (304 * q) (allJobs q sizes l) s.1 (run s (allJobs q sizes l)).1) :
    MakesSignTables q (makeTables run q) := by
  intro sizes P mem hs h hz
  have h3 := hrun (l := 3) (by decide) hs hz
  have h2 := hrun (l := 2) (by decide) hs h3.1
  have h1 := hrun (l := 1) (by decide) hs h2.1
  have h0 := hrun (l := 0) (by decide) hs h1.1
  refine tables_of_jobs hs h (s := fun l => (((List.range l).map (allJobs q sizes)).foldl run (_, false)).1)
    rfl fun l hl => ?_
  interval_cases l
  exacts [h0.2, h1.2, h2.2, h3.2]

/-- STATUS: Given sums and differences that meet their contract, on at least `64 q` jobs at a time, the four
lists of jobs make from `2 q` lists of at most eight points every table of signs, whatever the other rows
held before, unless a routine gives up (as it must for a zero denominator). -/
theorem makeTables_ok {q c : ℕ} (hc : 64 * q ≤ c) : MakesSignTables q (makeTables (runList o c) q) :=
  makes fun hl hs hz =>
    have h := runTurn_ok o hz
    ⟨(runTurn_ok o h.1).1, two_turns (runTurn_ok o h.1).2 h.2 (turns_fit hc hl hs) _⟩

/-- STATUS: Given a routine that inverts many elements, the four lists of jobs in 1, 2, 4 or 8 vector lanes, where
the operands are read again after earlier jobs of the list have written their results, make from `2 q`
lists of at most eight points every table of signs, unless the inversion gives up (as it must for a zero
denominator). -/
theorem laneTables_ok {many : ℕ → (ℕ → C.F) → (ℕ → C.F) × Bool} (hm : InvertsMany many) {N : ℕ}
    (hN : N ∣ 8) (q : ℕ) : MakesSignTables q (makeTables (runLanes many N) q) :=
  makes fun hl hs hz => lanes_do hm hN hl hs hz

/-- STATUS: If `304 q + 8 ≤ 2^16`, every job of the four lists names rows below `304 q + 8`, and these are the
four fields of 16 bits of its word. -/
theorem word_fields {q l : ℕ} (hq : 304 * q + 8 ≤ 2 ^ 16) (hl : l < 4) {sizes : ℕ → ℕ}
    (hs : ∀ t < 2 * q, sizes t ≤ 8) {k : Job} (h : k ∈ allJobs q sizes l) :
    (∀ r ∈ [k.s, k.t, k.plus, k.minus], r < 304 * q + 8) ∧ k.word &&& 0xffff = k.s ∧
      k.word >>> 16 &&& 0xffff = k.t ∧ k.word >>> 32 &&& 0xffff = k.plus ∧ k.word >>> 48 = k.minus := by
  have h1 : k.s < 304 * q + 8 ∧ k.t < 304 * q + 8 ∧ k.plus < 304 * q + 8 ∧ k.minus < 304 * q + 8 := by
    obtain ⟨t, ht, j, hj, e⟩ := mem_allJobs h
    obtain ⟨a, b, c, d⟩ := (jobs_fit _ (Nat.lt_succ_of_le (hs t ht)) l hl j hj).1
    have := And.intro (And.intro (rowOf_lt ht a) (rowOf_lt ht b)) (And.intro (rowOf_lt ht c) (rowOf_lt ht d))
    rcases e with rfl | ⟨_, _, rfl⟩ <;> simp only [Job.placed] <;> omega
  have or {a b i : ℕ} (h : a < 2 ^ i) : a ||| b <<< i = a + b * 2 ^ i := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, add_comm]
  have e : k.word = k.s + k.t * 2 ^ 16 + k.plus * 2 ^ 32 + k.minus * 2 ^ 48 := by
    rw [Job.word, or (a := k.s) (by omega), or (i := 32) (by omega), or (by omega)]
  refine ⟨by simpa using h1, ?_⟩
  simp only [e, show 0xffff = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  omega

/-- A table of signs for two points. -/
example {P Q : C.Point} (h : P + Q ≠ 0) (h' : P - Q ≠ 0) :
    ∃ T, IsSignTable 2 (fun i => if i = 0 then P else Q) T := by
  obtain ⟨x, y, a⟩ := exists_isAff h
  obtain ⟨x', y', a'⟩ := exists_isAff h'
  refine ⟨fun e => if e = 0 then (x, y) else (x', y'), fun e he => ?_⟩
  interval_cases e
  · simpa [sgn] using a
  · simpa [sgn, sub_eq_add_neg] using a'

/-! ## The choice of an entry -/

theorem testBit_fromBits (f : ℕ → Bool) (k i : ℕ) : (fromBits f k).testBit i = (i < k && f i) := by
  induction k generalizing f i with
  | zero => simp [fromBits]
  | succ k ih =>
    have : (f 0).toNat < 2 := by cases f 0 <;> decide
    cases i with
    | zero => rw [fromBits, Nat.testBit_zero]; cases f 0 <;> simp [Nat.add_mod]
    | succ i =>
      rw [fromBits, Nat.testBit_succ, show (2 * _ + _) / 2 = fromBits (fun i => f (i + 1)) k by omega, ih]
      simp

theorem entryOf_lt (size : ℕ) (u : ℕ → Bool) : entryOf size u < 2 ^ (size - 1) :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by simp [entryOf, testBit_fromBits]; omega

/-- The point `Σ ± P_m` with plus where `u m`: an entry of the table, or its negative. -/
def pick (T : ℕ → Aff C) (size : ℕ) (u : ℕ → Bool) : Aff C := signed (T (entryOf size u)) !u 0

/-- STATUS: The choice from a table of signs for one to eight points gives their sum with the signs asked
for. -/
theorem pick_ok {size : ℕ} (h0 : 0 < size) (h8 : size ≤ 8) {P : ℕ → C.Point} {T : ℕ → Aff C}
    (hT : IsSignTable size P T) (u : ℕ → Bool) :
    IsAff (∑ m ∈ range size, sgn (!u m) • P m) (pick T size u).1 (pick T size u).2 := by
  have he := entryOf_lt size u
  obtain ⟨s, rfl⟩ : ∃ s, size = s + 1 := ⟨size - 1, by omega⟩
  unfold pick
  convert signed_ok (hT _ he) (!u 0) using 1
  beta_reduce
  rw [sum_range_succ', zsmul_add, add_comm, smul_sum]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have := mem_range.1 hm
  rw [entryOf, testBit_fromBits, decide_eq_true (by omega), decide_eq_true (by omega)]
  cases u 0 <;> cases u (m + 1) <;> simp [sgn]

/-- STATUS: For `K < 2^b` the signs that the plan reads off `K` are the odd digits of width one of
`K ||| 1`. -/
theorem columnDigit_one {b K i : ℕ} (hK : K < 2 ^ b) (hi : i < b) :
    columnDigit K (fun _ => 1) (b - 1) i = sgn (!plusSign b K i) := by
  have e1 (w : ℕ) : w ||| 1 = 2 * (w / 2) + 1 := by
    have h1 : (w ||| 1) / 2 = w / 2 := by simp [Nat.or_div_two]
    have h2 : (w ||| 1) % 2 = 1 := by simp [Nat.or_mod_two_eq_one]
    omega
  simp only [columnDigit, columnDigitFrom, position_const, zero_add, one_mul, oddDigit, oddPrefix, e1,
    plusSign, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_shiftRight]
  split
  · rw [decide_eq_false (by omega), Bool.or_false, add_comm 1 i, ← Nat.testBit_shiftRight,
      Nat.testBit_eq_decide_div_mod_eq]
    generalize K >>> i = w
    by_cases h : w / 2 ^ 1 % 2 = 1 <;> simp only [h, sgn] <;> simp <;> omega
  · have : K >>> (b - 1) < 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ',
        Nat.sub_add_cancel (by omega)]
      exact hK
    rw [decide_eq_true (by omega), Bool.or_true, Nat.div_eq_of_lt this]
    rfl

/-! ## Rows that are read have been written

In vector lanes a column that gets no entry still reads row 0 and drops it; `liveRows` holds row 0 for
`q > 0`. -/

/-- The rows that have been written before list `l`: the `16 q` slots for points (zeros where there is no
point), a copy of the first slot of each table at its entry 0, and results of earlier lists. -/
def liveRows (q : ℕ) (L : ℕ → List Job) : (l r : ℕ) → Prop
  | 0, r => 256 * q ≤ r ∧ r < 272 * q ∨ r % 128 = 0 ∧ r < 256 * q
  | l + 1, r => liveRows q L l r ∨ ∃ j ∈ L l, r = j.plus ∨ r = j.minus

private theorem live_of_held {q t : ℕ} {sizes : ℕ → ℕ} (ht : t < 2 * q) (h8 : sizes t ≤ 8) {l r : ℕ}
    (h : (held (sizes t) l r).isSome) : liveRows q (allJobs q sizes) l (rowOf q t r) := by
  induction l with
  | zero =>
    simp only [held] at h
    simp only [liveRows, rowOf]
    split_ifs at h ⊢ <;> first | omega | cases h
  | succ l ih =>
    rw [held] at h
    split at h
    · rename_i j hj
      refine .inr ⟨j.placed q t, List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht,
        List.mem_map_of_mem (List.mem_of_find?_eq_some hj)⟩), ?_⟩
      have := List.find?_some hj
      exact (of_decide_eq_true this).imp (congrArg (rowOf q t) ·.symm) (congrArg (rowOf q t) ·.symm)
    · exact .inl (ih h)

/-- STATUS: Every job of the four lists reads only rows that have been written: the `16 q` slots for points,
the copies at entry 0 of the tables, or results of earlier lists. -/
theorem jobs_live {q l : ℕ} (hl : l < 4) {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8) {j : Job}
    (h : j ∈ allJobs q sizes l) :
    liveRows q (allJobs q sizes) l j.s ∧ liveRows q (allJobs q sizes) l j.t := by
  obtain ⟨t, ht, k, hk, e⟩ := mem_allJobs h
  obtain ⟨-, h2, h3, -⟩ := jobs_fit _ (Nat.lt_succ_of_le (hs t ht)) l hl k hk
  rcases e with rfl | ⟨_, _, rfl⟩ <;> exact ⟨live_of_held ht (hs t ht) h2, live_of_held ht (hs t ht) h3⟩

/-- As `liveRows`, without the slots of points that are not there and the first entries of empty tables. -/
def filledRows (q : ℕ) (sizes : ℕ → ℕ) : (l r : ℕ) → Prop
  | 0, r => ∃ t < 2 * q, (∃ m < sizes t, r = 256 * q + 8 * t + m) ∨ 0 < sizes t ∧ r = 128 * t
  | l + 1, r => filledRows q sizes l r ∨ ∃ j ∈ allJobs q sizes l, r = j.plus ∨ r = j.minus

private theorem filled_of_held {q t : ℕ} {sizes : ℕ → ℕ} (ht : t < 2 * q) (h8 : sizes t ≤ 8) {l r : ℕ}
    (h : (held (sizes t) l r).isSome) : filledRows q sizes l (rowOf q t r) := by
  induction l with
  | zero =>
    simp only [held] at h
    refine ⟨t, ht, ?_⟩
    split_ifs at h with h1 h2
    · exact .inr ⟨h1.2, by simp [h1.1, rowOf]⟩
    · exact .inl ⟨r - 128, by omega, by rw [rowOf, ite_eq_right (by omega), ite_eq_left (by omega)]⟩
    · cases h
  | succ l ih =>
    rw [held] at h
    split at h
    · rename_i j hj
      refine .inr ⟨j.placed q t, List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht,
        List.mem_map_of_mem (List.mem_of_find?_eq_some hj)⟩), ?_⟩
      have := List.find?_some hj
      exact (of_decide_eq_true this).imp (congrArg (rowOf q t) ·.symm) (congrArg (rowOf q t) ·.symm)
    · exact .inl (ih h)

/-- STATUS: Every job of the four lists reads only the rows of points that are there, the first entries of
tables that have points, or results of earlier lists. -/
theorem jobs_filled {q l : ℕ} (hl : l < 4) {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8) {j : Job}
    (h : j ∈ allJobs q sizes l) : filledRows q sizes l j.s ∧ filledRows q sizes l j.t := by
  obtain ⟨t, ht, k, hk, e⟩ := mem_allJobs h
  obtain ⟨-, h2, h3, -⟩ := jobs_fit _ (Nat.lt_succ_of_le (hs t ht)) l hl k hk
  rcases e with rfl | ⟨_, _, rfl⟩ <;> exact ⟨filled_of_held ht (hs t ht) h2, filled_of_held ht (hs t ht) h3⟩

/-- The place of an eighth point is never filled in a table of seven. -/
example : ∀ l ≤ 4, ¬ filledRows 3 (fun _ => 7) l (256 * 3 + 7) := by
  intro l hl
  induction l with
  | zero => rintro ⟨t, ht, ⟨m, hm : m < 7, h⟩ | ⟨-, h⟩⟩ <;> omega
  | succ l ih =>
    rintro (h | h)
    · exact ih (by omega) h
    · have : l < 4 := by omega
      revert h; interval_cases l <;> decide +kernel

/-- STATUS: Every entry that is chosen from a table with points has been written. -/
theorem entries_live {q t : ℕ} {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8) (ht : t < 2 * q)
    (h0 : 0 < sizes t) (u : ℕ → Bool) : liveRows q (allJobs q sizes) 4 (128 * t + entryOf (sizes t) u) := by
  have h8 := hs t ht
  have he := entryOf_lt (sizes t) u
  have := live_of_held (l := 4) (r := entryOf (sizes t) u) ht h8 (by rw [held_last _ (by omega) h0 _ he]; rfl)
  have he' : entryOf (sizes t) u < 128 := he.trans_le (Nat.pow_le_pow_right two_pos (show _ ≤ 7 by omega))
  rwa [rowOf, ite_eq_left he'] at this

/-- STATUS: Two jobs among the same eight of a list write their sums to different rows, and their differences
too. -/
theorem jobs_apart {q l : ℕ} (hl : l < 4) {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8) {i k : ℕ}
    (hik : i < k) (hk : k < (allJobs q sizes l).length) (h8 : i / 8 = k / 8) :
    let L := allJobs q sizes l
    (L.getD i default).plus ≠ (L.getD k default).plus ∧ (L.getD i default).minus ≠ (L.getD k default).minus := by
  have one : ∀ size < 9, ∀ l < 4, (tableJobs size l).Pairwise fun j k =>
      j.plus ≠ k.plus ∧ j.minus ≠ k.minus := by decide +kernel
  have fit (t) (ht : t < 2 * q) (j) (hj) := (jobs_fit _ (Nat.lt_succ_of_le (hs t ht)) l hl j hj).1
  have real : ((List.range (2 * q)).flatMap fun t => (tableJobs (sizes t) l).map (Job.placed q t)).Pairwise
      fun j k => j.plus ≠ k.plus ∧ j.minus ≠ k.minus := by
    rw [List.pairwise_flatMap]
    refine ⟨fun t ht => ?_, List.pairwise_lt_range.imp_of_mem fun {t t'} ht ht' h x hx y hy => ?_⟩
    · have ht := List.mem_range.1 ht
      rw [List.pairwise_map]
      refine (one _ (Nat.lt_succ_of_le (hs t ht)) l hl).imp_of_mem fun {j k} hj hk h => ?_
      have h1 := fit t ht j hj
      have h2 := fit t ht k hk
      exact ⟨fun e => h.1 (rowOf_inj ht ht h1.2.2.1 h2.2.2.1 e).2,
        fun e => h.2 (rowOf_inj ht ht h1.2.2.2 h2.2.2.2 e).2⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
      have ht := List.mem_range.1 ht
      have ht' := List.mem_range.1 ht'
      have h1 := fit t ht j hj
      have h2 := fit t' ht' k hk
      exact ⟨fun e => h.ne (rowOf_inj ht ht' h1.2.2.1 h2.2.2.1 e).1,
        fun e => h.ne (rowOf_inj ht ht' h1.2.2.2 h2.2.2.2 e).1⟩
  have low : ∀ j ∈ (List.range (2 * q)).flatMap fun t => (tableJobs (sizes t) l).map (Job.placed q t),
      j.plus < 304 * q ∧ j.minus < 304 * q := fun j hj => by
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hj
    obtain ⟨t, ht, k, hk, rfl⟩ := hj
    exact ⟨rowOf_lt ht (fit t ht k hk).2.2.1, rowOf_lt ht (fit t ht k hk).2.2.2⟩
  simp only [allJobs] at hk ⊢
  generalize List.flatMap _ _ = U at *
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem (hik.trans hk), Option.getD_some, List.getElem_append]
  split_ifs with h1 h2 h2
  · exact List.pairwise_iff_getElem.1 real i k h1 h2 hik
  · have := low _ (List.getElem_mem h1)
    simp only [List.getElem_map]
    omega
  · omega
  · simp only [List.getElem_map, List.getElem_range]
    omega

end NistP.Vartime
