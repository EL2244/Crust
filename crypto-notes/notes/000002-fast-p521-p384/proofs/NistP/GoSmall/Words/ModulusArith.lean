import NistP.GoSmall.Words.ModulusEval
import NistP.GoSmall.Words.Spec
/-! # What the specifications say of numbers -/
namespace NistP.GoSmall.Words.Modulus
open Isa NistP.Arith NistP.Cert.Inv NistP.Inversion
set_option maxHeartbeats 400000
set_option exponentiation.threshold 700

theorem num_succ' (b : Nat) (v : Nat → Int) (s : Nat) : ∀ n, num b v s (n + 1) = v s + 2 ^ b * num b v (s + 1) n
  | 0 => by simp [num]
  | n + 1 => by rw [num, num_succ' b v s n, num, show s + 1 + n = s + (n + 1) by omega]; ring

theorem num_shift {b s n : Nat} {x y : List W} {f : List W → Nat → Int} (hf : f = uAt ∨ f = sAt) (h : x.length = s) :
    num b (f (x ++ y)) s n = num b (f y) 0 n :=
  num_congr fun i _ => by rcases hf with rfl | rfl <;> simp [uAt, sAt, List.getElem?_append_right, h]

theorem num_left {b n : Nat} {x y : List W} {f : List W → Nat → Int} (hf : f = uAt ∨ f = sAt) (h : n ≤ x.length) :
    num b (f (x ++ y)) 0 n = num b (f x) 0 n :=
  num_congr fun i hi => by rcases hf with rfl | rfl <;> simp [uAt, sAt, List.getElem?_append_left (show i < x.length by omega)]

theorem val_num (b : Nat) : ∀ x : List W, (val b x : Int) = num b (uAt x) 0 x.length
  | [] => rfl
  | w :: r => by
    have := num_shift (b := b) (n := r.length) (x := [w]) (y := r) (.inl rfl) rfl
    rw [List.length_cons, num_succ', val, Nat.cast_add, Nat.cast_mul, val_num b r, ← this]
    simp [uAt]

theorem uAt_lt (x : List W) (i : Nat) : 0 ≤ uAt x i ∧ uAt x i < 2 ^ 64 := by have := (x.getD i 0).isLt; unfold uAt; omega

theorem num_nonneg (x : List W) (b s n : Nat) : 0 ≤ num b (uAt x) s n := by
  induction n with
  | zero => simp [num]
  | succ n ih => have := (uAt_lt x (s + n)).1; simp only [num]; positivity

/-- Word `i` times `2^(64 i)` is at most the number in the first `n` words, for `i < n`. -/
theorem word_le (x : List W) {i n : Nat} (h : i < n) : uAt x i * 2 ^ (64 * i) ≤ num 64 (uAt x) 0 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := (uAt_lt x (0 + n)).1
    have := num_nonneg x 64 0 n
    have : 0 ≤ uAt x (0 + n) * 2 ^ (64 * n) := by positivity
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have := ih h; simp only [num]; omega
    · simp only [num, Nat.zero_add] at *; omega

theorem num_short (x : List W) {w : Nat} : ∀ {n}, w ≤ n → num 64 (uAt x) 0 n < 2 ^ (64 * w) → num 64 (uAt x) 0 w = num 64 (uAt x) 0 n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ n hn ih =>
    intro h
    have a := word_le x (Nat.lt_succ_self n)
    have b := (uAt_lt x n).1
    have p : (2 : Int) ^ (64 * w) ≤ 2 ^ (64 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    have q : (0 : Int) < 2 ^ (64 * w) := by positivity
    have z : uAt x n = 0 := by by_contra c; nlinarith [show 1 ≤ uAt x n by omega]
    simp only [num, Nat.zero_add, z, zero_mul, add_zero] at h ⊢
    exact ih h

/-! ## Sides without signs -/

def unsigned (s : Side) : Bool :=
  s.words.all (fun e => e.2.lo == 0 && decide (e.1 < vbase) && s.words.get e.1 == e.2) && s.rels.isEmpty && s.dvds.isEmpty &&
    (s.elems ++ s.sums.map (·.1)).all (·.all fun e => decide (e.1 < vbase))

theorem int_u {s : Side} (h : unsigned s = true) (x : List W) {i : Nat} (hi : i < vbase) : s.words.int x i = uAt x i := by
  simp only [unsigned, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have : (s.words.get i).lo = 0 := by
    unfold Ranges.get
    cases e : s.words.lookup i with
    | none => rfl
    | some r => exact (h.1.1.1 _ (mem_of_lookup e)).1.1
  have := (x.getD i 0).isLt
  rw [Ranges.int_lt _ _ hi, dec, ‹(s.words.get i).lo = 0›, uAt]; omega

theorem val_u {s : Side} (h : unsigned s = true) (x : List W) {e : Fe} (he : e ∈ s.elems ++ s.sums.map (·.1)) : e.val s.words x = valWith (uAt x) e := by
  rw [val_eq]
  refine valWith_congr fun a ha => int_u h x ?_
  simp only [unsigned, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2 e he a ha

theorem inRange_u {s : Side} (h : unsigned s = true) (x : List W) : s.InRange x ↔
    (∀ e ∈ s.words, uAt x e.1 ≤ e.2.hi) ∧ ∀ e ∈ s.sums, e.2.lo ≤ valWith (uAt x) e.1 ∧ valWith (uAt x) e.1 ≤ e.2.hi := by
  have h' := h
  simp only [unsigned, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at h'
  simp only [Side.InRange, h'.1.1.2, h'.1.2, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine and_congr (forall₂_congr fun e he => ?_) (forall₂_congr fun e he => ?_)
  · rw [int_u h x (h'.1.1.1 e he).1.2, (h'.1.1.1 e he).2]
  · rw [val_u h x (List.mem_append_right _ (List.mem_map_of_mem he))]

theorem vals_u {s : Side} (h : unsigned s = true) (x : List W) : s.vals x = s.elems.map (valWith (uAt x)) :=
  List.map_congr_left fun _ he => val_u h x (List.mem_append_left _ he)

variable {f : List W → List W} {P Q : List W → Prop}

macro "prog_at " h:ident : tactic => `(tactic|
  simp [side, Slp.eval, Slp.runLines, Expr.eval, comb, valWith, valWith_limbs, -mul_eq_mul_left_iff] at $h:ident)

theorem sum_fact (h : sum.Holds f P) (x : List W) :
    (2 : Int) ^ 576 ∣ num 64 (uAt (f x)) 0 9 - (num 64 (uAt x) 0 9 + num 64 (uAt x) 9 9) := by
  obtain ⟨-, -, c⟩ := h x ((inRange_u (by decide +kernel) x).2 (by simp [sum, side]))
  have c := Congr.at c 0
  rw [vals_u (by decide +kernel), vals_u (by decide +kernel)] at c
  unfold sum at c; prog_at c; exact_mod_cast c

theorem diff_fact (h : diff.Holds f P) (x : List W) :
    uAt (f x) 9 ≤ 1 ∧ num 64 (uAt (f x)) 0 9 - 2 ^ 576 * uAt (f x) 9 = num 64 (uAt x) 0 9 - num 64 (uAt x) 9 9 := by
  obtain ⟨-, r, c⟩ := h x ((inRange_u (by decide +kernel) x).2 (by simp [diff, side]))
  have c := Congr.eq0 c 0
  rw [vals_u (by decide +kernel), vals_u (by decide +kernel)] at c
  refine ⟨((inRange_u (by decide +kernel) _).1 r).1 (bitRange 9) (by simp [diff, side]), ?_⟩
  simp only [diff, side, List.map, valWith, valWith_limbs, Slp.eval, Slp.runLines, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, one_mul] at c
  rw [← c]; ring

theorem enter_fact (h : enter.Holds f P) {x : List W} (hx : uAt x 8 < 2 ^ 28) :
    (∀ i, i < 9 → uAt (f x) i < 2 ^ 60) ∧ num 60 (uAt (f x)) 0 9 = num 64 (uAt x) 0 9 := by
  obtain ⟨-, r, c⟩ := h x ((inRange_u (by decide +kernel) x).2 (by simp [enter, side]; omega))
  have c := Congr.eq0 c 0
  rw [vals_u (by decide +kernel), vals_u (by decide +kernel)] at c
  refine ⟨fun i hi => ?_, by unfold enter at c; prog_at c; exact c⟩
  have := ((inRange_u (by decide +kernel) _).1 r).1 (small i) (List.mem_map_of_mem (List.mem_range.2 hi))
  simp only [small] at this; omega

theorem leave_fact (h : leave.Holds f P) {x : List W} (hx : ∀ i, i < 9 → uAt x i < 2 ^ 60) : num 64 (uAt (f x)) 0 9 = num 60 (uAt x) 0 9 := by
  obtain ⟨-, -, c⟩ := h x ((inRange_u (by decide +kernel) x).2 ⟨fun e he => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have := hx i (List.mem_range.1 hi); simp only [small]; omega, by simp [leave, side]⟩)
  have c := Congr.eq0 c 0
  rw [vals_u (by decide +kernel), vals_u (by decide +kernel)] at c
  unfold leave at c; prog_at c; exact c

/-! ## Long numbers -/

/-- Nine words that hold `v` in `n` limbs, the last one signed, and zeros. -/
structure Long (n : Nat) (l : List W) (v : Int) : Prop where
  len : l.length = 9
  low : Low l 0 n
  val : num 60 (sAt l) 0 n = v
  rest : ∀ i, n ≤ i → l.getD i 0 = 0

theorem s_of_u {x : List W} {i : Nat} (h : uAt x i < 2 ^ 60) : sAt x i = uAt x i := by
  unfold sAt uAt at *; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
theorem u_of_s {x : List W} {i : Nat} (h : 0 ≤ sAt x i) : uAt x i = sAt x i := by
  have := (x.getD i 0).isLt
  unfold sAt uAt at *; rw [BitVec.toInt_eq_toNat_cond] at *; split at h <;> split <;> omega

theorem sar63 (w : W) : (w.toNat : Int) + 2 ^ 64 * (sar w 63).toInt = w.toInt ∧ -1 ≤ (sar w 63).toInt ∧ (sar w 63).toInt ≤ 0 := by
  have := w.isLt
  rw [sar, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem within_lows {x : List W} {s n : Nat} : Within (lows s n) x ↔ Low x s n := by
  simp only [lows, Within, List.forall_mem_map, List.mem_range, Low, small]
  exact forall₂_congr fun i _ => by omega

def Shape.fine (p : Shape) : Bool :=
  signedOk (upd p).inp.words && signedOk (upd p).out.words && signedOk (updZero p).out.words &&
  (List.range 6).all (fun i => allRanged (upd p).inp.words [(18 + i, 1)]) && (List.range 4).all (fun i => allRanged (upd p).out.words [(18 + i, 1)]) &&
  [0, 9].all (fun s => allRanged (upd p).inp.words (limbs 60 s (p.n - 1) 1) && noneRanged (upd p).inp.words [(s + (p.n - 1), 1)] &&
    allRanged (upd p).out.words (limbs 60 s (p.n - 1) 1) && noneRanged (upd p).out.words [(s + (p.n - 1), 1)]) &&
  decide (2 ≤ p.n ∧ p.n ≤ 9 ∧ p.m % 2 = 1 ∧ 1 < p.m ∧ 64 * p.m < 2 ^ (60 * p.n) ∧ 2 * p.m < 2 ^ 540)

theorem num_mixed {rs : Ranges} {x : List W} {s n : Nat} (h1 : allRanged rs (limbs 60 s n 1) = true) (h2 : noneRanged rs [(s + n, 1)] = true) :
    num 60 (at' rs x) s (n + 1) = num 60 (sAt x) s n + uAt x (s + n) * 2 ^ (60 * n) := by
  have a := valWith_signed x h1
  have b := valWith_unsigned x h2
  simp only [valWith_limbs, valWith, one_mul, add_zero] at a b
  rw [num, a, b]

theorem one_signed {rs : Ranges} {x : List W} {i : Nat} (h : allRanged rs [(i, 1)] = true) : at' rs x i = sAt x i := by
  simpa [valWith] using valWith_signed x h

theorem eq_of_dvd {a b m : Int} (h : 2 * m ∣ a - b) (ha : -m ≤ a ∧ a < m) (hb : |b| < m) : a = b := by
  rw [abs_lt] at hb
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  omega

/-- One row: the congruence is an equation. -/
theorem row {y : List W} {s n : Nat} {m l j a : Int} (low : Low y s (n + 1)) (hl : 0 ≤ l ∧ l < 2 ^ 60) (hj : 0 ≤ j ∧ j < 2 ^ 60) (hm : 0 ≤ m)
    (hn : 64 * m < 2 ^ (60 * (n + 1))) (ha : |a| ≤ 2 ^ 60 * (63 * m))
    (h : (2 : Int) ^ (60 * (n + 1) + 64) ∣ l + (-m * j + 2 ^ 60 * (num 60 (sAt y) s n + uAt y (s + n) * 2 ^ (60 * n))) - a) :
    2 ^ 60 * num 60 (sAt y) s (n + 1) + l = a + j * m := by
  obtain ⟨b0, b1⟩ := num_bounds (b := 60) low
  obtain ⟨e, -⟩ := sar63 (y.getD (s + n) 0)
  have t1 := BitVec.le_toInt (y.getD (s + n) 0); have t2 := @BitVec.toInt_lt _ (y.getD (s + n) 0)
  simp only [Nat.add_sub_cancel, num, sAt, uAt, Nat.mul_succ, pow_add] at *
  have hp : (0 : Int) < 2 ^ (60 * n) := by positivity
  generalize (2 : Int) ^ (60 * n) = B at *
  have t3 := mul_le_mul_of_nonneg_right t1 hp.le
  have t4 := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt t2) hp.le
  refine eq_of_dvd (m := B * 2 ^ 123) ?_ ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩ ?_
  · have := h.add (Dvd.intro (sar (y.getD (s + n) 0) 63).toInt rfl)
    rw [← e]
    convert this using 1 <;> ring
  · have : j * m ≤ 2 ^ 60 * m := by nlinarith
    have : 0 ≤ j * m := by nlinarith
    rw [abs_le] at ha; rw [abs_lt]; constructor <;> nlinarith

theorem upd_fact {p : Shape} (ok : Shape.fine p = true) (h : (upd p).Holds f P) {a b : List W} {A B : Int} (ha : Long p.n a A) (hb : Long p.n b B)
    (sa : |A| ≤ 63 * p.m) (sb : |B| ≤ 63 * p.m) {T : Mat} (hT : T.RowsLe (2 ^ 60)) {x : List W}
    (hx : x = a ++ b ++ [word T.u, word T.v, word T.q, word T.r] ++ [sar (a.getD (p.n - 1) 0) 63, sar (b.getD (p.n - 1) 0) 63]) :
    Within (updIn p).words x ∧ Low (f x) 0 p.n ∧ Low (f x) 9 p.n ∧ (∀ i, i < 4 → 0 ≤ sAt (f x) (18 + i) ∧ sAt (f x) (18 + i) < 2 ^ 60) ∧
    2 ^ 60 * num 60 (sAt (f x)) 0 p.n + sAt (f x) 20 = T.u * A + T.v * B + sAt (f x) 18 * p.m ∧
    2 ^ 60 * num 60 (sAt (f x)) 9 p.n + sAt (f x) 21 = T.q * A + T.r * B + sAt (f x) 19 * p.m := by
  simp only [Shape.fine, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.forall_mem_cons] at ok
  obtain ⟨⟨⟨⟨⟨⟨o1, o2⟩, -⟩, o4⟩, o5⟩, ⟨⟨⟨i0, i0'⟩, j0⟩, j0'⟩, ⟨⟨⟨i9, i9'⟩, j9⟩, j9'⟩, -⟩, n2, n9, -, m1, m64, -⟩ := ok
  obtain ⟨n, hn⟩ : ∃ n, p.n = n + 1 := ⟨p.n - 1, by omega⟩
  have la := ha.len; have lb := hb.len
  have left : ∀ i, i < 9 → x.getD i 0 = a.getD i 0 := fun i hi => by
    rw [hx, List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  have right : ∀ i, i < 9 → x.getD (9 + i) 0 = b.getD i 0 := fun i hi => by
    rw [hx, List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]; congr 1; omega
  have last : ∀ i, x.getD (18 + i) 0 = [word T.u, word T.v, word T.q, word T.r, sar (a.getD (p.n - 1) 0) 63, sar (b.getD (p.n - 1) 0) 63].getD i 0 :=
    fun i => by rw [hx, List.append_assoc, List.getD_append_right _ _ _ _ (by simp; omega)]; simp [la, lb]
  obtain ⟨r1, r2⟩ := hT
  have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r
  have w : ∀ z : Int, |z| ≤ 2 ^ 60 → (word z).toInt = z := fun z hz => by rw [abs_le] at hz; exact word_toInt (by omega) (by omega)
  have u : sAt x 18 = T.u := by rw [sAt, last 0]; exact w _ (by omega)
  have v : sAt x 19 = T.v := by rw [sAt, last 1]; exact w _ (by omega)
  have q : sAt x 20 = T.q := by rw [sAt, last 2]; exact w _ (by omega)
  have r : sAt x 21 = T.r := by rw [sAt, last 3]; exact w _ (by omega)
  have s : sAt x 22 = (sar (a.getD (p.n - 1) 0) 63).toInt := by rw [sAt, last 4]; rfl
  have t : sAt x 23 = (sar (b.getD (p.n - 1) 0) 63).toInt := by rw [sAt, last 5]; rfl
  obtain ⟨s1, s2⟩ := sar63 (a.getD (p.n - 1) 0)
  obtain ⟨t1, t2⟩ := sar63 (b.getD (p.n - 1) 0)
  have hw : Within (updIn p).words x := by
    simp only [updIn, within_append, within_coef, within_lows, u, v, q, r]
    refine ⟨⟨⟨by omega, by omega, by omega, by omega, ?_⟩, fun i hi => ?_⟩, fun i hi => ?_⟩
    · simp only [Within, List.forall_mem_cons, s, t]; exact ⟨s2, t2, nofun⟩
    · have := ha.low i hi; simpa only [sAt, Nat.zero_add, left i (by omega)] using this
    · have := hb.low i hi; simpa only [sAt, Nat.zero_add, right i (by omega)] using this
  obtain ⟨o, -, c⟩ := Spec.use h o1 o2 rfl rfl hw
  simp only [upd, side, within_append, within_lows, within_small] at o
  obtain ⟨⟨l0, l9⟩, k0, k1, k2, k3, -⟩ := o
  have c0 := Congr.at c 0; have c1 := Congr.at c 1
  have e : ∀ {s c : Nat} {l : List W} {V : Int}, Long p.n l V → (∀ i, i < 9 → x.getD (s + i) 0 = l.getD i 0) → sAt x c = (sar (l.getD (p.n - 1) 0) 63).toInt →
      2 ^ (60 * p.n + 4) * sAt x c + (num 60 (sAt x) s n + uAt x (s + n) * 2 ^ (60 * n)) = V := fun {s c l V} hl k hc => by
    rw [← hl.val, hc, hn, num, Nat.add_sub_cancel, num_congr (v' := sAt l) (s' := 0) fun i hi => by simp only [sAt, k i (by omega), Nat.zero_add],
      uAt, k n (by omega), Nat.zero_add, sAt, ← (sar63 (l.getD n 0)).1]
    ring
  have eA := e ha (s := 0) (fun i hi => by rw [Nat.zero_add, left i hi]) s
  have eB := e hb right t
  simp only [hn, Nat.add_sub_cancel] at i0 i0' j0 j0' i9 i9' j9 j9'
  have g := fun i hi => one_signed (x := x) (o4 i hi)
  have g' := fun i hi => one_signed (x := f x) (o5 i hi)
  have m0 := num_mixed (x := x) i0 i0'; have m9 := num_mixed (x := x) i9 i9'
  have n0 := num_mixed (x := f x) j0 j0'; have n9 := num_mixed (x := f x) j9 j9'
  generalize at' (upd p).inp.words x = I at *
  generalize at' (upd p).out.words (f x) = O at *
  simp only [upd, updIn, side, List.map, valWith, valWith_limbs, Slp.eval, Slp.runLines, comb, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
    one_mul, add_zero, List.cons_append, List.nil_append, Nat.cast_pow, Nat.cast_ofNat] at c0 c1
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega); have g4 := g 4 (by omega)
  have g5 := g 5 (by omega); have z0 := g' 0 (by omega); have z1 := g' 1 (by omega); have z2 := g' 2 (by omega); have z3 := g' 3 (by omega)
  simp only [Nat.reduceAdd] at g0 g1 g2 g3 g4 g5 z0 z1 z2 z3
  rw [hn] at eA eB m64 l0 l9 ⊢
  simp only [hn, m0, m9, n0, n9, g0, g1, g2, g3, g4, g5, z0, z1, z2, z3, eA, eB, u, v, q, r] at c0 c1
  have m64 : 64 * (p.m : Int) < 2 ^ (60 * (n + 1)) := by exact_mod_cast m64
  refine ⟨hw, l0, l9, fun i hi => ?_, row l0 k2 k0 (by omega) m64 (abs_row_le r1 sa sb) c0, row l9 k3 k1 (by omega) m64 (abs_row_le r2 sa sb) c1⟩
  interval_cases i
  exacts [k0, k1, k2, k3]

end NistP.GoSmall.Words.Modulus
