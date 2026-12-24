import NistP.Cert.Inv.NeonPass
import NistP.Inversion.CountThree
/-! # The inversion in NEON lanes returns the inverse -/
set_option exponentiation.threshold 600
namespace NistP.Cert.Inv.Neon
open Isa NistP.Arith NistP.Inversion NistP.Word Isa.Word

variable {p : Shape} {C : Calls}

theorem sign_spec (C : Calls) {f : Int} : ∃ s : Int, (s = 1 ∨ s = -1) ∧ (f = 1 ∨ f = -1 → f = s) ∧
    (sign.eval C [word (f % 2 ^ 30)]).getD 0 0 = word s := by
  have e : ∀ a, sign.eval C [a] = [sx 1 (c1 a 1 1) ||| 1] := fun _ => by kernel_rfl
  have := word_toNat (f % 2 ^ 30)
  have h := c1_toNat (word (f % 2 ^ 30)) 1 (show 1 ≤ 64 by omega)
  rw [e]
  generalize word (f % 2 ^ 30) = a at this h ⊢
  by_cases c : f / 2 % 2 = 0
  · rw [show c1 a 1 1 = 0 from BitVec.eq_of_toNat_eq (h.trans (by change _ = 0; omega))]
    exact ⟨1, .inl rfl, by omega, by decide⟩
  · rw [show c1 a 1 1 = 1 from BitVec.eq_of_toNat_eq (h.trans (by change _ = 1; omega))]
    exact ⟨-1, .inr rfl, by omega, by decide⟩

theorem uAt_range (x : List W) (i : Nat) : 0 ≤ uAt x i ∧ uAt x i < 2 ^ 64 := by have := (x.getD i 0).isLt; unfold uAt; omega

theorem num60_bounds {v : Nat → Int} : ∀ {n}, (∀ i, i < n → 0 ≤ v i ∧ v i < 2 ^ 64) → 0 ≤ Inv.num 60 v 0 n ∧ Inv.num 60 v 0 n < 2 ^ (60 * n + 5)
  | 0, _ => by simp [Inv.num]
  | n + 1, h => by
    obtain ⟨a, b⟩ := num60_bounds (n := n) fun i hi => h i (by omega)
    obtain ⟨c, d⟩ := h n (by omega)
    have hp : (0 : Int) < 2 ^ (60 * n) := by positivity
    simp only [Inv.num, Nat.zero_add, Nat.mul_succ, pow_add] at *
    constructor <;> nlinarith

theorem bit_mux (a b c : W) {k : Nat} (hk : k < 64) : mux (bitW a k) b c = if a.toNat / 2 ^ k % 2 = 1 then b else c := by
  rw [bitW_eq _ hk, mux_bool]; simp

theorem choose_spec (C : Calls) {b : Nat} (hb : b = 384 ∨ b = 521) {x : List W} {m : Int} (hm : m < 2 ^ b)
    (h0 : Inv.num 64 (uAt x) 0 (b / 64 + 1) < 2 * m)
    (h : Inv.num 64 (uAt x) (b / 64 + 1) (b / 64 + 1) = Inv.num 64 (uAt x) 0 (b / 64 + 1) + (2 ^ b - m)) :
    let r := Inv.num 64 (uAt ((choose b).eval C x)) 0 ((b + 63) / 64)
    r < m ∧ m ∣ r - Inv.num 64 (uAt x) 0 (b / 64 + 1) := by
  have g := fun i => (x.getD i 0).isLt
  rcases hb with rfl | rfl
  · have e : (choose 384).eval C x = (List.range 6).map fun i => mux (bitW (x.getD 13 0) 0) (x.getD (7 + i) 0) (x.getD i 0) := by kernel_rfl
    have := g 0; have := g 1; have := g 2; have := g 3; have := g 4; have := g 5; have := g 6
    have := g 7; have := g 8; have := g 9; have := g 10; have := g 11; have := g 12; have := g 13
    simp only [e, bit_mux _ _ _ (show 0 < 64 by omega), Inv.num, uAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at h0 h ⊢
    split
    · exact ⟨by omega, -1, by omega⟩
    · exact ⟨by omega, 0, by omega⟩
  · have e : (choose 521).eval C x = ((List.range 8).map fun i => mux (bitW (x.getD 17 0) 9) (x.getD (9 + i) 0) (x.getD i 0)) ++
        [mux (bitW (x.getD 17 0) 9) (c1 (x.getD 17 0) 0 9) (x.getD 8 0)] := by kernel_rfl
    have := g 0; have := g 1; have := g 2; have := g 3; have := g 4; have := g 5; have := g 6; have := g 7; have := g 8
    have := g 9; have := g 10; have := g 11; have := g 12; have := g 13; have := g 14; have := g 15; have := g 16; have := g 17
    have c := c1_toNat (x.getD 17 0) 0 (show 9 ≤ 64 by omega)
    simp only [e, bit_mux _ _ _ (show 9 < 64 by omega), Inv.num, uAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at h0 h ⊢
    split
    · exact ⟨by omega, -1, by omega⟩
    · exact ⟨by omega, 0, by omega⟩

theorem num_split {b n : Nat} {v : Nat → Int} (h : 0 < n) : Inv.num b v 0 n = Inv.num b v 0 (n - 1) + v (n - 1) * 2 ^ (b * (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [Inv.num]

theorem at_unsigned {rs : Ranges} {n i : Nat} (h : noneRanged rs ((List.range n).map (·, 1)) = true) (hi : i < n) (x : List W) : at' rs x i = uAt x i := by
  have := List.all_eq_true.1 h (i, 1) (by simpa using hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  simp [at', this]

theorem at_signed' {rs : Ranges} {l : Fe} {i : Nat} {c : Int} (h : allRanged rs l = true) (hi : (i, c) ∈ l) (x : List W) : at' rs x i = sAt x i := by
  have := List.all_eq_true.1 h _ hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  simp [at', this]

/-- A number in words of 64 bits whose top word has a range. -/
theorem top_word {x : List W} {n : Nat} {rs : Ranges} {B : Int} (hn : 0 < n) (hB : Inv.num 64 (uAt x) 0 n ≤ B) (small : B / 2 ^ (64 * (n - 1)) < 2 ^ 62)
    (h1 : ∀ i, i < n - 1 → at' rs x i = uAt x i) (h2 : at' rs x (n - 1) = sAt x (n - 1)) :
    Within [upTo (n - 1) (B / 2 ^ (64 * (n - 1)) + 1)] x ∧ Inv.num 64 (at' rs x) 0 n = Inv.num 64 (uAt x) 0 n := by
  have a := (num_bounds (b := 64) (s := 0) (n := n - 1) (v := uAt x) fun i _ => uAt_range x _).1
  rw [num_split hn] at hB
  have t : uAt x (n - 1) ≤ B / 2 ^ (64 * (n - 1)) := Int.le_ediv_of_mul_le (by positivity) (by omega)
  have u := uAt_range x (n - 1)
  have e : sAt x (n - 1) = uAt x (n - 1) := by unfold sAt uAt at *; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  refine ⟨by simp only [Within, List.forall_mem_singleton, upTo]; omega, ?_⟩
  rw [num_split hn, num_split hn, h2, e, num_congr (v' := uAt x) (s' := 0) fun i hi => by simpa using h1 i hi]

theorem at_nil (x : List W) {i : Nat} (h : i < vbase) : at' [] x i = uAt x i := by simp [at', h]

/-- From the last state to the result. -/
theorem tail_spec (ok : p.Ok) (I : Implements C (table p)) (H : p.Long C) {X : Int} {σ : Nat → W}
    (h : Invariant p X p.passes fun j => σ (p.at + j)) (sat : Sat C σ p.after (tail p)) :
    let r := Inv.num 64 (fun i => (σ i).toNat) (p.after + 4 + p.last + 2 * p.full) p.w
    let F := (run periodThree (start p.m X) (60 * p.passes)).f
    r < p.m ∧ (F = 1 ∨ F = -1 → (p.m : Int) ∣ r * X - 1) ∧ (X = 0 → (p.m : Int) ∣ r) := by
  have ⟨hn, _, hp, hm, hb, bits, big, _, _, _, _, _, _, o1, o2, o3, o4, o5, o6, o7, _, _, v1, v2, _⟩ := ok
  obtain ⟨f, g, d, e, P, lag, -, -, low, rows, -, -, ld, le⟩ := h
  intro r F
  have mo : (p.m : Int) % 2 = 1 := by omega
  have m0 : (0 : Int) < p.m := by omega
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := sat
  simp only [Stmt.width] at s2 s3 s4 s5
  obtain ⟨s, hs, sF, es⟩ := sign_spec C (f := F)
  have a0 : σ p.after = word s := by
    have := s1 0 (by omega)
    rw [(I 24 _ rfl _).1, List.map_cons, List.map_nil, Atom.eval, show σ p.at = _ from low.1] at this
    exact this.trans es
  have bi : 1 + (p.passes : Int) * p.m ≤ 25 * p.m := by have : (p.passes : Int) ≤ 24 := by omega
                                                        nlinarith
  -- the last row
  generalize hx : ([Atom.n p.after, .n (p.at + 3), .n (p.at + 5), .n (p.at + 7), .n (p.at + 9)] ++ nodes (p.at + 11 + 2 * p.n) (2 * p.n)).map (·.eval σ) = x
  have xl : x.length = 5 + 2 * p.n := by simp [← hx, nodes]; omega
  have x5 : ∀ j, j < 2 * p.n → x.getD (5 + j) 0 = σ (p.at + 11 + 2 * p.n + j) := fun j hj => by
    rw [← hx, List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), ← List.getD_eq_getElem?_getD]
    simpa using nodes_getD σ _ _ j hj
  obtain ⟨e1, -, e3, -⟩ := entries_le lag.rows
  obtain ⟨u1, u2⟩ := rows.1.toInt e1
  obtain ⟨w1, w2⟩ := rows.2.2.1.toInt e3
  have y0 : sAt x 0 = s := by rw [← hx]; exact (congrArg BitVec.toInt a0).trans (word_toInt (by omega) (by omega))
  have y1 : sAt x 1 = P.u % 2 ^ 30 := by rw [← hx]; exact u1
  have y2 : sAt x 2 = P.u / 2 ^ 30 := by rw [← hx]; exact u2
  have y3 : sAt x 3 = P.v % 2 ^ 30 := by rw [← hx]; exact w1
  have y4 : sAt x 4 = P.v / 2 ^ 30 := by rw [← hx]; exact w2
  have l1 : Limbs (x.getD · 0) 5 p.n d := ld.move fun j hj => (x5 j (by omega)).trans (congrArg σ (by omega))
  have l2 : Limbs (x.getD · 0) (5 + p.n) p.n e := le.move fun j hj => by rw [Nat.add_assoc]; exact (x5 _ (by omega)).trans (congrArg σ (by omega))
  have win : Within p.lastIn.words x := by
    simp only [Shape.lastIn, side, within_append]
    refine ⟨⟨?_, l1.within (by have := lag.size_d; omega)⟩, l2.within (by have := lag.size_e; omega)⟩
    rw [abs_le] at e1 e3
    simp only [Within, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, upTo, size]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> omega
  have rel : ∀ e ∈ p.lastIn.rels, e.2.lo ≤ relVal (at' p.lastIn.words x) e.1 ∧ relVal (at' p.lastIn.words x) e.1 ≤ e.2.hi := by
    simp only [Shape.lastIn, List.forall_mem_map, List.mem_range]
    intro i hi
    have q := fun j (hj : j < 5 + 2 * p.n) => at_signed' o2 (i := j) (c := 1) (by simpa using hj) x
    simp only [Shape.lastIn] at q
    simp only [relVal, comb, q 0 (by omega), q 2 (by omega), q 4 (by omega), q (5 + i) (by omega), q (5 + p.n + i) (by omega), y0, y2, y4]
    have b := abs_row_le (u := P.u / 2 ^ 30) (v := P.v / 2 ^ 30) (P := 2 ^ 30 + 2) (B := 2 ^ 30) (d := sAt x (5 + i)) (e := sAt x (5 + p.n + i))
      (by have := lag.rows.1; rcases abs_cases P.u with a | a <;> rcases abs_cases P.v with b | b <;> rcases abs_cases (P.u / 2 ^ 30) with c | c <;>
            rcases abs_cases (P.v / 2 ^ 30) with d | d <;> omega)
      (by have : 0 ≤ sAt x _ ∧ sAt x _ < _ := l1.1 i hi; rw [abs_le]; omega) (by have : 0 ≤ sAt x _ ∧ sAt x _ < _ := l2.1 i hi; rw [abs_le]; omega)
    rw [abs_le] at b
    rcases hs with rfl | rfl <;> omega
  obtain ⟨wo, -, -, k⟩ := H.last x xl win rel
  obtain ⟨-, -, -, z⟩ := H.lastZero x xl win rel
  rw [map_signed o3] at z
  rw [show p.lasts.inp = p.lastIn from rfl, map_signed o1] at k
  replace s2 := app_sat s2
  rw [hx, (I 20 _ rfl _).1] at s2
  have k := k.2 0
  have z := z.2 0
  have q := fun i c (h : (i, c) ∈ _) => at_signed' o4 h ((lastRow p).eval C x)
  have nd : Inv.num 30 (sAt x) 5 p.n = d := l1.2
  have ne : Inv.num 30 (sAt x) (5 + p.n) p.n = e := l2.2
  have l0 : 0 < p.last := by unfold Shape.last; omega
  simp only [Shape.lasts, Shape.lastIn, Shape.lastZero, side, pair, comb, List.map_cons, List.map_nil, valWith, valWith_limbs, Slp.eval, Slp.runLines, Expr.eval,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_zero, zero_dvd_iff, nd, ne, y0, y1, y2, y3, y4, Int.cast_id,
    Nat.cast_pow, Nat.cast_ofNat] at k z q o5 wo
  rw [q p.last 1 (by simp), q (p.last + 1) 1 (by simp), q (p.last + 2) 1 (by simp), num_split l0, q (p.last - 1) 1 (by simp),
    num_congr (v' := uAt ((lastRow p).eval C x)) (s' := 0) fun i hi => by simpa using at_unsigned o5 hi _] at k
  generalize (lastRow p).eval C x = Y at *
  simp only [Within, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, upTo, size] at wo
  obtain ⟨lo0, lo1⟩ := num60_bounds (n := p.last - 1) (v := uAt Y) fun i _ => uAt_range Y i
  generalize hV : Inv.num 60 (uAt Y) 0 (p.last - 1) + sAt Y (p.last - 1) * 2 ^ (60 * (p.last - 1)) = V at k
  have sp := fun e : Int => Int.emod_add_mul_ediv e (2 ^ 30)
  obtain ⟨t1, t2, t3⟩ := lag.tail mo m0.le hs (d' := V - 32 * p.m) (t := sAt Y (p.last + 1) + 2 ^ 30 * sAt Y (p.last + 2)) (by rw [abs_le]; omega)
    (by rw [show sAt Y p.last = 0 by omega] at k; linear_combination k + s * d * sp P.u + s * e * sp P.v)
  rw [abs_le] at t3
  -- the fold
  have top : 0 ≤ sAt Y (p.last - 1) ∧ sAt Y (p.last - 1) < 2 ^ (p.cut + 6) := by
    have big' : (2 : Int) ^ (60 * (p.last - 1) + 5) ≤ p.m := by exact_mod_cast big
    have hb' : (p.m : Int) < 2 ^ p.cut * 2 ^ (60 * (p.last - 1)) := by
      rw [← pow_add, show p.cut + 60 * (p.last - 1) = p.bits by unfold Shape.cut Shape.last Shape.n; omega]; exact_mod_cast hb
    have hp : (0 : Int) < 2 ^ (60 * (p.last - 1)) := by positivity
    rw [pow_add]
    constructor <;> by_contra c <;> nlinarith
  have sub : ∀ {a k b l : Nat} {Z : List W}, (nodes a k).map (·.eval σ) = pad k Z → ∀ j, j < k → σ (a + j) = Z.getD j 0 := fun h j hj => by
    rw [← nodes_getD σ _ _ j hj, h, pad_getD _ hj]
  generalize hx : (nodes (p.after + 1) p.last).map (·.eval σ) = x1
  have ex : ∀ j, j < p.last → x1.getD j 0 = Y.getD j 0 := fun j hj => by
    rw [← hx, nodes_getD _ _ _ _ hj]; exact sub (b := 0) (l := 0) s2 j (by omega)
  obtain ⟨-, f1, -, f2⟩ := H.fold x1 (by simp [← hx, nodes, Shape.folds, fold, mk])
    (by simp only [Shape.folds, side, Within, List.forall_mem_singleton, upTo, sAt, ex _ (show p.last - 1 < p.last by omega)]; unfold sAt at top; omega)
    (by simp [Shape.folds, side])
  replace s3 := app_sat s3
  rw [hx, (I 21 _ rfl _).1] at s3
  replace f1 := f1 _ List.mem_cons_self
  have f2 := f2.2 0
  simp only [Shape.folds, side, List.map_cons, List.map_nil, valWith_limbs, Slp.eval, Slp.runLines, List.getD_cons_zero, one_mul] at f1 f2 o6
  have eV : Inv.num 60 (at' [upTo (p.last - 1) (2 ^ (p.cut + 6))] x1) 0 p.last = V := by
    rw [num_split l0, ← hV, num_congr (v' := uAt Y) (s' := 0) fun i hi => by
      rw [Nat.zero_add, at_unsigned o6 hi, uAt, uAt, ex _ (by omega)]]
    have : at' [upTo (p.last - 1) (2 ^ (p.cut + 6))] x1 (p.last - 1) = sAt x1 (p.last - 1) := by simp [at', upTo, show p.last - 1 < vbase by omega]
    rw [this, sAt, sAt, ex _ (show p.last - 1 < p.last by omega)]
  rw [eV] at f2
  rw [num_congr (v' := uAt ((fold p).eval C x1)) (s' := 0) fun i hi => at_nil _ (by omega)] at f1 f2
  generalize (fold p).eval C x1 = A at *
  -- the trial addition
  rw [show p.after + 1 + (p.last + 3) = p.after + 4 + p.last by omega] at s3 s4 s5
  generalize hx2 : (nodes (p.after + 4 + p.last) p.full).map (·.eval σ) = x2 at s3
  have n2 : Inv.num 64 (uAt x2) 0 p.full = Inv.num 64 (uAt A) 0 p.full := num_congr fun i hi => by rw [s3, uAt, uAt, Nat.zero_add, pad_getD _ hi]
  have f0 : 0 < p.full := by unfold Shape.full; omega
  obtain ⟨tw, tn⟩ := top_word (x := x2) (rs := p.pluses.inp.words) (B := 2 * p.m) f0 (by omega)
    (by rw [Int.ediv_lt_iff_lt_mul (by positivity)]
        have hb' : (p.m : Int) < 2 ^ p.bits := by exact_mod_cast hb
        unfold Shape.full; rcases bits with e | e <;> rw [e] at hb' ⊢ <;> norm_num at hb' ⊢ <;> omega)
    (fun i hi => at_unsigned o7 hi _) (by simp [Shape.pluses, side, at', upTo, show p.full - 1 < vbase by omega])
  obtain ⟨-, -, -, g2⟩ := H.plus x2 (by simp [← hx2, nodes, Shape.pluses, plus, mk]) tw (by simp [Shape.pluses, side])
  have g2 := g2.2 0
  replace s4 := app_sat s4
  rw [hx2, (I 22 _ rfl _).1] at s4
  simp only [Shape.pluses, side, List.map_cons, List.map_nil, valWith_limbs, Slp.eval, Slp.runLines, Expr.eval, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ, one_mul, Nat.cast_zero, zero_dvd_iff, Int.cast_id] at g2 tn
  rw [tn, n2, num_congr (v' := uAt ((plus p).eval C x2)) (s' := 0) fun i hi => at_nil _ (by omega)] at g2
  generalize (plus p).eval C x2 = B at *
  -- the choice
  replace s5 := app_sat s5
  rw [(I 23 _ rfl _).1] at s5
  generalize hx3 : (nodes (p.after + 4 + p.last) (2 * p.full)).map (·.eval σ) = x3 at s5
  have a3 : Inv.num 64 (uAt x3) 0 p.full = Inv.num 64 (uAt A) 0 p.full := num_congr fun i hi => by
    rw [← hx3, uAt, uAt, Nat.zero_add, nodes_getD _ _ _ _ (by omega), sub (b := 0) (l := 0) (hx2.trans s3) i hi]
  have b3 : Inv.num 64 (uAt x3) p.full p.full = Inv.num 64 (uAt B) 0 p.full := num_congr fun i hi => by
    rw [← hx3, uAt, uAt, Nat.zero_add, nodes_getD _ _ _ _ (by omega), ← Nat.add_assoc, sub (b := 0) (l := 0) s4 i hi]
  obtain ⟨c1, c2⟩ := choose_spec C bits (x := x3) (m := p.m) (by exact_mod_cast hb) (by change Inv.num 64 _ 0 p.full < _; omega)
    (by change Inv.num 64 _ p.full p.full = Inv.num 64 _ 0 p.full + _
        rw [a3, b3]; simp only [Shape.delta, Nat.cast_sub hb.le] at g2; push_cast at g2; omega)
  have er : r = Inv.num 64 (uAt ((choose p.bits).eval C x3)) 0 p.w := num_congr fun i hi => by
    rw [uAt, Nat.zero_add, ← sub (b := 0) (l := 0) s5 i hi]; exact congrArg (fun i => ((σ i).toNat : Int)) (by omega)
  change Inv.num 64 _ 0 p.w < _ at c1
  change _ ∣ Inv.num 64 _ 0 p.w - Inv.num 64 _ 0 p.full at c2
  rw [← er] at c1 c2
  rw [a3] at c2
  have rv : (p.m : Int) ∣ r - (V - 32 * p.m) := by
    have := (c2.add f2).add (Dvd.intro_left 32 rfl); convert this using 1; ring
  refine ⟨c1, fun h => ?_, fun h => ?_⟩
  · have := (rv.mul_right X).add (t1 (sF h)); convert this using 1; ring
  · have := rv.add (t2 h); convert this using 1; ring

theorem limbsOf_getD (σ : Nat → W) (a n j : Nat) (h : j < n) : ((limbsOf a n).map (·.eval σ)).getD j 0 = word (a / 2 ^ (30 * j) % 2 ^ 30 : Nat) := by
  simp [limbsOf, List.getD_eq_getElem?_getD, h, num, Atom.eval, word]

theorem limbs_const {v : Nat → W} {s n a : Nat} (h : ∀ j, j < n → v (s + j) = word (a / 2 ^ (30 * j) % 2 ^ 30 : Nat))
    (e : Inv.num 30 (fun i => (a / 2 ^ (30 * i) % 2 ^ 30 : Nat)) 0 n = a) : Limbs v s n a := by
  have t : ∀ j, j < n → (v (s + j)).toInt = (a / 2 ^ (30 * j) % 2 ^ 30 : Nat) := fun j hj => by rw [h j hj, word_toInt (by omega) (by omega)]
  exact ⟨fun i hi => by rw [t i (by omega)]; omega, (num_congr fun i hi => by simpa using t i hi).trans e⟩

theorem num_small {a : Nat} (ha : a ≤ 1) : ∀ n, Inv.num 30 (fun i => (a / 2 ^ (30 * i) % 2 ^ 30 : Nat)) 0 (n + 1) = a
  | 0 => by simp [Inv.num]; omega
  | n + 1 => by
    rw [Inv.num, num_small ha n, Nat.div_eq_of_lt (lt_of_le_of_lt ha (Nat.one_lt_two_pow (by omega)))]; simp

theorem five_getD {α : Type} (a b c d e : List α) (z : α) {n : Nat} (ha : a.length = 11) (hb : b.length = n) (hc : c.length = n) (hd : d.length = n)
    (j : Nat) (hj : j < n) : (a ++ b ++ c ++ d ++ e).getD (11 + j) z = b.getD j z ∧ (a ++ b ++ c ++ d ++ e).getD (11 + n + j) z = c.getD j z ∧
      (a ++ b ++ c ++ d ++ e).getD (11 + 2 * n + j) z = d.getD j z ∧ (a ++ b ++ c ++ d ++ e).getD (11 + 3 * n + j) z = e.getD j z := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, ha, hb, hc, hd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | (congr 2; omega)

theorem Invariant.move {X : Int} {i : Nat} {v v' : Nat → W} (h : Invariant p X i v) (e : ∀ j, j < p.k → v' j = v j) : Invariant p X i v' := by
  obtain ⟨f, g, d, c, P, lag, a, b, low, rows, l1, l2, l3, l4⟩ := h
  unfold Shape.k at e
  exact ⟨f, g, d, c, P, lag, a, b, ⟨(e 0 (by omega)).trans low.1, by rw [e 1 (by omega)]; exact low.2.1, (e 2 (by omega)).trans low.2.2⟩,
    rows.move fun j hj => e _ (by omega), l1.move fun j hj => e _ (by omega), l2.move fun j hj => e _ (by omega), l3.move fun j hj => e _ (by omega),
    l4.move fun j hj => e _ (by omega)⟩

/-- STATUS: the function `main` returns the inverse modulo `m`, and 0 for 0, if its long parts meet their specifications and the steps suffice. -/
theorem main_inverts (ok : p.Ok) (I : Implements C (table p)) (H : p.Long C)
    (enough : ∀ X : Int, 0 ≤ X → X < p.m → Int.gcd p.m X = 1 →
      (run periodThree (start p.m X) (60 * p.passes)).f = 1 ∨ (run periodThree (start p.m X) (60 * p.passes)).f = -1) :
    Inverts p.m p.w ((main p).eval C) := by
  have ⟨hn, hp, _, hm, hb, bits, _, _, _, _, _, o2, o3, _, _, _, _, _, _, _, _, wf, v1, _, em⟩ := ok
  intro x hX
  simp only [Fn.wf, Bool.and_eq_true] at wf
  have sat := (main p).nodes_sat C x wf.1
  have inp : ∀ j, j < p.w → (main p).nodes C.fn x j = x.getD j 0 := (main p).nodes_in C x
  simp only [Fn.eval]
  generalize (main p).nodes C.fn x = σ at sat inp
  generalize hX' : Inv.num 64 (uAt x) 0 p.w = X at hX
  have x0 : 0 ≤ X := hX' ▸ (num_bounds (b := 64) fun i _ => uAt_range x _).1
  obtain ⟨s1, s2⟩ := sat
  replace s1 := app_sat s1
  rw [(I 19 _ rfl _).1] at s1
  generalize hy : (nodes 0 p.w).map (·.eval σ) = y at s1
  have w0 : 0 < p.w ∧ p.w ≤ p.full := by unfold Shape.w Shape.full; omega
  have ny : Inv.num 64 (uAt y) 0 p.w = X := hX' ▸ num_congr fun i hi => by rw [← hy, uAt, uAt, Nat.zero_add, nodes_getD _ _ _ _ hi, Nat.zero_add, inp i hi]
  have ⟨tw, tn⟩ : Within p.enters.inp.words y ∧ Inv.num 64 (at' p.enters.inp.words y) 0 p.w = Inv.num 64 (uAt y) 0 p.w := by
    simp only [Shape.enters, side]
    split
    · exact ⟨nofun, num_congr fun i hi => at_nil _ (by omega)⟩
    · refine top_word (B := p.m) w0.1 (by omega) ?_
        (fun i hi => by simp [at', upTo, show i < vbase by omega, List.lookup, show (i == p.w - 1) = false by simp; omega])
        (by simp [at', upTo, show p.w - 1 < vbase by omega])
      rw [Int.ediv_lt_iff_lt_mul (by positivity)]
      have hb' : (p.m : Int) < 2 ^ p.bits := by exact_mod_cast hb
      have e : p.bits = 521 := by omega
      unfold Shape.w; rw [e] at hb' ⊢; norm_num at hb' ⊢; omega
  obtain ⟨e1, e2, -, e3⟩ := H.enter y (by simp [← hy, nodes, Shape.enters, enter, mk]) tw (by simp [Shape.enters, side])
  rw [map_signed o2] at e3
  replace e2 := e2 _ List.mem_cons_self
  rw [valWith_signed _ o3] at e2
  have e3 := e3.2 0
  simp only [Shape.enters, side, List.map_cons, List.map_nil, valWith_limbs, valWith, Slp.eval, Slp.runLines, List.getD_cons_zero, one_mul, Nat.cast_zero,
    zero_dvd_iff, within_append] at e1 e2 e3 tn
  rw [tn, ny] at e3
  generalize (enter p).eval C y = E at *
  have eE : ∀ j, j < p.n + 1 → σ (p.w + j) = E.getD j 0 := fun j hj => by rw [← nodes_getD σ _ _ j hj, show nodes p.w = nodes (main p).nIn from rfl, s1, pad_getD _ hj]
  have lE : Limbs (E.getD · 0) 0 p.n X := ⟨fun i hi => by
    have := e1.1 (upTo i (2 ^ 30)) (List.mem_map.2 ⟨i, by simp; omega, rfl⟩); simp only [upTo, sAt, Nat.zero_add] at *; omega, sub_eq_zero.1 e3⟩
  obtain ⟨q, hq⟩ : ∃ q, p.passes = q + 1 := ⟨p.passes - 1, by omega⟩
  have := chained_sat (C := C) (σ := σ) (k := p.k) (fun i w => i ≤ p.passes → Invariant p X i (w.getD · 0)) (List.replicate q 18) 18 (p.w + p.n + 1) 0 p.first
    (rest := tail p) (by rw [← List.replicate_succ, ← hq]; exact s2) (fun t d w ht hw hi => ?_) fun _ => ?_
  · rw [List.length_replicate, Nat.zero_add, ← hq, show p.w + p.n + 1 + p.k * q = p.at by rw [Shape.at, hq]; rfl] at this
    obtain ⟨r1, r2, r3⟩ := tail_spec ok I H (σ := σ) ((this.1 le_rfl).move fun j hj => (nodes_getD σ p.at p.k j hj).symm) this.2
    have er : Inv.num 64 (uAt ((main p).outs.map (·.eval σ))) 0 p.w = Inv.num 64 (fun i => (σ i).toNat) (p.after + 4 + p.last + 2 * p.full) p.w :=
      num_congr fun i hi => by rw [uAt, Nat.zero_add, main, nodes_getD _ _ _ _ hi]
    rw [er]
    exact ⟨r1, fun h => r2 (enough X x0 hX h), fun h => Int.eq_zero_of_dvd_of_nonneg_of_lt
      (num_bounds (b := 64) fun i _ => ⟨by omega, by have := (σ (p.after + 4 + p.last + 2 * p.full + i)).isLt; omega⟩).1 r1 (r3 h)⟩
  · obtain rfl : d = 18 := by rw [← List.replicate_succ] at ht; exact List.eq_of_mem_replicate (List.mem_of_getElem? ht)
    exact (pass_spec ok I H x0 hX (by omega) (hw (by omega))).move fun j hj => pad_getD _ hj
  · have part := five_getD (n := p.n) (List.map (·.eval σ) [num (p.m % 2 ^ 30 : Nat), .n (p.w + p.n), .c 0, .c 0, .c 0, num (2 ^ 30), .c 0, .c 0, .c 0, .c 0, num (2 ^ 30)])
      ((limbsOf p.m p.n).map (·.eval σ)) ((nodes p.w p.n).map (·.eval σ)) ((limbsOf 0 p.n).map (·.eval σ)) ((limbsOf 1 p.n).map (·.eval σ)) 0 rfl
      (by simp [limbsOf]) (by simp [nodes]) (by simp [limbsOf])
    simp only [← List.map_append] at part
    obtain ⟨g0, -, -⟩ := lE.second hn
    refine ⟨p.m, X, 0, 1, ⟨2 ^ 60, 0, 0, 2 ^ 60⟩, by simpa [start] using Lag.start p.m X 60 (.inl rfl), by simp, by rw [abs_le]; omega,
      ⟨by simp [Shape.first, start, num, Atom.eval, word], ?_, rfl⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩,
      limbs_const (fun j hj => (part j hj).1.trans (limbsOf_getD σ _ _ j hj)) em,
      lE.move fun j hj => ?_, ?_, ?_⟩
    · have := e1.2 _ List.mem_cons_self
      change Four (σ (p.w + p.n)) X
      rw [eE _ (by omega)]
      simp only [sAt, upTo, g0, word_toInt (a := X % 2 ^ 30) (by omega) (by omega)] at this e2
      rw [BitVec.toInt_eq_toNat_cond] at this e2
      unfold Four; split at e2 <;> omega
    · rw [Nat.zero_add, ← eE j (by omega)]; exact (part j hj).2.1.trans (nodes_getD σ _ _ j hj)
    · exact limbs_const (a := 0) (fun j hj => (part j hj).2.2.1.trans (limbsOf_getD σ _ _ j hj)) (num_small (by omega) _)
    · exact limbs_const (a := 1) (fun j hj => (part j hj).2.2.2.trans (limbsOf_getD σ _ _ j hj)) (num_small (by omega) _)

end NistP.Cert.Inv.Neon
