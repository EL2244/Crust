import NistP.GoSmall.Words.ModulusArith
import NistP.Inversion.Count
import NistP.Inversion.Inverse
/-! # The inversion -/
namespace NistP.GoSmall.Words.Modulus
open Isa NistP.Word Isa.Word NistP.Arith NistP.Cert.Inv NistP.Inversion
set_option maxHeartbeats 400000
set_option exponentiation.threshold 700

variable {F : Calls} {T : Table} {p : Shape}

def Mat.words (T : Mat) : List W := [word T.u, word T.v, word T.q, word T.r]

/-- What `update` does under the alternating-bit mask, with 0 and with the inverse as last argument. -/
structure Updates (p : Shape) (U : List W → List W) (inv : W) : Prop where
  len : ∀ y, (U y).length = 18
  exact : ∀ {a b A B A' B'} {T : Mat}, Long p.n a A → Long p.n b B → |A| ≤ 63 * p.m → |B| ≤ 63 * p.m → T.RowsLe (2 ^ 60) →
    2 ^ 60 * A' = T.u * A + T.v * B → 2 ^ 60 * B' = T.q * A + T.r * B →
    ∃ a' b', U (cover a ++ cover b ++ Mat.words T ++ [0]) = cover a' ++ cover b' ∧ Long p.n a' A' ∧ Long p.n b' B'
  mod : ∀ {a b A B} {T : Mat}, Long p.n a A → Long p.n b B → |A| ≤ 63 * p.m → |B| ≤ 63 * p.m → T.RowsLe (2 ^ 60) →
    ∃ a' b' A' B' j k, U (cover a ++ cover b ++ Mat.words T ++ [inv]) = cover a' ++ cover b' ∧ Long p.n a' A' ∧ Long p.n b' B' ∧ (0 ≤ j ∧ j < 2 ^ 60) ∧ (0 ≤ k ∧ k < 2 ^ 60) ∧
      2 ^ 60 * A' = T.u * A + T.v * B + j * p.m ∧ 2 ^ 60 * B' = T.q * A + T.r * B + k * p.m

theorem eval_length (g : Fn) (x : List W) : (g.eval F x).length = g.outs.length := by simp [Fn.eval]

theorem halves {g : Fn} (c : clears p.n g = true) (hn : p.n ≤ 9) {a b r : List W}
    (l0 : Low (g.eval F (a ++ b ++ r)) 0 p.n) (l9 : Low (g.eval F (a ++ b ++ r)) 9 p.n) :
    ∃ a' b', (g.eval F (a ++ b ++ r)).take 18 = a' ++ b' ∧ Long p.n a' (num 60 (sAt (g.eval F (a ++ b ++ r))) 0 p.n) ∧
      Long p.n b' (num 60 (sAt (g.eval F (a ++ b ++ r))) 9 p.n) := by
  simp only [clears, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨-, o22⟩, c⟩ := c
  have len := (eval_length (F := F) g (a ++ b ++ r)).trans o22
  have zero : ∀ i, g.outs[i]? = some (.c 0) → (g.eval F (a ++ b ++ r)).getD i 0 = 0 := fun i e => by
    rw [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, e]; rfl
  generalize g.eval F (a ++ b ++ r) = y at *
  have a1 : ∀ i, i < 9 → (y.take 9).getD i 0 = y.getD i 0 := fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
  have a2 : ∀ i, i < 9 → ((y.drop 9).take 9).getD i 0 = y.getD (9 + i) 0 := fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨y.take 9, (y.drop 9).take 9, List.take_add (i := 9) (j := 9), ⟨by simp; omega, fun i hi => ?_, num_congr fun i hi => ?_, fun i hi => ?_⟩,
    ⟨by simp; omega, fun i hi => ?_, num_congr fun i hi => ?_, fun i hi => ?_⟩⟩
  · have := l0 i hi; simpa only [sAt, Nat.zero_add, a1 i (by omega)] using this
  · simp only [sAt, Nat.zero_add, a1 i (by omega)]
  · by_cases h : i < 9
    · rw [a1 i h, zero i ((c i h).resolve_left (by omega)).1]
    · exact List.getD_eq_default _ _ (by simp; omega)
  · have := l9 i hi; simpa only [sAt, Nat.zero_add, a2 i (by omega)] using this
  · simp only [sAt, Nat.zero_add, a2 i (by omega)]
  · by_cases h : i < 9
    · rw [a2 i h, zero _ ((c i h).resolve_left (by omega)).2]
    · exact List.getD_eq_default _ _ (by simp; omega)

theorem Shape.sizes (ok : Shape.fine p = true) : 2 ≤ p.n ∧ p.n ≤ 9 ∧ p.m % 2 = 1 ∧ 1 < p.m ∧ 64 * p.m < 2 ^ (60 * p.n) ∧ 2 * p.m < 2 ^ 540 := by
  simp only [Shape.fine, Bool.and_eq_true, decide_eq_true_eq] at ok; exact ok.2

theorem through {up gx : Nat} {g : Fn} {c : W} (G : Gives F T) (ok : Shape.fine p = true) (hg : T[gx]?.join = some g) (pg : clears p.n g = true)
    (lu : ∀ y, (F.fn up y).length = 18) (t : sameFn (pickTable [up, gx].contains T 0) 1 (tieFn up c) (viaFn gx p.n) = true)
    {a b : List W} (la : a.length = 9) (lb : b.length = 9) (M : Mat) :
    F.fn up (cover a ++ cover b ++ Mat.words M ++ [c]) =
      cover ((g.eval F (a ++ b ++ (Mat.words M ++ [sar (a.getD (p.n - 1) 0) 63, sar (b.getD (p.n - 1) 0) 63]))).take 18) := by
  obtain ⟨n2, n9, -⟩ := Shape.sizes ok
  have l : (cover a ++ cover b ++ Mat.words M).length = 22 := by simp [Mat.words, la, lb]
  simp only [clears, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at pg
  rw [← tie_eval l (lu _), sameFn_sound (G.inlines _) t, show cover a ++ cover b = cover (a ++ b) by simp [cover],
    via_eval (by omega) (by simp [la, lb]) rfl fun y => by rw [G _ _ hg, eval_length, pg.1.2], G _ _ hg,
    List.append_assoc (a ++ b), List.getD_append a b _ _ (by omega), List.getD_append_right a b _ _ (by omega), show 9 + (p.n - 1) - a.length = p.n - 1 by omega]
  generalize Mat.words M ++ _ = r
  have len := (eval_length (F := F) g (a ++ b ++ r)).trans pg.1.2
  refine List.ext_getElem (by rw [cover_length, List.length_take, len]; simp) fun i h1 h2 => ?_
  have hi : i < 18 := by simpa using h1
  simp only [cover, List.getElem_map, List.getElem_range, List.getElem_take]
  congr 1
  rw [← List.getD_eq_getElem _ 0]
  split
  · rfl
  · have e : g.outs[i]? = some (.c 0) := by
      by_cases h : i < 9
      · exact ((pg.2 i h).resolve_left (by omega)).1
      · have := ((pg.2 (i - 9) (by omega)).resolve_left (by omega)).2; rwa [show 9 + (i - 9) = i by omega] at this
    rw [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, e]; rfl

theorem updates {up gx gm : Nat} {g g' : Fn} {inv : W} {P P' Q} (G : Gives F T) (ok : Shape.fine p = true) (lu : ∀ y, (F.fn up y).length = 18)
    (hg : T[gx]?.join = some g) (hg' : T[gm]?.join = some g') (pg : clears p.n g = true) (pg' : clears p.n g' = true)
    (z : (g.outs.drop 18).take 2 = [.c 0, .c 0])
    (t : sameFn (pickTable [up, gx].contains T 0) 1 (tieFn up 0) (viaFn gx p.n) = true)
    (t' : sameFn (pickTable [up, gm].contains T 0) 1 (tieFn up inv) (viaFn gm p.n) = true)
    (h : (upd p).Holds (g.eval F) P) (h' : (upd p).Holds (g'.eval F) P') (hz : (updZero p).Holds (g'.eval F) Q) : Updates p (F.fn up) inv := by
  obtain ⟨n2, n9, -⟩ := Shape.sizes ok
  refine ⟨lu, fun {a b A B A' B' M} ha hb sa sb hM e1 e2 => ?_, fun {a b A B M} ha hb sa sb hM => ?_⟩
  · rw [through G ok hg pg lu t ha.len hb.len]
    obtain ⟨-, l0, l9, k, r1, r2⟩ := upd_fact ok h ha hb sa sb hM (List.append_assoc ..).symm
    obtain ⟨a', b', e, la, lb⟩ := halves (F := F) pg n9 l0 l9
    have z0 : ∀ i, i < 2 → ∀ x, sAt (g.eval F x) (18 + i) = 0 := fun i hi x => by
      have : g.outs[18 + i]? = some (.c 0) := by
        have := congrArg (·[i]?) z
        simp only [List.getElem?_take, hi, if_true, List.getElem?_drop] at this
        rw [this]; interval_cases i <;> rfl
      rw [sAt, Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, this]; rfl
    rw [z0 0 (by omega), zero_mul, add_zero] at r1
    rw [z0 1 (by omega), zero_mul, add_zero] at r2
    exact ⟨a', b', (congrArg cover e).trans List.map_append, (eq_of_quotient e1 r1 (k 2 (by omega)).1 (k 2 (by omega)).2).1 ▸ la, (eq_of_quotient e2 r2 (k 3 (by omega)).1 (k 3 (by omega)).2).1 ▸ lb⟩
  · rw [through G ok hg' pg' lu t' ha.len hb.len]
    obtain ⟨w, l0, l9, k, r1, r2⟩ := upd_fact ok h' ha hb sa sb hM (List.append_assoc ..).symm
    obtain ⟨a', b', e, la, lb⟩ := halves (F := F) pg' n9 l0 l9
    simp only [Shape.fine, Bool.and_eq_true] at ok
    obtain ⟨o, -, c⟩ := Spec.use hz ok.1.1.1.1.1.1 ok.1.1.1.1.2 rfl rfl w
    have c0 := Congr.at c 0; have c1 := Congr.at c 1
    unfold Mat.words
    generalize g'.eval F _ = y at *
    have s0 := one_signed (rs := (updZero p).out.words) (i := 20) (x := y) (by decide : allRanged [small 20, small 21] [(20, 1)] = true)
    have s1 := one_signed (rs := (updZero p).out.words) (i := 21) (x := y) (by decide : allRanged [small 20, small 21] [(21, 1)] = true)
    generalize at' (updZero p).out.words _ = O at *
    simp [updZero, side, valWith, Slp.eval, Slp.runLines, Expr.eval, updIn] at c0 c1
    have k2 := k 2 (by omega); have k3 := k 3 (by omega)
    simp only [Nat.reduceAdd] at k2 k3
    refine ⟨a', b', _, _, _, _, (congrArg cover e).trans List.map_append, la, lb, k 0 (by omega), k 1 (by omega), ?_, ?_⟩
    · rw [← r1, show sAt _ 20 = 0 by omega, add_zero]
    · rw [← r2, show sAt _ 21 = 0 by omega, add_zero]

/-- What `divsteps` does. -/
def Groups (D : List W → List W) : Prop :=
  ∀ (s : State) (f g : W), s.f % 2 = 1 → |s.y| ≤ 2 ^ 40 → (2 : Int) ^ 30 ∣ f.toNat - -s.f → (2 : Int) ^ 30 ∣ g.toNat - s.g →
    D [f, g, word (-(s.y + 1))] = Mat.words (mat halfDelta s 30).conj ++ [word (-((run halfDelta s 30).y + 1))]

theorem and_low {f : W} {a : Int} (h : (2 : Int) ^ 30 ∣ f.toNat - a) : f &&& word (2 ^ 30 - 1) = word (a % 2 ^ 30) := by
  rw [← word_of_toNat f, word_and_low _ (by omega), emod_eq_of_dvd_sub h]

theorem groups {b id : Nat} (G : Gives F T) (c : ((T.drop b).take 32 == some stepFn :: repeats 3 b (b + 1) 30) = true) {l}
    (c' : isFn T l id (groupFn (b + 31)) = true) : Groups (F.fn id) := by
  intro s f g ho hy hf hg
  have st := G.part c (i := 0) rfl
  have c2 : ((T.drop (b + 1)).take (30 + 1) == repeats 3 b (b + 1) 30) = true := by
    have := congrArg (List.drop 1) (beq_iff_eq.1 c)
    rw [List.drop_take, List.drop_drop] at this
    exact beq_iff_eq.2 this
  rw [isFn_sound G c', group_eval, and_low hf, and_low hg]
  · obtain ⟨a, u, v, q, r, -⟩ := halvedGroup_holds (N := 30) (k := 30) (by omega) (by omega) (by omega) (by omega) s ho (by omega)
      (fh := word (-s.f / 2 ^ 30)) (gh := word (s.g / 2 ^ 30)) (dvd_word (by omega) (by simp)) (dvd_word (by omega) (by simp))
    simp only [Mat.words, ← a, ← u, ← v, ← q, ← r, halvedGroup, halvedFinish, List.cons_append, List.nil_append]
  · intro a g c
    exact repeats_keep G c2 (fun i x => x = [(Nat.repeat halvedStep i ⟨a, g, c⟩).a, (Nat.repeat halvedStep i ⟨a, g, c⟩).g,
      (Nat.repeat halvedStep i ⟨a, g, c⟩).c]) (fun _ _ e => e ▸ rfl) 30 (fun i x _ e => by rw [e, show F.fn b _ = _ from st _, step_eval]; rfl)
      30 (by omega) 0 _ (by omega) rfl

theorem Long.low_dvd {n : Nat} {l : List W} {v : Int} (h : Long n l v) (hn : 2 ≤ n) : (2 : Int) ^ 60 ∣ (l.getD 0 0).toNat - v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨r, e⟩ := num_two (b := 60) (s := 0) (n := k) (v := sAt l)
  have := u_of_s (h.low 0 (by omega)).1
  rw [← h.val, e]
  exact ⟨-(sAt l 1 + 2 ^ 60 * r), by simp only [uAt, Nat.zero_add] at *; rw [this]; ring⟩

theorem next_low {u v a b r : Int} {f g : W} (hf : (2 : Int) ^ 60 ∣ f.toNat - a) (hg : (2 : Int) ^ 60 ∣ g.toNat - b) (e : 2 ^ 30 * r = u * a + v * b) :
    (2 : Int) ^ 30 ∣ (sar (word u * f + word v * g) 30).toNat - r := by
  have h : (2 : Int) ^ 60 ∣ (word u * f + word v * g).toNat - 2 ^ 30 * r := by
    rw [← word_of_toNat f, ← word_of_toNat g, word_mul, word_mul, word_add, e]
    exact dvd_word (by omega) (by convert (hf.mul_left u).add (hg.mul_left v) using 1; ring)
  generalize word u * f + word v * g = w at *
  have := w.isLt
  have e1 := word_toNat (sar w 30).toInt
  rw [word_of_toInt, sar, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond] at e1
  unfold sar
  split at e1 <;> omega

/-- The state after `i` passes on `X`, from `e = c`. -/
def At (p : Shape) (X c : Int) (i : Nat) (x : List W) : Prop :=
  ∃ f g d e D E, x = cover f ++ cover g ++ (cover d ++ cover e) ++ [word (-((run halfDelta (start p.m X) (60 * i)).y + 1))] ∧
    Long p.n f (-(run halfDelta (start p.m X) (60 * i)).f) ∧ Long p.n g (run halfDelta (start p.m X) (60 * i)).g ∧ Long p.n d D ∧ Long p.n e E ∧
    Tracks p.m X c (-(run halfDelta (start p.m X) (60 * i)).f) D ∧ Tracks p.m X c (run halfDelta (start p.m X) (60 * i)).g E ∧
    |D| ≤ (i + 1) * p.m ∧ |E| ≤ (i + 1) * p.m ∧ (X = 0 → (p.m : Int) ∣ D)

theorem At.length {X c i x} (h : At p X c i x) : x.length = 37 := by
  obtain ⟨f, g, d, e, _, _, rfl, a, b, c, k, -⟩ := h
  simp [a.len, b.len, c.len, k.len]

theorem pass_keeps {gr up : Nat} {inv : W} (ok : Shape.fine p = true) (D : Groups (F.fn gr)) (U : Updates p (F.fn up) inv) {X c : Int}
    (h0 : 0 ≤ X) (hX : X ≤ p.m) {i : Nat} (hi : i < 31) {x : List W} (h : At p X c i x) : At p X c (i + 1) ((passFn gr up inv).eval F x) := by
  obtain ⟨n2, -, odd, m1, -⟩ := Shape.sizes ok
  have hM : (p.m : Int) % 2 = 1 := by omega
  obtain ⟨f, g, d, e, D0, E0, rfl, lf, lg, ld, le, td, te, sd, se, z⟩ := h
  have ho := run_odd halfDelta (start p.m X) hM (60 * i)
  have hy := run_y_abs_le halfDelta (start p.m X) (60 * i)
  have hb := run_abs_le halfDelta (start p.m X) hM (B := p.m) (by simp only [start]; rw [abs_le]; omega) (by simp only [start]; rw [abs_le]; omega) (60 * i)
  have hz : X = 0 → (run halfDelta (start p.m X) (60 * i)).g = 0 := fun h => (run_of_g_zero halfDelta (start p.m X) (Nat.zero_le _) h).1
  have es : run halfDelta (start p.m X) (60 * (i + 1)) = run halfDelta (run halfDelta (start p.m X) (60 * i)) (30 + 30) := by
    rw [show 60 * (i + 1) = 60 * i + (30 + 30) by ring, run_add, halfDelta_drop]
  simp only [start, abs_zero, zero_add] at hy
  unfold At
  rw [es]
  change |(run halfDelta (start p.m X) (60 * i)).y| ≤ _ at hy
  generalize run halfDelta (start p.m X) (60 * i) = s at *
  have f0 := lf.low_dvd n2; have g0 := lg.low_dvd n2
  have cut : (2 : Int) ^ 30 ∣ 2 ^ 60 := by norm_num
  obtain ⟨a1, a2⟩ := mat_spec halfDelta s ho 30
  have hy2 := run_y_abs_le halfDelta s 30
  have h1 := D s _ _ ho (by omega) (cut.trans f0) (cut.trans g0)
  have h2 := D (run halfDelta s 30) _ _ (run_odd _ _ ho 30) (by omega)
    (next_low (u := (mat halfDelta s 30).conj.u) (v := (mat halfDelta s 30).conj.v) f0 g0 (by simp only [Mat.conj]; linear_combination -a1))
    (next_low (u := (mat halfDelta s 30).conj.q) (v := (mat halfDelta s 30).conj.r) f0 g0 (by simp only [Mat.conj]; linear_combination a2))
  have er : run halfDelta (run halfDelta s 30) 30 = run halfDelta s (30 + 30) := by rw [run_add, halfDelta_drop]
  have em : (mat halfDelta (run halfDelta s 30) 30).conj.mul (mat halfDelta s 30).conj = (mat halfDelta s (30 + 30)).conj := by
    rw [mat_add, Mat.conj_mul, halfDelta_drop]
  rw [pass_eval lf.len lg.len ((cover_length _).trans ld.len) ((cover_length _).trans le.len) U.len h1 h2, er]
  simp only [word_mul, word_add]
  have rows : (mat halfDelta s (30 + 30)).conj.RowsLe (2 ^ 60) := (mat_rowsLe _ _ _).conj
  obtain ⟨m1, m2⟩ := mat_spec halfDelta s ho (30 + 30)
  have e1 : 2 ^ 60 * -(run halfDelta s (30 + 30)).f = (mat halfDelta s (30 + 30)).conj.u * -s.f + (mat halfDelta s (30 + 30)).conj.v * s.g := by
    simp only [Mat.conj]; linear_combination -m1
  have e2 : 2 ^ 60 * (run halfDelta s (30 + 30)).g = (mat halfDelta s (30 + 30)).conj.q * -s.f + (mat halfDelta s (30 + 30)).conj.r * s.g := by
    simp only [Mat.conj]; linear_combination m2
  have hi' : ((i : Int) + 1) * p.m ≤ 32 * p.m := mul_le_mul_of_nonneg_right (by omega) (by omega)
  obtain ⟨f', g', x1, lf', lg'⟩ := U.exact lf lg (by rw [abs_neg]; omega) (by omega) rows e1 e2
  obtain ⟨d', e', D1, E1, j, k, x2, ld', le', hj, hk, r1, r2⟩ := U.mod ld le (by omega) (by omega) rows
  rw [← em] at x1 x2
  refine ⟨f', g', d', e', D1, E1, ?_, lf', lg', ld', le', ?_, ?_, ?_, ?_, fun h => ?_⟩
  · rw [← x1, ← x2]; simp only [Mat.words, Mat.mul, List.append_assoc, List.cons_append, List.nil_append]
  · exact td.update (a := 1) (N := 60) (k := 60) hM te e1 (by rw [r1]; simp) (by simp)
  · exact td.update (a := 1) (N := 60) (k := 60) hM te e2 (by rw [r2]; simp) (by simp)
  · have := update_size (j := 0) (N := 60) (by omega) rows.1 sd se (by rw [abs_le]; omega) r1
    push_cast; linarith
  · have := update_size (j := 0) (N := 60) (by omega) rows.2 sd se (by rw [abs_le]; omega) r2
    push_cast; linarith
  · refine odd_dvd_of_dvd_pow_mul hM 60 ?_
    rw [r1, mat_of_g_zero _ _ (hz h)]
    simp only [Mat.conj, neg_zero, zero_mul, add_zero]
    exact ((z h).mul_left _).add (Dvd.intro_left _ rfl)

/-- The loop has ended, after all passes or at g = 0. -/
def Ended (p : Shape) (X c : Int) (N : Nat) (x : List W) : Prop :=
  ∃ i, i ≤ N ∧ At p X c i x ∧ (i = N ∨ (run halfDelta (start p.m X) (60 * i)).g = 0)

theorem stops_end {b pass m : Nat} (G : Gives F T) (c' : ((T.drop b).take (m + 1) == stops pass b m) = true) {X c : Int} {N : Nat} (n9 : p.n ≤ 9)
    (step : ∀ i x, i < N → At p X c i x → At p X c (i + 1) (F.fn pass x)) :
    ∀ j, j ≤ m → ∀ i x, i + j = N → At p X c i x → Ended p X c N (F.fn (b + j) x)
  | 0, _, i, x, hi, r => by rw [G.part c' (i := 0) rfl, id_eval r.length]; exact ⟨i, by omega, r, .inl hi⟩
  | j + 1, hj, i, x, hi, r => by
    have a := step i x (by omega) r
    have z := stops_end G c' n9 step j (by omega) (i + 1) _ (by omega) a
    rw [G.part c' (g := stopFn pass (b + j)) (by simp [stops, show j < m by omega])]
    rcases stop_eval r.length a.length (let ⟨_, _, h, _⟩ := z; h.length) with e | ⟨e, k⟩ <;> rw [e]
    · exact z
    · refine ⟨i + 1, by omega, a, .inr ?_⟩
      obtain ⟨f, g, d, e, _, _, x1, lf, lg, -⟩ := a
      rw [← lg.val, num_congr (v' := fun _ => 0) (s' := 0) fun t ht => ?_]
      · generalize p.n = n; induction n <;> simp [num, *]
      · have := k t (by omega)
        rw [x1, List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [cover_length, lf.len]; omega), cover_length, lf.len,
          List.getD_append _ _ _ _ (by rw [cover_length, lg.len]; omega), Nat.add_sub_cancel_left, cover_getD (by rw [lg.len]; omega), flip_flip] at this
        rw [sAt, Nat.zero_add, this]; rfl

/-- `f` takes nine words below `2m` to their residue. -/
def Reduces (m : Nat) (f : List W → List W) : Prop :=
  ∀ x, (f x).length = 9 ∧ (x.length = 9 → num 64 (uAt x) 0 9 < 2 * m → num 64 (uAt (f x)) 0 9 = num 64 (uAt x) 0 9 % m)

def longOk (n : Nat) (l : List W) (v : Int) : Bool :=
  l.length == 9 && (List.range (n - 1)).all (fun i => decide (0 ≤ sAt l (0 + i) ∧ sAt l (0 + i) < 2 ^ 60)) && num 60 (sAt l) 0 n == v &&
    (l.drop n).all (· == 0)

theorem Long.of {n l v} (h : longOk n l v = true) : Long n l v := by
  simp only [longOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getD_eq_getElem _ _ c]; exact h.2 _ (List.mem_drop_iff_getElem.2 ⟨i - n, by omega, by congr 1; omega⟩)
  · exact List.getD_eq_default _ _ (by omega)

theorem num_pad {b n : Nat} {v : Nat → Int} : ∀ {k}, n ≤ k → (∀ i, n ≤ i → v i = 0) → num b v 0 k = num b v 0 n := by
  intro k hk z
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [num, ih, Nat.zero_add, z k hk]; simp

/-- A number that is not negative and fits its limbs has limbs without sign, and conversely. -/
theorem Long.unsigned {n l v} (h : Long n l v) (hn : 1 ≤ n ∧ n ≤ 9) (h0 : 0 ≤ v) (h1 : v < 2 ^ (60 * n)) :
    (∀ i, i < 9 → uAt l i < 2 ^ 60) ∧ num 60 (uAt l) 0 9 = v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b0, b1⟩ := num_bounds (b := 60) h.low
  have e := h.val
  simp only [Nat.add_sub_cancel, num, Nat.mul_succ, pow_add, Nat.zero_add] at b0 b1 e h1
  have hp : (0 : Int) < 2 ^ (60 * k) := by positivity
  have all : ∀ i, 0 ≤ sAt l i ∧ sAt l i < 2 ^ 60 := fun i => by
    rcases lt_trichotomy i k with c | rfl | c
    · simpa using h.low i c
    · constructor <;> by_contra c <;> nlinarith
    · rw [sAt, h.rest i c]; decide
  refine ⟨fun i _ => by rw [u_of_s (all i).1]; exact (all i).2, ?_⟩
  rw [num_congr (v' := sAt l) (s' := 0) fun i _ => u_of_s (all _).1, num_pad hn.2 fun i hi => by rw [sAt, h.rest i hi]; rfl, h.val]

theorem Long.ofUnsigned {n : Nat} {l : List W} (len : l.length = 9) (hn : n ≤ 9) (h : ∀ i, i < 9 → uAt l i < 2 ^ 60) (h1 : num 60 (uAt l) 0 9 < 2 ^ (60 * n)) :
    Long n l (num 60 (uAt l) 0 9) := by
  have mono : ∀ k, ∀ i, i < k → uAt l i * 2 ^ (60 * i) ≤ num 60 (uAt l) 0 k := fun k => by
    induction k with
    | zero => omega
    | succ k ih =>
      intro i hi
      have := (uAt_lt l (0 + k)).1
      have := num_nonneg l 60 0 k
      have : 0 ≤ uAt l (0 + k) * 2 ^ (60 * k) := by positivity
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · have := ih i c; simp only [num]; omega
      · simp only [num, Nat.zero_add] at *; omega
  have z : ∀ i, n ≤ i → uAt l i = 0 := fun i hi => by
    by_cases c : i < 9
    · have := mono 9 i c
      have p : (2 : Int) ^ (60 * n) ≤ 2 ^ (60 * i) := pow_le_pow_right₀ (by norm_num) (by omega)
      have q : (0 : Int) < 2 ^ (60 * n) := by positivity
      have := (uAt_lt l i).1
      by_contra c; nlinarith [show 1 ≤ uAt l i by omega]
    · rw [uAt, List.getD_eq_default _ _ (by omega)]; rfl
  refine ⟨len, fun i hi => ?_, ?_, fun i hi => BitVec.eq_of_toNat_eq (by have := z i hi; unfold uAt at this; exact_mod_cast this)⟩
  · rw [Nat.zero_add, s_of_u (h i (by omega))]; exact ⟨(uAt_lt l i).1, h i (by omega)⟩
  · rw [num_pad hn z]; exact num_congr fun i hi => s_of_u (h _ (by omega))

theorem sign_word {f : W} : ∃ s : Int, (s = 1 ∨ s = -1) ∧ (1 - (f &&& 2)) <<< 54 = word (s * 2 ^ 54) ∧
    ∀ a : Int, a = 1 ∨ a = -1 → (2 : Int) ^ 60 ∣ f.toNat - a → s = a := by
  have b : (f &&& 2 = 0 ∧ f.toNat / 2 % 2 = 0) ∨ (f &&& 2 = 2 ∧ f.toNat / 2 % 2 = 1) := by
    have e : (f &&& 2).toNat = 2 * (f.toNat / 2 % 2) := by
      have h1 : (f.toNat &&& 2) / 2 ^ 1 = f.toNat / 2 ^ 1 &&& 2 / 2 ^ 1 := Nat.and_div_two_pow
      have h2 : (f.toNat &&& 2) % 2 ^ 1 = f.toNat % 2 ^ 1 &&& 2 % 2 ^ 1 := Nat.and_mod_two_pow
      rw [show 2 / 2 ^ 1 = 1 from rfl, Nat.and_one_is_mod] at h1
      rw [show 2 % 2 ^ 1 = 0 from rfl, Nat.and_zero] at h2
      rw [BitVec.toNat_and, show (2 : W).toNat = 2 from rfl]; omega
    rcases Nat.mod_two_eq_zero_or_one (f.toNat / 2) with b | b <;> rw [b] at e
    · exact .inl ⟨BitVec.eq_of_toNat_eq e, b⟩
    · exact .inr ⟨BitVec.eq_of_toNat_eq e, b⟩
  rcases b with ⟨e, b⟩ | ⟨e, b⟩
  · exact ⟨1, .inl rfl, by rw [e]; decide, fun a ha h => by omega⟩
  · exact ⟨-1, .inr rfl, by rw [e]; decide, fun a ha h => by omega⟩

theorem tail_gives {up lv rd : Nat} {inv : W} {P} (ok : Shape.fine p = true) (U : Updates p (F.fn up) inv) (L : leave.Holds (F.fn lv) P)
    (ll : ∀ y, (F.fn lv y).length = 9) (R : Reduces p.m (F.fn rd)) (km : longOk p.n (constWords 60 p.n p.m) p.m = true)
    {f d : List W} {A D : Int} (lf : Long p.n f A) (ld : Long p.n d D) (sd : |D| ≤ 31 * p.m) :
    ∃ s Y : Int, (A = 1 ∨ A = -1 → s = A) ∧ Y = num 64 (uAt ((tailFn p up lv rd inv).eval F (cover f ++ cover d))) 0 9 ∧ Y < p.m ∧ (p.m : Int) ∣ 64 * Y - s * D := by
  obtain ⟨n2, n9, odd, m1, m64, -⟩ := Shape.sizes ok
  have m64 : 64 * (p.m : Int) < 2 ^ (60 * p.n) := by exact_mod_cast m64
  obtain ⟨s, hs, e, k⟩ := sign_word (f := f.getD 0 0)
  obtain ⟨d', e', D1, _, j, _, x, ld', -, hj, -, r, -⟩ := U.mod (T := ⟨s * 2 ^ 54, 2 ^ 59, 0, 0⟩) ld (.of km) (by omega) (by rw [abs_le]; omega)
    (by rcases hs with rfl | rfl <;> simp [Mat.RowsLe])
  rw [tail_eval lf.len ((cover_length _).trans ld.len) U.len ll fun y => (R y).1, e]
  erw [show cover d ++ cover (constWords 60 p.n p.m) ++ [word (s * 2 ^ 54), word (2 ^ 59), 0, 0, inv] = _ ++ Mat.words ⟨s * 2 ^ 54, 2 ^ 59, 0, 0⟩ ++ [inv] from
    (List.append_assoc _ [_, _, _, _] [_]).symm, x, List.take_left' ((cover_length _).trans ld'.len), cover_cover]
  simp only at r
  rw [abs_le] at sd
  have : 0 ≤ j * p.m ∧ j * p.m ≤ 2 ^ 60 * p.m := by constructor <;> nlinarith
  have d0 : 0 ≤ D1 ∧ D1 < 2 * p.m := by rcases hs with rfl | rfl <;> constructor <;> linarith
  obtain ⟨u1, u2⟩ := ld'.unsigned (by omega) d0.1 (by omega)
  have l := (leave_fact L u1).trans u2
  refine ⟨s, _, fun h => k A h (lf.low_dvd n2), rfl, ?_⟩
  rw [(R _).2 (ll _) (by omega), l]
  refine ⟨Int.emod_lt_of_pos _ (by omega), odd_dvd_of_dvd_pow_mul (by omega) 54 ?_⟩
  have : (p.m : Int) ∣ D1 - D1 % p.m := Int.dvd_self_sub_emod
  convert (Dvd.intro_left (2 ^ 59 + j) rfl : (p.m : Int) ∣ _).sub (this.mul_left (2 ^ 60)) using 1
  linear_combination r

theorem inverse_gives {scale en rest tl N bits : Nat} {up lv rd : Nat} {inv : W} {P Q} (ok : Shape.fine p = true) (U : Updates p (F.fn up) inv)
    (L : leave.Holds (F.fn lv) P) (ll : ∀ y, (F.fn lv y).length = 9) (R : Reduces p.m (F.fn rd)) (E : enter.Holds (F.fn en) Q)
    (le : ∀ y, (F.fn en y).length = 9) (ht : ∀ x, F.fn tl x = (tailFn p up lv rd inv).eval F x)
    (km : longOk p.n (constWords 60 p.n p.m) p.m = true) (k0 : longOk p.n (constWords 60 p.n (-p.m)) (-p.m) = true)
    (k1 : longOk p.n (constWords 60 p.n 0) 0 = true) (k2 : longOk p.n (constWords 60 p.n (64 * scale % p.m)) (64 * scale % p.m) = true)
    (hN : N ≤ 30 ∧ 129 * bits ≤ 56 * (60 * N) + 110 ∧ p.m ≤ 2 ^ bits) [hp : Fact p.m.Prime]
    (loop : ∀ (X : Int) x, 0 ≤ X → X ≤ p.m → At p X (64 * scale % p.m) 0 x → Ended p X (64 * scale % p.m) N (F.fn rest x))
    {x : List W} (l : x.length = 9) (hx : val 64 x < p.m) :
    val 64 ((inverseFn p scale en rest tl).eval F x) < p.m ∧
      (val 64 ((inverseFn p scale en rest tl).eval F x) : ZMod p.m) = scale * (val 64 x : ZMod p.m)⁻¹ := by
  obtain ⟨n2, n9, odd, m1, m64, m540⟩ := Shape.sizes ok
  have m64 : 64 * (p.m : Int) < 2 ^ (60 * p.n) := by exact_mod_cast m64
  have m540 : 2 * (p.m : Int) < 2 ^ 540 := by exact_mod_cast m540
  have vx := val_num 64 x
  rw [l] at vx
  have hX : num 64 (uAt x) 0 9 < p.m := by rw [← vx]; exact_mod_cast hx
  obtain ⟨e1, e2⟩ := enter_fact E (x := x) (by have := word_le x (show 8 < 9 by omega); by_contra c; norm_num at *; nlinarith)
  have lg := Long.ofUnsigned (n := p.n) (le x) n9 e1 (by omega)
  rw [e2, ← vx] at lg
  have mp : (0 : Int) < p.m := by omega
  have c0 := Int.emod_nonneg (64 * scale) mp.ne'; have c1 := Int.emod_lt_of_pos (64 * scale) mp
  obtain ⟨i, hi, ⟨f, g, d, e, D, E', x1, lf, lg', ld, le', td, -, sd, -, z⟩, fin⟩ := loop (val 64 x) _ (by omega) (by omega)
    ⟨_, _, _, _, 0, _, rfl, .of k0, lg, .of k1, .of k2, by simp [Tracks, start, run], by simp [Tracks, start, run, mul_comm], by simp,
      by rw [abs_le]; push_cast; omega, fun _ => dvd_zero _⟩
  have lt : ∀ y, (F.fn tl y).length = 9 := fun y => by rw [ht, eval_length]; rfl
  rw [inverse_eval l (le x) lt ((cover_length _).trans lf.len) ((cover_length _).trans lg'.len) ((cover_length _).trans ld.len) ((cover_length _).trans le'.len) x1, ht]
  obtain ⟨s, Y, hs, hY, y1, y2⟩ := tail_gives ok U L ll R km lf ld (sd.trans (mul_le_mul_of_nonneg_right (by omega) mp.le))
  have vy := val_num 64 ((tailFn p up lv rd inv).eval F (cover f ++ cover d))
  rw [eval_length, show (tailFn p up lv rd inv).outs.length = 9 from rfl, ← hY] at vy
  generalize val 64 ((tailFn p up lv rd inv).eval F (cover f ++ cover d)) = y at *
  subst vy
  refine ⟨by exact_mod_cast y1, ?_⟩
  have cast : ∀ {a : Int}, (p.m : Int) ∣ a → (a : ZMod p.m) = 0 := fun h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  by_cases x0 : val 64 x = 0
  · have := cast (odd_dvd_of_dvd_pow_mul (M := p.m) (a := y) (by omega) 6 (by
      convert y2.add ((z (by omega)).mul_left s) using 1; ring))
    rw [x0]; simpa using this
  · have gcd : Int.gcd p.m (val 64 x) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have unit : -(run halfDelta (start p.m (val 64 x)) (60 * i)).f = 1 ∨ -(run halfDelta (start p.m (val 64 x)) (60 * i)).f = -1 := by
      rcases fin with rfl | fin
      · have := halfDelta_unit hN.2.1 (Input.of_le (b := bits) (f := p.m) (g := val 64 x) (by omega) (by omega) (by omega) (by exact_mod_cast hN.2.2)) gcd
        omega
      · have := run_gcd halfDelta (start p.m (val 64 x)) (show (p.m : Int) % 2 = 1 by omega) (60 * i)
        rw [fin, Int.gcd_zero_right] at this
        replace this := this.trans gcd
        omega
    rw [← hs unit] at td
    have ss : s * s = 1 := by rw [hs unit]; rcases unit with h | h <;> rw [h] <;> rfl
    have c : (p.m : Int) ∣ 64 * scale - 64 * scale % p.m := Int.dvd_self_sub_emod
    have := cast (odd_dvd_of_dvd_pow_mul (M := p.m) (a := y * val 64 x - scale) (by omega) 6 (by
      convert ((y2.mul_left (val 64 x)).add (td.mul_left s)).sub c using 1
      linear_combination (64 * scale % p.m : Int) * ss))
    have nz : (val 64 x : ZMod p.m) ≠ 0 := fun h => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
    push_cast at this
    rw [eq_mul_inv_iff_mul_eq₀ nz]; exact sub_eq_zero.1 this

end NistP.GoSmall.Words.Modulus
