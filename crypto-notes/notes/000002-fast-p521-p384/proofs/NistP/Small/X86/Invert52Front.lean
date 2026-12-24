import NistP.Small.X86.Invert52Words
import NistP.Cert.Inv.ByteSteps
/-! # INVERT with IFMA: the two groups of steps of a pass -/
namespace NistP.Small.X86.Inv52
open Isa NistP.Inversion NistP.Cert.Inv.Neon NistP.Cert.Inv.Byte
variable {F : Calls}

theorem mux_less (a b u v : W) : mux (Op.eval (.ovfSub 64) a b 0 ^^^ c1 (a - b) 63 1) u v = if a.toInt < b.toInt then u else v := by
  have x (p q : Bool) : W.ofBool p ^^^ W.ofBool q = W.ofBool (p != q) := by cases p <;> cases q <;> rfl
  have s (w : W) : W.sval w 64 = w.toInt := by have := w.isLt; simp only [W.sval, BitVec.toInt]; split <;> split <;> omega
  have := a.isLt; have := b.isLt
  simp only [Op.eval, s, sign_bit, x, mux_bool]
  congr 1
  simp only [BitVec.toInt, BitVec.toNat_sub, bne_iff_ne, ne_eq, eq_iff_iff, show (0 : W).toNat = 0 from rfl]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split <;> split <;> split <;> omega

theorem ending_eq (a g y r : W) : ending.eval F [a, g, y, r] = last.eval F [a, g, y, r] := by
  have e (z : W) : mux (Op.eval (.ovfSub 64) 64 z 0 ^^^ c1 (64 - z) 63 1) z 64 = mux (Op.eval (.ovfSub 64) z 64 0 ^^^ c1 (z - 64) 63 1) 64 z := by
    rw [mux_less, mux_less]; split <;> split <;> first | rfl | omega | exact BitVec.eq_of_toInt_eq (by omega)
  let z := r + (Op.eval (.sext 8) y 0 0 ^^^ sar (Op.eval (.sext 8) y 0 0) 63)
  let f (c : W) : List W := [mux (below y g) (sar g 1) a, bz a g + sar g 1, sar (Op.eval (.sext 8) y 0 0) 63 ^^^ (0 - 0 - (below y g &&& 1)) ^^^ c, z - c]
  have l : ending.eval F [a, g, y, r] = f (mux (Op.eval (.ovfSub 64) 64 z 0 ^^^ c1 (64 - z) 63 1) z 64) := by kernel_rfl
  have m : last.eval F [a, g, y, r] = f (mux (Op.eval (.ovfSub 64) z 64 0 ^^^ c1 (z - 64) 63 1) 64 z) := by kernel_rfl
  rw [l, m, e]

def Fixed (F : Calls) : Prop := ∀ i f, parts[i]? = some f → ∀ x, F.fn i x = f.eval F x

/-- The low bits, with a marker of the sign ε -/
def marked (ε : ℤ) (s : State) : State := ⟨s.y, s.f % 2 ^ 26, s.g % 2 ^ 26 + ε * 2 ^ 53⟩

theorem rows (r : Rule) (s : State) (ho : s.f % 2 = 1) {N c : ℕ} (h : N + c = 26) (ε : ℤ) : let T := groupMat r s N c
    ∃ f g, Row (s.f % 2 ^ 26) (s.g % 2 ^ 26) (s.f / 2 ^ 26) (s.g / 2 ^ 26) f (run r s N).f T.u T.v ∧
      Row (s.f % 2 ^ 26) (s.g % 2 ^ 26) (s.f / 2 ^ 26) (s.g / 2 ^ 26) g (run r s N).g T.q T.r ∧
      run r (marked ε s) N = ⟨(run r s N).y, f + 2 ^ 27 * (ε * T.v), g + 2 ^ 27 * (ε * T.r)⟩ := by
  obtain ⟨m1, m2, z1, z2, er, -⟩ := group_ints r s ho (N := N) (by omega) c
  obtain ⟨n1, n2⟩ := groupMat_rows r s N c
  have o := s.low_odd ho (by norm_num : 0 < 26)
  have ep := run_packed r (s.low 26) o N (ε * 2 ^ (27 + c))
  have em : mat r (s.low 26) N = mat r s N := by
    have := (run_add_high r (s.low 26) o N c (s.f / 2 ^ 26) (s.g / 2 ^ 26)).2
    rw [h] at this; rw [← this]; congr 1; cases s; simp only [State.low, State.mk.injEq, true_and]; omega
  have p : (2 : ℤ) ^ 26 = 2 ^ c * 2 ^ N := by rw [← pow_add, add_comm, h]
  rw [h] at n1 n2
  rw [show 26 - N = c by omega] at er
  refine ⟨_, _, ⟨?_, ?_, z1, n1⟩, ⟨?_, ?_, z2, n2⟩, ?_⟩ <;> simp only [groupMat, Mat.scale]
  · linear_combination 2 ^ c * m1 + (run r (s.low 26) N).f * p
  · rw [er]; ring
  · linear_combination 2 ^ c * m2 + (run r (s.low 26) N).g * p
  · rw [er]; ring
  · rw [mul_assoc, ← pow_add, show 27 + c + N = 53 by omega, em] at ep
    refine ep.trans ?_
    rw [er]; simp only [State.mk.injEq, pow_add, true_and]; constructor <;> ring

/-- A first step and t more with the short counter c, which stands for that of s. -/
theorem group (I : Fixed F) {f k t : ℕ} (hf : ∀ x, F.fn f x = (first (k % 3)).eval F x) (hk : k % 3 ≠ 1) {s : State} (hs : s.Fits (2 ^ 56)) {i y : W} {c d m : ℤ}
    (hi : Md 8 i (128 * s.g)) (hy : ((y.toNat % 256 : ℕ) : ℤ) = ((if k % 3 = 0 then 128 else 127) - c) % 256) (sh : Shadow m d c s.y)
    (h1 : (periodThree.drop k).incs (t + 1) < m) (h2 : |c| + (periodThree.drop k).incs (t + 1) ≤ 126) : let s' := run (periodThree.drop k) s (t + 1)
    ∃ y' n c', (steps f (k + 1) t).eval F [word (64 * s.f), i, word (64 * s.g), y] = [word (64 * s'.f), word (128 * s'.g), y', n] ∧
      Rep (k + t + 1) (word (64 * s'.f)) y' n ⟨c', s'.f, s'.g⟩ ∧ Shadow (m - (periodThree.drop k).incs (t + 1)) d c' s'.y ∧ |c'| ≤ |c| + (periodThree.drop k).incs (t + 1) := by
  have z := incs_le (periodThree.drop k) (Nat.zero_le (t + 1)); have l := (periodThree.drop k).incs_mono t
  obtain ⟨e1, e2, -, e3, e4⟩ := sh.run (periodThree.drop k) (fun j => by unfold Rule.drop periodThree; split <;> rfl) s.f s.g (t + 1) h1
  obtain ⟨a, y', n, e, r⟩ := steps_rep (F := F) (fun j hj => by interval_cases j <;> exact I _ _ rfl) (f := f) (k := k) (t := t) (x := [word (64 * s.f), i, word (64 * s.g), y])
    (s := ⟨c, s.f, s.g⟩) hs (by simp only; omega) rfl (by
      rw [hf, first_eval _ (by omega)]
      exact step_rep (n := 0) ⟨rfl, hy, fun h => absurd h hk⟩ (by unfold Md at hi; show ((i.toNat % 256 : ℕ) : ℤ) = 128 * s.g % 256; omega) rfl hs.1 (by show |c| ≤ 126; have : (periodThree.drop k).incs 0 = 0 := rfl; omega))
  rw [e2] at e
  obtain rfl : a = _ := r.1.trans (by rw [e1])
  exact ⟨y', n, (run (periodThree.drop k) ⟨c, s.f, s.g⟩ (t + 1)).y, e, ⟨rfl, r.2⟩, e3, e4⟩

/-- The first seven words stand for the state s. -/
def Short (s : State) (v : ℕ → W) : Prop := ∃ c d : ℤ, v 0 = word (64 * (s.f % 2 ^ 26)) ∧ Md 8 (v 1) (128 * s.g) ∧ v 2 = word (64 * (marked 1 s).g) ∧
  (((v 3).toNat % 256 : ℕ) : ℤ) = (128 - c) % 256 ∧ v 4 = word (-d) ∧ v 5 = v 0 ∧ v 6 = word (64 * (s.g % 2 ^ 26)) ∧ |c| ≤ 64 ∧ Shadow 62 d c s.y

def flip (s : State) : State := ⟨s.y, -s.f, -s.g⟩

theorem fits {ε : ℤ} (h : ε = 1 ∨ ε = -1) {s : State} (ho : s.f % 2 = 1) : (marked ε s).Fits (2 ^ 56) := by simp only [State.Fits, marked]; omega

theorem front_spec (I : Fixed F) {s : State} (ho : s.f % 2 = 1) (hy : |s.y| < 2 ^ 39) {v : ℕ → W} (h : Short s v) {fh gh fw gw : W}
    (h1 : Md 26 fh (s.f / 2 ^ 26)) (h2 : Md 26 gh (s.g / 2 ^ 26)) (h3 : Md 52 fw (s.f / 2 ^ 26)) (h4 : Md 52 gw (s.g / 2 ^ 26 - 2 ^ 27)) :
    let o := ((F.fn 18 [v 0, v 1, v 2, v 3, v 4, v 5, v 6, fh, gh, fw, gw]).getD · 0)
    let T := mat periodThree s 26; let T' := (mat (periodThree.drop 26) (run periodThree s 26) 25).scale (-2)
    Short (flip (run periodThree s 51)) o ∧ Column true (o 7) (o 8) (o 13) T'.u T'.v ∧ Column true (o 7) (o 8) (o 14) T'.q T'.r ∧
      Md 32 (o 9) T.u ∧ Md 32 (o 10) T.q ∧ Md 32 (o 11) T.v ∧ Md 32 (o 12) T.r := by
  have e (x : List W) : front.eval F x = let x := (x.getD · 0); let at' (l : List W) (j : ℕ) := l.getD j 0
      let n := F.fn 8 [x 5, x 6]; let s := F.fn 6 [x 0, x 1, x 2, x 3]; let j := F.fn 10 [at' s 0, at' s 1, at' (F.fn 9 [at' n 1, x 7, x 8]) 0]
      let u := F.fn 12 [at' n 0, at' n 1, at' j 3]; let q := F.fn 12 [at' n 0, at' n 1, at' j 4]
      let f := F.fn 14 [at' j 3, at' u 0, at' u 1, x 9, x 10]; let g := F.fn 14 [at' j 4, at' q 0, at' q 1, x 9, x 10]
      let n := F.fn 8 [at' j 0, at' j 2]; let s := F.fn 7 [at' j 0, at' j 1, at' j 2 + word (-2 ^ 59), at' s 2]; let s := F.fn 5 [at' s 0, at' s 1, at' s 2, x 4]
      let i := F.fn 11 [at' s 0, at' s 1, at' (F.fn 9 [at' n 1, at' f 0, at' g 0]) 0]
      [at' i 0, at' i 1, at' i 2 + word (2 ^ 59), at' s 2, at' s 3, at' i 0, at' i 2, at' n 0, at' n 1, at' u 0, at' q 0, at' u 1, at' q 1, at' i 3, at' i 4] := by kernel_rfl
  obtain ⟨c, d, v0, v1, v2, v3, v4, v5, v6, hc, sh⟩ := h
  have low (z : ℤ) : 0 ≤ z % 2 ^ 26 ∧ z % 2 ^ 26 < 2 ^ 26 := by omega
  have mk {ε g : ℤ} {i : W} (h : Md 8 i (128 * g)) : Md 8 i (128 * (g % 2 ^ 26 + ε * 2 ^ 53)) := by unfold Md at *; omega
  -- the first group
  obtain ⟨f1, g1, R, S, er⟩ := rows periodThree s ho (N := 26) (c := 0) rfl 1
  obtain ⟨na, nb, e1, rt⟩ := ratio_spec (F := F) (f := s.f % 2 ^ 26) (g := s.g % 2 ^ 26) (by omega) (low _) (low _)
  obtain ⟨y1, n1, c1, e2, r1, sh1, hc1⟩ := group I (f := 3) (k := 0) (t := 25) (I 3 _ rfl) (by decide) (fits (.inl rfl) ho) (mk v1) v3 sh (by decide) (by
    rw [show (periodThree.drop 0).incs (25 + 1) = 17 by decide]; omega)
  rw [show (periodThree.drop 0).incs (25 + 1) = 17 by decide] at sh1 hc1
  rw [show periodThree.drop 0 = periodThree from periodThree_drop 0, er] at e2 r1 sh1
  obtain ⟨i0, hi0, -, b0⟩ := id rt
  obtain ⟨w0, e3, hw0⟩ := gamma_spec (F := F) b0 h1 h2
  obtain ⟨j1, e4, hj1⟩ := joint_spec (F := F) R S hi0 hw0 false
  obtain ⟨u, e5, hu⟩ := R.column rt false F
  obtain ⟨q, e6, hq⟩ := S.column rt false F
  simp only [signOf, Bool.false_eq_true, if_false, one_mul] at e2 e4 e5 e6 hu hq
  obtain ⟨fh', e7, hf'⟩ := R.middle (F := F) hu h3 h4
  obtain ⟨gh', e8, hg'⟩ := S.middle (F := F) hq h3 h4
  -- the second
  have o1 := run_odd periodThree s ho 26
  have y26 := run_y_abs_le periodThree s 26
  have es : run periodThree s 51 = run (periodThree.drop 26) (run periodThree s 26) 25 := run_add _ _ 26 25
  rw [es]
  simp only [groupMat, Mat.scale, pow_zero, one_mul] at e2 e4 e5 e6 e7 e8 hu hq
  replace r1 := r1.2.1
  dsimp only at r1 sh1
  clear er R S es
  generalize mat periodThree s 26 = T at *
  generalize run periodThree s 26 = t at *
  obtain ⟨f2, g2, R', S', er'⟩ := rows (periodThree.drop 26) t o1 (N := 25) (c := 1) rfl (-1)
  obtain ⟨na', nb', e9, rt'⟩ := ratio_spec (F := F) (f := t.f % 2 ^ 26) (g := t.g % 2 ^ 26) (by omega) (low _) (low _)
  have ft := fits (.inr rfl) o1
  obtain ⟨y2, n2, c2, e10, r2, sh2, hc2⟩ := group I (f := 4) (k := 26) (t := 23) (I 4 _ rfl) (by decide) ft (mk hj1) r1 sh1 (by decide) (by
    rw [show (periodThree.drop 26).incs (23 + 1) = 16 by decide]; omega)
  rw [show (periodThree.drop 26).incs (23 + 1) = 16 by decide] at sh2 hc2
  have y24 := run_y_abs_le (periodThree.drop 26) (marked (-1) t) (23 + 1)
  have f24 := ft.run (by norm_num) (periodThree.drop 26) (23 + 1)
  change step (periodThree 2) (run (periodThree.drop 26) (marked (-1) t) (23 + 1)) = _ at er'
  generalize run (periodThree.drop 26) (marked (-1) t) (23 + 1) = z at *
  obtain ⟨y3, c3, d3, e11, hy3, hc3, sh3⟩ := last_rep F (k := 50) rfl r2 f24 sh2 (by norm_num) (by simp only; omega) (by simp only [marked] at y24; omega)
  obtain ⟨a1, a2, -⟩ := sh2.step (by norm_num) (periodThree 2) rfl z.f z.g
  rw [a1, a2, ← ending_eq] at e11
  rw [er'] at e11 sh3
  obtain ⟨i1, hi1, -, b1⟩ := id rt'
  obtain ⟨w1, e12, hw1⟩ := gamma_spec (F := F) b1 hf' hg'
  obtain ⟨j2, e13, hj2⟩ := joint_spec (F := F) R' S' hi1 hw1 true
  have k1 := R'.column rt' true; have k2 := S'.column rt' true
  have a : word (64 * (t.g % 2 ^ 26)) + word (-2 ^ 59) = word (64 * (marked (-1) t).g) := by rw [word_add]; congr 1; simp only [marked]; ring
  simp only [signOf, if_true, marked, groupMat, Mat.scale] at e2 e10 e11 e13 k1 k2 v2 a
  simp only [I 18 _ rfl, e, List.getD_cons_zero, List.getD_cons_succ, v0, v2, v4, v5, v6, I 8 _ rfl, I 6 _ rfl, I 10 _ rfl, I 9 _ rfl, I 12 _ rfl, I 14 _ rfl, I 7 _ rfl, I 5 _ rfl, I 11 _ rfl,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, a, e10, e11, e12, e13]
  refine ⟨⟨c3, d3, by simp [flip], hj2.congr ⟨(run (periodThree.drop 26) t 25).g, by simp only [flip]; ring⟩, ?_, hy3, rfl, rfl, by simp [flip], hc3, sh3⟩, by convert k1 using 1 <;> simp only [Mat.scale, List.getD_cons_zero, List.getD_cons_succ] <;> ring, by convert k2 using 1 <;> simp only [Mat.scale, List.getD_cons_zero, List.getD_cons_succ] <;> ring,
    hu, hq, md_w _, md_w _⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, word_add, flip, marked]; congr 1; ring_nf

end NistP.Small.X86.Inv52
