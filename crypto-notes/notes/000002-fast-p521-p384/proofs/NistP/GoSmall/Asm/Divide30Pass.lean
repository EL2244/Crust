import NistP.GoSmall.Asm.Divide30Long
/-! # A pass of divide30 -/
namespace NistP.GoSmall.Asm.Divide30
open Isa NistP.Inversion NistP.Cert.Inv
open Neon (Md c1 c2 c1_toNat c2_toNat upW sx)
open Divide (mu wordF wordG Counts Words)
set_option exponentiation.threshold 600
variable {F : Calls}

theorem sval_of {a : W} {x : ℤ} (h : Md 32 a x) (b : -2 ^ 31 ≤ x ∧ x < 2 ^ 31) : a.sval 32 = x := by
  unfold Md at h; simp only [W.sval]; split <;> omega

def halves (u : W) : W := BitVec.ofNat 64 (((0 : W).toNat >>> 0) % 2 ^ 6 + 2 ^ 6 * ((u.toNat >>> 0) % 2 ^ 26 + 2 ^ 26 * (((0 : W).toNat >>> 0) % 2 ^ 6 + 2 ^ 6 * ((u.toNat >>> 32) % 2 ^ 26 + 2 ^ 26 * 0))))
theorem halves_md {u : W} {x : ℤ} (h : Md 32 u x) : Md 32 (halves u) (2 ^ 6 * x) := by
  have : (halves u).toNat = (64 * (u.toNat % 2 ^ 26 + 2 ^ 26 * (64 * (u.toNat >>> 32 % 2 ^ 26)))) % 2 ^ 64 := by simp [halves]
  generalize u.toNat >>> 32 = s at this
  unfold Md at *; omega

theorem column_eval (a b i : W) : column.eval F [a, b, i] = let v := sar (sx 32 (c1 (a + word (2 ^ 37)) 32 32)) 6; [halves (mu (c2 0 0 24 a 7 40 - mu b v) i), upW v 6 26] := by kernel_rfl

theorem high {a : ℤ} (h : |a| < 2 ^ 62 + 2 ^ 40) : sx 32 (c1 (word a) 32 32) = word (a / 2 ^ 32) := by
  have := word_toNat a
  rw [abs_lt] at h
  refine congrArg word (sval_of ?_ (by omega))
  unfold Md; rw [c1_toNat _ _ (by omega)]; omega

theorem lowered (a : ℤ) : Md 32 (c2 0 0 24 (word (128 * a)) 7 40) (2 ^ 24 * a) := by
  have := word_toNat (128 * a)
  unfold Md; rw [c2_toNat _ _ _ _ (by omega)]; simp only [show (0 : W).toNat = 0 from rfl]; omega

theorem column_spec {f g u v z I : ℤ} (hI : (2 : ℤ) ^ 32 ∣ I * f - 1) (h : 2 ^ 24 * z = u * f + v * g) (hz : |z| < 2 ^ 24) (hu : |u| + |v| ≤ 2 ^ 24) {b i : W} (hb : Md 32 b g)
    (hi : Md 32 i I) : ∃ p q, column.eval F [word (128 * (z + 2 ^ 31 * v)), b, i] = [p, q] ∧ p.sval 32 = 2 ^ 6 * u ∧ q.sval 32 = 2 ^ 6 * v := by
  have v1 : |v| ≤ 2 ^ 24 := (le_add_of_nonneg_left (abs_nonneg _)).trans hu
  have u1 : |u| ≤ 2 ^ 24 := (le_add_of_nonneg_right (abs_nonneg _)).trans hu
  have m := Divide.first_entry hI h ((lowered (z + 2 ^ 31 * v)).congr ⟨2 ^ 23 * v, by ring⟩) hb (Md.word (by omega) v) hi
  clear hI h hu hi hb
  rw [abs_lt] at hz; rw [abs_le] at v1 u1
  have ev : sar (sx 32 (c1 (word (128 * (z + 2 ^ 31 * v)) + word (2 ^ 37)) 32 32)) 6 = word v := by
    rw [word_add, high (by rw [abs_lt]; omega), sar_word (by omega) (by omega)]; congr 1; omega
  simp only [column_eval, ev]
  exact ⟨_, _, rfl, sval_of (halves_md m) (by omega), sval_of ((Md.word (k := 26) (by omega) v).up (k := 6) (by omega)) (by omega)⟩

theorem group_spec (H : Words F) (col : ∀ x, F.fn 8 x = column.eval F x) {s : State} (ho : s.f % 2 = 1) (hy : |s.y| ≤ 110) {y fh gh : W} (c : Counts y s.y)
    (hf : Md 24 fh (s.f / 2 ^ 24)) (hg : Md 24 gh (s.g / 2 ^ 24)) :
    let T := (mat periodThree s 24).times (2 ^ 6)
    let s' := run periodThree s 24
    ∃ y' u v q r, group.eval F [wordF s.f, wordG s.g, y, fh, gh] = [wordF s'.f, wordG s'.g, y', u, v, q, r] ∧ Counts y' s'.y ∧
      u.sval 32 = T.u ∧ v.sval 32 = T.v ∧ q.sval 32 = T.q ∧ r.sval 32 = T.r := by
  intro T s'
  obtain ⟨i, I, y', n, e1, mi, hi, e2, c', e3⟩ := H.spec ho hy c hf hg
  have e (a b : W) : group.eval F [a, b, y, fh, gh] =
      let i := (F.fn 5 [a]).getD 0 0; let g := c1 b 7 57; let s := F.fn 3 [a, b, y, 0]
      let j := F.fn 7 [s.getD 0 0, s.getD 1 0, (F.fn 6 [g, i, fh, gh]).getD 0 0]
      let p := F.fn 8 [s.getD 0 0 + s.getD 0 0, g, i]; let q := F.fn 8 [s.getD 1 0, g, i]
      [j.getD 0 0, j.getD 1 0, s.getD 2 0, p.getD 0 0, p.getD 1 0, q.getD 0 0, q.getD 1 0] := by kernel_rfl
  obtain ⟨z1, z2⟩ := run_low_abs_lt periodThree s ho (N := 24) (by omega) 24
  obtain ⟨n1, n2⟩ := mat_rowsLe periodThree s 24
  obtain ⟨m1, m2⟩ := mat_spec periodThree (s.low 24) (s.low_odd ho (by omega)) 24
  rw [(mat_low periodThree s ho 24).1] at m1 m2
  obtain ⟨u, v, a, hu, hv⟩ := column_spec (F := F) hi m1 z1 n1 (Divide.low_g _) mi
  obtain ⟨q, r, b, hq, hr⟩ := column_spec (F := F) hi m2 z2 n2 (Divide.low_g _) mi
  refine ⟨y', u, v, q, r, ?_, c', hu, hv, hq, hr⟩
  simp only [e, e1, e2, List.getD_cons_zero, List.getD_cons_succ, e3, col, word_add]
  rw [show ∀ a : ℤ, 64 * a + 64 * a = 128 * a from fun a => by ring]
  simp only [State.low] at a b ⊢
  rw [a, b]; rfl

theorem small {w : W} (h : w.toNat < 2 ^ 30) : w.toInt = w.toNat := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

theorem low_two {y : ℕ → W} (t : Fitted y) {l} (hl : l < 4) : ∃ r, number y 4 l = (y (4 + l)).toNat + 2 ^ 30 * (y (8 + l)).toNat + 2 ^ 60 * r := by
  obtain ⟨r, e⟩ := num_two (b := 30) (s := 0) (n := 17) (v := fun k => (y (4 + 4 * k + l)).toInt)
  exact ⟨r, by rw [number, e, small (t l hl 0 (by omega)), small (t l hl (0 + 1) (by omega))]⟩

theorem above_spec {y : ℕ → W} (t : Fitted y) {l} (hl : l < 4) : Md 24 ((above.eval F [y (4 + l), y (8 + l)]).getD 0 0) (number y 4 l / 2 ^ 24) := by
  have e (a b : W) : above.eval F [a, b] = [c1 a 24 40 ||| upW b 6 58] := by kernel_rfl
  obtain ⟨r, h⟩ := low_two t hl
  have a := t l hl 0 (by omega); have b := t l hl 1 (by omega)
  rw [show 4 + 4 * 1 + l = 8 + l by omega] at b
  rw [e, h, List.getD_cons_zero]
  generalize y (4 + l) = p at *; generalize y (8 + l) = q at *
  have : (c1 p 24 40 ||| upW q 6 58).toNat = 2 ^ 6 * q.toNat + p.toNat / 2 ^ 24 := by
    rw [BitVec.toNat_or, upW, c1_toNat _ _ (by omega), c2_toNat _ _ _ _ (by omega), Nat.or_comm, Nat.two_pow_add_eq_or_of_lt (by omega)]
    congr 1 <;> simp <;> omega
  unfold Md; omega

theorem any_zero {y : ℕ → W} (h : (any.eval F ((List.range 20).map fun k => y (4 * k + 1))).getD 0 0 = 0) : number y 4 1 = 0 := by
  have e : (any.eval F ((List.range 20).map fun k => y (4 * k + 1))).getD 0 0 = (List.range 19).foldl (fun z k => z ||| y (4 * (k + 1) + 1)) (y 1) := by kernel_rfl
  have go : ∀ n, (List.range n).foldl (fun z k => z ||| y (4 * (k + 1) + 1)) (y 1) = 0 → num 30 (fun k => (y (4 + 4 * k + 1)).toInt) 0 n = 0 := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, num]
      intro z
      obtain ⟨a, b⟩ := BitVec.or_eq_zero_iff.1 z
      rw [ih a, show 4 + 4 * (0 + n) + 1 = 4 * (n + 1) + 1 by omega, b]; simp
  exact go 19 (e ▸ h)

structure Parts (F : Calls) : Prop extends Long F where
  words : Words F
  group : ∀ x, F.fn 14 x = Divide30.group.eval F x
  row : ∀ x, F.fn 8 x = Divide30.column.eval F x
  above : ∀ x, F.fn 9 x = Divide30.above.eval F x
  any : ∀ x, F.fn 13 x = Divide30.any.eval F x
  clamp : ∀ x, F.fn 4 x = Byte.clamp.eval F x

/-- The state before pass i. -/
def At (M c X : ℤ) (i : ℕ) (y : ℕ → W) : Prop :=
  ∃ f g d e P n w, Waits periodThree M c X 30 24 i f g d e P ∧ (|f| ≤ M ∧ |g| ≤ M) ∧ Holds y f g d e ∧ Rows y 80 P ∧
    y 88 = wordF (after periodThree M X 24 i).f ∧ y 89 = wordG (after periodThree M X 24 i).g ∧ Counts (y 90) n ∧ y 91 = word (-w) ∧ |n| ≤ 64 ∧
    Shadow 63 w n (after periodThree M X 24 i).y

theorem Holds.congr {x y : ℕ → W} {f g d e} (h : Holds x f g d e) (k : ∀ i < 80, y i = x i) : Holds y f g d e := by
  have v (l) (hl : l < 4) : number y 4 l = number x 4 l := num_congr fun j hj => by rw [k _ (by omega)]
  exact ⟨fun l hl j hj => by rw [k _ (by omega)]; exact h.1 l hl j hj, by rw [v 0 (by omega), v 1 (by omega), v 2 (by omega), v 3 (by omega)]; exact h.2⟩

theorem Modulus.move {M} {x y : ℕ → W} {m i m' i'} (h : Modulus x m i M) (a : ∀ k < 76, y (m' + k) = x (m + k)) (b : ∀ k < 4, y (i' + k) = x (i + k)) : Modulus y m' i' M := by
  have v (l) (hl : l < 4) : number y m' l = number x m l := num_congr fun k hk => by rw [Nat.add_assoc, a _ (by omega), Nat.add_assoc]
  refine ⟨fun l hl k hk => by rw [Nat.add_assoc, a _ (by omega), ← Nat.add_assoc]; exact h.1 l hl k hk, by rw [v 0 (by omega), h.2.1], by rw [v 1 (by omega), h.2.2.1], fun l hl => ?_⟩
  have : l < 4 := by simp at hl; omega
  rw [v l this, b l this]; exact h.2.2.2 l hl

theorem At.of {M c X i f g d e P n w} {y m : ℕ → W} {a b k r t : W} (V : Waits periodThree M c X 30 24 i f g d e P) (fg : |f| ≤ M ∧ |g| ≤ M) (h : Holds y f g d e) (rows : Rows m 0 P)
    (ea : a = wordF (after periodThree M X 24 i).f) (eb : b = wordG (after periodThree M X 24 i).g) (ek : Counts k n) (er : r = word (-w)) (ln : |n| ≤ 64)
    (sh : Shadow 63 w n (after periodThree M X 24 i).y) {l : List W} (el : l = (List.range 80).map y ++ ((List.range 8).map m ++ [a, b, k, r, t])) :
    At M c X i (l.getD · 0) ∧ l.getD 92 0 = t := by
  have lo (i) (hi : i < 80) : l.getD i 0 = y i := by rw [el, List.getD_append _ _ _ _ (by simpa)]; simp [hi]
  have mid (i) (hi : i < 8) : l.getD (80 + i) 0 = m (0 + i) := by rw [el, List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simpa)]; simp [hi]
  have hi (i) : l.getD (88 + i) 0 = [a, b, k, r, t].getD i 0 := by rw [el, ← List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]; simp
  have h2 : l.getD 90 0 = k := hi 2
  exact ⟨⟨f, g, d, e, P, n, w, V, fg, h.congr lo, (List.map_congr_left fun i hi => congrArg (W.sval · 32) (mid i (List.mem_range.1 hi))).trans rows, (hi 0).trans ea, (hi 1).trans eb,
    (congrArg (Counts · n) h2).mpr ek, (hi 3).trans er, ln, sh⟩, hi 4⟩

theorem Parts.pass (H : Parts F) {M c X : ℤ} (odd : M % 2 = 1) (big : M ≤ 2 ^ 521) (h0 : 0 ≤ X) (hX : X ≤ M) {i} (hi : i < 100) {x : List W}
    (md : Modulus (x.getD · 0) 92 168 M) (h : At M c X i (x.getD · 0)) :
    At M c X (i + 1) ((Divide30.pass.eval F x).getD · 0) ∧ ((Divide30.pass.eval F x).getD 92 0 = 0 → (after periodThree M X 24 (i + 1)).g = 0) := by
  obtain ⟨f, g, d, e, P, n, w, V, fg, hd, rows, ef, eg, cn, ew, ln, sh⟩ := h
  have room : ((i : ℤ) + 2) * M ≤ 102 * 2 ^ 521 := mul_le_mul (by omega) big (by omega) (by omega)
  have U := H.toLong.spec (least := 0) (by omega) cut_ok md hd ⟨by linarith [fg.1], by linarith [fg.2], by linarith [V.sd], by linarith [V.se]⟩ rows V.rows
  have ev : Divide30.pass.eval F x = let y := result F (x.getD · 0) 80 92 168 fun _ w => c1 w 0 30
      let a := F.fn 14 [x.getD 88 0, x.getD 89 0, x.getD 90 0, (F.fn 9 [y (4 + 0), y (8 + 0)]).getD 0 0, (F.fn 9 [y (4 + 1), y (8 + 1)]).getD 0 0]
      let c := F.fn 4 [a.getD 2 0, x.getD 91 0]
      (List.range 80).map y ++ [a.getD 3 0, a.getD 6 0, a.getD 3 0, a.getD 6 0, a.getD 4 0, a.getD 5 0, a.getD 4 0, a.getD 5 0, a.getD 0 0, a.getD 1 0, c.getD 0 0, c.getD 1 0,
        (F.fn 13 ((List.range 20).map fun k => y (4 * k + 1))).getD 0 0] := by kernel_rfl
  rw [ev]; clear ev
  generalize result F _ 80 92 168 _ = y at U ⊢
  obtain ⟨t, v0, v1, j, k, hj, hk, e2, e3⟩ := U
  have v0 := v0 _ V.row_f; have v1 := v1 _ V.row_g
  have W' := V.pass odd (by omega) (by omega) (j := j) (k := k) (by rw [abs_le]; omega) (by rw [abs_le]; omega) e2 e3
  have b := after_le (r := periodThree) (n := 24) (i := i) odd h0 hX
  have o := after_odd (r := periodThree) (X := X) (n := 24) (i := i) odd
  have yl := after_y (r := periodThree) (M := M) (X := X) (n := 24) (i := i + 1)
  have z := after_zero (r := periodThree) (M := M) (X := X) (n := 24) (i := i)
  have dr : periodThree.drop (24 * i) = periodThree := by rw [show 24 * i = 3 * (8 * i) by ring]; exact periodThree_drop _
  have after_succ' : after periodThree M X 24 (i + 1) = run periodThree (after periodThree M X 24 i) 24 := by rw [after_succ, dr]
  rw [after_succ'] at yl z
  rw [dr] at W'
  clear V room md hd rows fg
  obtain ⟨s, hs⟩ : ∃ s, s = after periodThree M X 24 i := ⟨_, rfl⟩
  rw [← hs] at yl o sh ef eg v0 v1
  obtain ⟨r1, r2, r3, r4, r5⟩ := sh.run periodThree (fun k => by unfold periodThree; split <;> rfl) s.f s.g 24 (by decide)
  rw [show periodThree.incs 24 = 16 by decide] at r4 r5
  obtain ⟨y', u, v, q, r, eg', c', hu, hv, hq, hr⟩ := group_spec H.words H.row (s := ⟨n, s.f, s.g⟩) o (by simp only; omega) cn (v0 ▸ above_spec (F := F) t (l := 0) (by omega)) (v1 ▸ above_spec (F := F) t (l := 1) (by omega))
  obtain ⟨y'', n', w', ec, cn', ln', sh'⟩ := Byte.clamp_rep F c' r4 (by omega) (by omega) (show |(run periodThree s 24).y| < _ by push_cast at yl; omega)
  simp only at ef eg ew
  simp only [ef, eg, ew, H.above, H.group, eg', List.getD_cons_zero, List.getD_cons_succ, H.clamp, ec, H.any]
  subst hs
  change _ = (run periodThree (after ..) 24).f at r1; change _ = (run periodThree (after ..) 24).g at r2; change Shadow _ _ _ (run periodThree (after ..) 24).y at sh'
  rw [← after_succ' ] at r1 r2 sh' z
  obtain ⟨p1, p2⟩ := At.of (m := ([u, r, u, r, v, q, v, q].getD · 0)) W' b ⟨t, v0, v1, rfl, rfl⟩ (by rw [← r3]; exact congrArg₂ _ hu (congrArg₂ _ hr (congrArg₂ _ hu (congrArg₂ _ hr
    (congrArg₂ _ hv (congrArg₂ _ hq (congrArg₂ _ hv (congrArg₂ _ hq rfl)))))))) (congrArg wordF r1) (congrArg wordG r2) cn' rfl ln' sh' rfl
  exact ⟨p1, fun a => z (v1 ▸ any_zero (p2.symm.trans a))⟩

theorem start_at {M c X : ℤ} (hX : 0 ≤ X ∧ X ≤ M) (hc : |c| ≤ 2 * M) {x : List W} (h : Holds (x.getD · 0) M X 0 c) (rows : Rows (x.getD · 0) 156 ⟨2 ^ 30, 0, 0, 2 ^ 30⟩) :
    At M c X 0 ((start.eval F x).getD · 0) := by
  have e : start.eval F x = (List.range 80).map (x.getD · 0) ++ ((List.range 8).map (fun i => x.getD (156 + i) 0) ++
      [upW (x.getD 4 0) 6 24, c2 (upW (x.getD 5 0) 7 24) 0 31 (2 ^ 31) 0 32, 128, 0, 0]) := by kernel_rfl
  obtain ⟨r, a⟩ := low_two h.1 (l := 0) (by omega)
  obtain ⟨q, b⟩ := low_two h.1 (l := 1) (by omega)
  rw [h.2.1] at a; rw [h.2.2.1] at b
  refine (At.of (m := fun i => x.getD (156 + i) 0) (n := 0) (w := 0) (Waits.start hc) (by constructor <;> rw [abs_le] <;> omega) h (by simpa only [Rows, Nat.zero_add] using rows) ?_
    (Divide.marked_eq ?_) (show Counts 128 0 from rfl) rfl (by simp) (.inl ⟨rfl, rfl⟩) e).1
  · change upW (x.getD 4 0) 6 24 = word (64 * (M % 2 ^ 24))
    have := word_toNat (64 * (M % 2 ^ 24))
    apply BitVec.eq_of_toNat_eq
    rw [upW, c2_toNat _ _ _ _ (by omega)]; simp only [show (0 : W).toNat = 0 from rfl, Nat.add_zero] at a ⊢; omega
  · change Md 31 (upW (x.getD 5 0) 7 24) (128 * X)
    unfold Md; rw [upW, c2_toNat _ _ _ _ (by omega)]; simp only [show (0 : W).toNat = 0 from rfl, Nat.reduceAdd] at b ⊢; omega

end NistP.GoSmall.Asm.Divide30
