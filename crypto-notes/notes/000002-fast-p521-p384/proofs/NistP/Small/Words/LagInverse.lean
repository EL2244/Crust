import NistP.Small.Words.Lag
import NistP.Small.Check.Lag
import NistP.Cert.Inv.LagScaled
import NistP.Inversion.CountThree
import NistP.Inversion.PackedGroup
/-! # INVERT with updates that lag by one group, from its parts -/
namespace NistP.Small.Lag
open Isa NistP.Inversion NistP.Small.Inv
set_option exponentiation.threshold 700
variable {F : Calls} {σ : ℕ → W} {n m c : ℕ} {op sp nx cl up st sg la lv rd : ℕ}

structure Pieces (n m c : ℕ) (F : Calls) (op sp nx cl up st sg la lv rd : ℕ) : Prop where
  opens : ∀ f g : ℤ, f % 2 = 1 → 0 ≤ g → g < 2 ^ 30 → ∃ i : ℤ, (2 : ℤ) ^ 40 ∣ i * f - 1 ∧ F.fn op [word f, word (4 * g)] = [word g, word i, word (g + 2 ^ 61)]
  steps : ∀ s : Inversion.State, s.f % 2 = 1 → |s.y| ≤ 2 ^ 40 → let z := run periodThree ⟨s.y, (s.low 30).f, (s.low 30).g + 2 ^ 61⟩ 30
    ∃ t, F.fn sp [word (s.low 30).f, word (4 * (s.low 30).g), word (-s.y), word ((s.low 30).g + 2 ^ 61)] = [word z.f, word (4 * z.g), word (-z.y), t]
  next : ∀ (g i : ℤ) (w : W), ∃ a b : ℤ, F.fn nx [word g, word i, w] = [word a, word b] ∧ (2 : ℤ) ^ 32 ∣ a - (W.sval (w >>> 32) 32 - g * i * W.sval (w >>> 0) 32) ∧ (2 : ℤ) ^ 32 ∣ b - 4 * a
  close : ∀ f v g r g0 i a b : ℤ, |f| < 2 ^ 30 → |g| < 2 ^ 30 → |v| ≤ 2 ^ 30 → |r| < 2 ^ 30 →
    F.fn cl [word (f + 2 ^ 31 * v), word (4 * (g + 2 ^ 31 * r)), word g0, word i, word a, word b] =
      [word (i * (2 ^ 30 * (f + 2 ^ 31 * v) - g0 * v)), word v, word (i * (2 ^ 30 * (g + 2 ^ 31 * r) - g0 * r)), word r, word ((f + v * a) % 2 ^ 30), word ((4 * g + r * b) % 2 ^ 32)]
  long : Long n m c (F.fn st) (fun x => (F.fn up x).take 36) (fun x => (F.fn la x).take 36) (F.fn lv)
  len : (∀ x, (F.fn up x).length = 39) ∧ ∀ x, (F.fn la x).length = 38
  sign : ∀ f, F.fn sg [f] = [(1 - (f &&& 2)) <<< 23]
  reduce : ∀ y, (F.fn rd y).length = 9 ∧ (y.length = 9 → number y < 2 * m → number (F.fn rd y) = number y % m)

theorem start_eval {x : List W} (l : x.length = 9) (le : (F.fn st x).length = 36) : (startFn st).eval F x = F.fn st x ++ [word (2 ^ 30), word 0, word 0, word (2 ^ 30)] ++
    [word 0, word (((F.fn st x).getD 0 0).toNat % 2 ^ 32), word (4 * (((F.fn st x).getD 0 0).toNat / 2 ^ 32))] := by
  obtain ⟨σ, s, e, z⟩ := opened (F := F) (startFn st) x (by rfl) l
  simp only [startFn, Sat, Stmt.Sat, Stmt.width, nodes_eval, Nat.reduceAdd] at s e
  obtain ⟨s1, s2, s3, -⟩ := s
  have := (σ 9).isLt
  have e2 : word ((σ 9).toNat % 2 ^ 32) = σ 45 := by
    apply BitVec.eq_of_toNat_eq; have := word_toNat ((σ 9).toNat % 2 ^ 32)
    simp only [s2, catEval, catNat, evN, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have e3 : word (4 * ((σ 9).toNat / 2 ^ 32)) = σ 46 := by
    apply BitVec.eq_of_toNat_eq; have := word_toNat (4 * ((σ 9).toNat / 2 ^ 32))
    simp only [s3, catEval, catNat, evN, evC, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.shiftRight_eq_div_pow]; omega
  rw [z, show (F.fn st x).getD 0 0 = σ 9 from (e ▸ s1 0 (by omega)).symm, e2, e3, seg_of (e ▸ s1) le]
  simp only [startFn, List.map_append, nodes_eval, List.append_assoc]; rfl

theorem pass_eval {x t : List W} (lx : x.length = 36) (lt : t.length = 4) {y a b g i h x' y' z d e e' : W} {u v q r a' b' : W} (h1 : F.fn op [a, b] = [g, i, h])
    (h2 : F.fn sp [a, b, y, h] = [x', y', z, d]) (lu : ∀ x, (F.fn up x).length = 39) (h3 : F.fn nx [g, i, (F.fn up (t ++ x)).getD 2 0] = [e, e'])
    (h4 : F.fn cl [x', y', g, i, e, e'] = [u, v, q, r, a', b']) :
    (passFn op sp up nx cl).eval F (x ++ t ++ [y, a, b]) = (F.fn up (t ++ x)).take 36 ++ [u, v, q, r] ++ [z, a', b'] := by
  obtain ⟨σ, s, e0, z0⟩ := opened (F := F) (passFn op sp up nx cl) (x ++ t ++ [y, a, b]) (by rfl) (by simp [passFn, lx, lt])
  rw [z0]; clear z0
  simp only [passFn, Sat, Stmt.Sat, Stmt.width, nodes_eval, List.map_append, List.map_cons, List.map_nil, evN, Nat.reduceAdd] at s e0 ⊢
  rw [seg_add 0 40 3, seg_add 0 36 4] at e0
  obtain ⟨e0, e3⟩ := List.append_inj e0 (by simp [lx, lt])
  obtain ⟨e1, e2⟩ := List.append_inj e0 (by simp [lx])
  simp only [seg, List.range, List.range.loop, List.map, Nat.reduceAdd, List.cons.injEq, and_true] at e3
  obtain ⟨rfl, rfl, rfl⟩ := e3
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := s
  rw [h1] at s1
  rw [s1 2 (by omega)] at s2
  erw [h2] at s2
  rw [← e2, ← e1] at s3
  rw [s1 0 (by omega), s1 1 (by omega), s3 2 (by omega)] at s4
  erw [h3] at s4
  rw [s1 0 (by omega), s1 1 (by omega), s2 0 (by omega), s2 1 (by omega), s4 0 (by omega), s4 1 (by omega)] at s5
  erw [h4] at s5
  rw [seg_of s3 (lu _), show 39 = 36 + 3 from rfl, take_seg, s2 2 (by omega), s5 4 (by omega), s5 5 (by omega)]
  simp only [seg, List.range, List.range.loop, List.map, s5 0 (by omega), s5 1 (by omega), s5 2 (by omega), s5 3 (by omega)]; rfl

theorem tail_eval {x z : List W} (lx : x.length = 36) (lz : z.length = 7) {s : W} (hs : F.fn sg [x.getD 0 0] = [s]) (l1 : ∀ x, (F.fn la x).length = 38)
    (l2 : ∀ x, (F.fn lv x).length = 9) (l3 : ∀ x, (F.fn rd x).length = 9) :
    (tailFn sg la lv rd).eval F (x ++ z) = F.fn rd (F.fn lv ((F.fn la (s :: x)).take 36)) := by
  obtain ⟨σ, c, e, r⟩ := opened (F := F) (tailFn sg la lv rd) (x ++ z) (by rfl) (by simp [tailFn, lx, lz])
  rw [r]; clear r
  simp only [tailFn, Sat, Stmt.Sat, Stmt.width, nodes_eval, List.map_cons, List.map_nil, evN, Nat.reduceAdd] at c e ⊢
  rw [seg_add 0 36 7] at e
  have e := (List.append_inj e (by simp [lx])).1
  obtain ⟨a, b, c, d, -⟩ := c
  rw [show σ 0 = x.getD 0 0 by rw [e, seg_getD (by omega)], hs] at a
  rw [show σ 43 = s from a 0 (by omega), ← e] at b
  rw [seg_of b (l1 _), show 38 = 36 + 2 from rfl, take_seg, seg_of c (l2 _), seg_of d (l3 _)]

theorem inverse_eval {st ps tl} {x : List W} (l : x.length = 9) (l1 : (F.fn st x).length = 43) (l2 : (F.fn ps (F.fn st x)).length = 43)
    (l3 : ∀ y, (F.fn tl y).length = 9) : (inverseFn st ps tl).eval F x = F.fn tl (F.fn ps (F.fn st x)) := by
  obtain ⟨σ, s, e, z⟩ := opened (F := F) (inverseFn st ps tl) x (by rfl) l
  simp only [inverseFn, Sat, Stmt.Sat, Stmt.width, nodes_eval, Nat.reduceAdd] at s e
  obtain ⟨a, b, c, -⟩ := s
  rw [← e] at a
  rw [← seg_of a l1] at b
  rw [← seg_of b l2] at c
  rw [z, seg_of c (l3 _)]; exact nodes_eval ..

theorem top {x : List W} {j} (hn : n = 14 ∨ n = 18) (t : Tight n x j) (h : |val x j| ≤ 2 ^ (30 * (n - 1) + 19)) : |limb x j (n - 1)| ≤ 2 ^ 20 := by
  obtain ⟨a, b⟩ := Cert.Inv.num_bounds (b := 30) (s := 0) (n := n - 1) (v := limb x j) fun i hi => by simpa using t.1 i (by omega)
  rw [val_top hn t.2, abs_le] at h
  rw [abs_le]
  rcases hn with rfl | rfl <;> norm_num at * <;> omega

theorem sval_word {a u : ℤ} (h : (2 : ℤ) ^ 32 ∣ a - u) (b : |u| ≤ 2 ^ 30) : W.sval (word a) 32 = u := by
  have := word_toNat a
  rw [abs_le] at b; rw [W.sval]; split <;> omega

abbrev state (m : ℕ) (X : ℤ) (i : ℕ) : Inversion.State := after periodThree m X 30 i

/-- Before group i the matrix T waits, and leads to the state after 30 i steps; from i = 1 on the long numbers f and g are those after 30 (i − 1) steps. -/
def Before (n m : ℕ) (c X : ℤ) (i : ℕ) (y : List W) : Prop :=
  ∃ (x t : List W) (T : Mat), y = x ++ t ++ [word (-(state m X i).y), word ((state m X i).low 30).f, word (4 * ((state m X i).low 30).g)] ∧ x.length = 36 ∧ Loose n x ∧ Halves t T ∧
    Waits periodThree m c X 30 30 i (val x 0) (val x 1) (val x 2) (val x 3) T ∧ ∀ j, i = j + 1 → Tight n x 0 ∧ Tight n x 1 ∧ val x 0 = (state m X j).f ∧ val x 1 = (state m X j).g ∧
      ∃ f g d e P k, Waits periodThree m c X 30 30 j f g d e P ∧ |k| ≤ 2 ^ 30 ∧ 2 ^ 30 * val x 2 = P.u * d + P.v * e + k * m

theorem Halves.length {t T} (h : Halves t T) : t.length = 4 := by simpa using congrArg List.length h
theorem Before.length {X c i y} (h : Before n m c X i y) : y.length = 43 := by
  obtain ⟨x, t, T, rfl, l, -, h, -⟩ := h; simp [l, h.length]

theorem three_drop (i : ℕ) : periodThree.drop (30 * i) = periodThree := funext fun k => by
  simp only [Rule.drop, periodThree, show (30 * i + k) % 3 = k % 3 by omega]

theorem Pieces.pass (H : Pieces n m c F op sp nx cl up st sg la lv rd) (hn : n = 14 ∨ n = 18) (odd : m % 2 = 1) (big : 64 * m ≤ 2 ^ (30 * (n - 1) + 19)) {X k : ℤ} (h0 : 0 ≤ X) (hX : X ≤ m)
    {i : ℕ} (hi : i < 60) {y : List W} (h : Before n m k X i y) : Before n m k X (i + 1) ((passFn op sp up nx cl).eval F y) := by
  have hM : (m : ℤ) % 2 = 1 := by omega
  have big : 64 * (m : ℤ) ≤ 2 ^ (30 * (n - 1) + 19) := by exact_mod_cast big
  obtain ⟨x, t, T, rfl, lx, ls, ht, wt, -⟩ := h
  have ho : (state m X i).f % 2 = 1 := after_odd hM
  have hy : |(state m X i).y| ≤ (30 : ℕ) * i := after_y
  have hb : |(state m X i).f| ≤ m ∧ |(state m X i).g| ≤ m := after_le hM h0 hX
  have es : state m X (i + 1) = run periodThree (state m X i) 30 := by rw [state, after_succ, three_drop]
  obtain ⟨tight, a, b, j, k', ha, hb', hj, hk, r0, r1, r2, r3⟩ := H.long.update T t x ht lx wt.rows ls
  have v0 : _ = (state m X i).f := (eq_of_quotient wt.row_f r0 ha.1 ha.2).1
  have v1 : _ = (state m X i).g := (eq_of_quotient wt.row_g r1 hb'.1 hb'.2).1
  have aj : |j| ≤ 2 ^ 30 := by rw [abs_le]; omega
  have next := wt.pass hM (by omega) le_rfl aj (show |k'| ≤ 2 ^ 30 by rw [abs_le]; omega) r2 r3
  rw [three_drop, ← state, ← v0, ← v1] at next
  have l36 := H.long.len.2.1 (t ++ x)
  have w2 : (F.fn up (t ++ x)).getD 2 0 = ((F.fn up (t ++ x)).take 36).getD 2 0 := by simp [List.getD_eq_getElem?_getD]
  have back (j) (e : i + 1 = j + 1) : state m X j = state m X i ∧ Waits periodThree m k X 30 30 j (val x 0) (val x 1) (val x 2) (val x 3) T := by
    obtain rfl : i = j := by omega
    exact ⟨rfl, wt⟩
  unfold Before
  rw [es]
  generalize state m X i = s at *
  obtain ⟨ι, inv, h1⟩ := H.opens (s.low 30).f (s.low 30).g (s.low_odd ho (by decide)) (by simp only [State.low]; omega) (by simp only [State.low]; omega)
  obtain ⟨d, h2⟩ := H.steps s ho (by omega)
  have pk := run_add_high periodThree (s.low 30) (s.low_odd ho (by decide)) 30 31 0 1
  simp only [zero_mul, add_zero, mul_zero, mul_one, one_mul, zero_add, Nat.reduceAdd] at pk
  erw [pk.1] at h2
  obtain ⟨α, β, h3, d1, d2⟩ := H.next (s.low 30).g ι ((F.fn up (t ++ x)).getD 2 0)
  obtain ⟨em, ey⟩ := mat_low periodThree s ho 30
  obtain ⟨b1, b2⟩ := run_low_abs_lt periodThree s ho (N := 30) (by decide) 30
  have rows := mat_rowsLe periodThree s 30
  have := abs_nonneg (mat periodThree s 30).u; have := abs_nonneg (mat periodThree s 30).v; have := abs_nonneg (mat periodThree s 30).q; have := abs_nonneg (mat periodThree s 30).r
  have h4 := H.close _ (mat periodThree s 30).v _ (mat periodThree s 30).r (s.low 30).g ι α β b1 b2 (by have := rows.1; omega) (mat_abs_qr_lt periodThree s 29).2
  rw [em] at h2
  rw [pass_eval lx ht.length h1 h2 H.len.1 h3 h4]
  rw [w2] at d1
  generalize (F.fn up (t ++ x)).take 36 = Y at *
  obtain ⟨ρ, e0⟩ := Cert.Inv.num_two (b := 30) (s := 0) (n := 16) (v := limb Y 0)
  obtain ⟨τ, e1⟩ := Cert.Inv.num_two (b := 30) (s := 0) (n := 16) (v := limb Y 1)
  change val Y 0 = _ at e0; change val Y 1 = _ at e1
  change (2 : ℤ) ^ 32 ∣ α - (limb Y 1 1 - _ * ι * limb Y 0 1) at d1
  have p0 := (tight 0 (by omega)).1 0 (by omega); have p1 := (tight 1 (by omega)).1 0 (by omega)
  simp only [Nat.zero_add, Nat.reduceMul] at e0 e1
  have split : s = ⟨(s.low 30).y, (s.low 30).f + (limb Y 0 1 + 2 ^ 30 * ρ) * 2 ^ 30, (s.low 30).g + (limb Y 1 1 + 2 ^ 30 * τ) * 2 ^ 30⟩ := by
    cases s; simp only [State.low, Inversion.State.mk.injEq, true_and] at *; omega
  have i30 : (2 : ℤ) ^ 30 ∣ -ι * (s.low 30).f + 1 := by obtain ⟨z, hz⟩ := inv; exact ⟨-2 ^ 10 * z, by linear_combination -hz⟩
  obtain ⟨-, c1, c2⟩ := joint periodThree (s.low 30) (s.low_odd ho (by decide)) (N := 30) (j := 30) le_rfl (limb Y 0 1 + 2 ^ 30 * ρ) (limb Y 1 1 + 2 ^ 30 * τ) (γ := α) i30 (by
    obtain ⟨z, hz⟩ := d1; exact ⟨4 * z - τ + ι * (s.low 30).g * ρ, by linear_combination hz⟩)
  rw [← split, em] at c1 c2
  obtain ⟨m1, m2⟩ := mat_spec periodThree (s.low 30) (s.low_odd ho (by decide)) 30
  rw [em] at m1 m2
  obtain ⟨z, hz⟩ := inv
  have sd := next.sd; have se := next.se
  have room : ((i + 1 : ℕ) + 2 : ℤ) * m ≤ 64 * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
  refine ⟨Y, _, mat periodThree s 30, congrArg₂ HAppend.hAppend rfl (congrArg₂ List.cons (congrArg (word <| -·) ey) (congrArg₂ List.cons (congrArg word ?_) (congrArg₂ List.cons (congrArg word ?_) rfl))), l36, fun j hj => ⟨fun i hi => by have := (tight j hj).1 i hi; omega, top hn (tight j hj) ?_, (tight j hj).2⟩, ?_, by simpa [Mat.times] using next, fun j e => ?_⟩
  · change _ = (run periodThree s 30).f % 2 ^ 30
    dsimp only at c1; omega
  · obtain ⟨a, ha⟩ := d2
    have : (mat periodThree s 30).r * β = 4 * ((mat periodThree s 30).r * α) + 2 ^ 32 * ((mat periodThree s 30).r * a) := by linear_combination (mat periodThree s 30).r * ha
    change _ = 4 * ((run periodThree s 30).g % 2 ^ 30)
    dsimp only at c2; omega
  · interval_cases j
    · rw [v0]; linarith [hb.1]
    · rw [v1]; linarith [hb.2]
    all_goals linarith
  · simp only [Halves, List.map, List.cons.injEq, and_true]
    refine ⟨sval_word ⟨2 ^ 8 * z * (mat periodThree s 30).u + 2 ^ 29 * ι * (mat periodThree s 30).v, ?_⟩ (by have := rows.1; omega), sval_word (by simp) (by have := rows.1; omega),
      sval_word ⟨2 ^ 8 * z * (mat periodThree s 30).q + 2 ^ 29 * ι * (mat periodThree s 30).r, ?_⟩ (by have := rows.2; omega), sval_word (by simp) (by have := rows.2; omega)⟩
    exacts [by linear_combination ι * m1 + (mat periodThree s 30).u * hz, by linear_combination ι * m2 + (mat periodThree s 30).q * hz]
  · exact ⟨tight 0 (by omega), tight 1 (by omega), (back j e).1 ▸ v0, (back j e).1 ▸ v1, _, _, _, _, _, _, (back j e).2, aj, r2⟩

theorem Pieces.first (H : Pieces n m c F op sp nx cl up st sg la lv rd) (hc : c ≤ 2 * m) {a : List W} (l : a.length = 9) (h : number a < m) : Before n m c (number a) 0 ((startFn st).eval F a) := by
  obtain ⟨ls, v0, v1, v2, v3, pl⟩ := H.long.start a l h
  obtain ⟨ρ, e0⟩ := Cert.Inv.num_two (b := 30) (s := 0) (n := 16) (v := limb (F.fn st a) 0)
  obtain ⟨τ, e1⟩ := Cert.Inv.num_two (b := 30) (s := 0) (n := 16) (v := limb (F.fn st a) 1)
  have p0 := pl 0 (by omega) 0 (by omega); have p1 := pl 1 (by omega) 0 (by omega)
  change val _ 0 = _ at e0; change val _ 1 = _ at e1
  refine ⟨_, [word (2 ^ 30), word 0, word 0, word (2 ^ 30)], ⟨2 ^ 30, 0, 0, 2 ^ 30⟩, (start_eval l (H.long.len.1 a)).trans ?_, H.long.len.1 a, ls, by unfold Halves; decide, ?_, nofun⟩
  · have := ((F.fn st a).getD 0 0).isLt
    simp only [limb, W.sval, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at p0 p1 e0 e1
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg₂ _ (congrArg word ?_) (congrArg₂ _ (congrArg word ?_) rfl))) <;> simp only [state, after, run, Inversion.start, State.low] <;>
      split at p0 <;> split at p1 <;> simp only [*, if_true, if_false] at e0 e1 <;> omega
  rw [v0, v1, v2, v3]
  exact Waits.start (by rw [abs_le]; omega)

theorem sign_word {f : W} : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (1 - (f &&& 2)) <<< 23 = word (s * 2 ^ 23) ∧ ∀ a : ℤ, a = 1 ∨ a = -1 → (4 : ℤ) ∣ f.toNat - a → s = a := by
  have e : (f &&& 2).toNat = 2 * (f.toNat / 2 % 2) := by
    rw [BitVec.toNat_and, show (2 : W).toNat = 2 ^ 1 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (f.toNat / 2) with h | h <;> simp [h]
  rcases Nat.mod_two_eq_zero_or_one (f.toNat / 2) with b | b <;> rw [b] at e
  · exact ⟨1, .inl rfl, by rw [show f &&& 2 = 0 from BitVec.eq_of_toNat_eq e]; decide, fun a ha h => by omega⟩
  · exact ⟨-1, .inr rfl, by rw [show f &&& 2 = 2 from BitVec.eq_of_toNat_eq e]; decide, fun a ha h => by omega⟩

/-- After j + 1 groups, where j + 1 = N or g is zero after 30 j steps. -/
theorem Pieces.finish (H : Pieces n m c F op sp nx cl up st sg la lv rd) [hp : _root_.Fact m.Prime] {scale N : ℕ} (hn : n = 14 ∨ n = 18) (odd : m % 2 = 1) (hc : c = 2 * (64 * scale % m))
    (hN : N ≤ 60 ∧ m ≤ 2 ^ 521 ∧ (m ≤ 2 ^ 384 ∧ 1014 ≤ 30 * (N - 1) ∨ 1377 ≤ 30 * (N - 1))) {X : ℕ} (hx : X < m) {j y} (hj : j + 1 ≤ N) (h : Before n m c X (j + 1) y)
    (fin : j + 1 = N ∨ (state m X j).g = 0) : number ((tailFn sg la lv rd).eval F y) = ((scale : ZMod m) / X).val := by
  obtain ⟨x, t, T, rfl, lx, ls, ht, -, last⟩ := h
  obtain ⟨t0, -, ef, -, f, g, d, e, P, k, wt, hk, hd⟩ := last j rfl
  obtain ⟨s, hs, e', sf⟩ := sign_word (f := x.getD 0 0)
  obtain ⟨tight, i, i0, i1, r⟩ := H.long.last (s * 2 ^ 23) x lx (by rcases hs with rfl | rfl <;> norm_num) ls
  rw [List.append_assoc, tail_eval lx (by simp [ht.length]) (H.sign _) H.len.2 H.long.len.2.2.2 fun y => (H.reduce y).1, e']
  have l36 := H.long.len.2.2.1 (word (s * 2 ^ 23) :: x)
  generalize (F.fn la (word (s * 2 ^ 23) :: x)).take 36 = Y at *
  obtain ⟨d0, d1, z⟩ := wt.last (scale := scale) (L := 7) odd hx (by rw [hc]; push_cast; exact ⟨-2 * (64 * scale / m), by have := Int.emod_add_mul_ediv (64 * scale) m; linarith⟩)
    (fin.imp_left fun e gcd => by
      have inp {b} (h : m ≤ 2 ^ b) : Input b m X := Input.of_le (by omega) (by omega) (by omega) (by exact_mod_cast h)
      rcases hN.2.2 with h | h
      exacts [periodThree_384_unit (inp h.1) gcd (by omega), periodThree_521_unit (inp hN.2.1) gcd (by omega)]) hk hd hs (fun u => sf _ u (by
      obtain ⟨ρ, e0⟩ := Cert.Inv.num_two (b := 30) (s := 0) (n := 16) (v := limb x 0)
      change val x 0 = _ at e0
      have p := t0.1 0 (by omega)
      rw [← ef, e0]
      simp only [limb, W.sval, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, BitVec.ushiftRight_zero] at p ⊢
      split at p <;> simp only [*, if_true, if_false] <;> omega)) (by omega) (k := i) (by omega) r
  have l := H.long.leave Y l36 tight d0
  rw [(H.reduce _).2 (H.long.len.2.2.2 _) (by omega)]
  refine val_of (Nat.mod_lt _ (by omega)) ?_
  rw [ZMod.natCast_mod, div_eq_mul_inv, ← z, ← l]; simp

def numbersOk (n m c scale N : ℕ) : Prop := (n = 14 ∨ n = 18) ∧ m % 2 = 1 ∧ 64 * m ≤ 2 ^ (30 * (n - 1) + 19) ∧ c = 2 * (64 * scale % m) ∧ 1 ≤ N ∧
  N ≤ 60 ∧ m ≤ 2 ^ 521 ∧ (m ≤ 2 ^ 384 ∧ 1014 ≤ 30 * (N - 1) ∨ 1377 ≤ 30 * (N - 1))
instance {n m c scale N} : Decidable (numbersOk n m c scale N) := by unfold numbersOk; infer_instance

def flip (a : ℕ → Bool) (x : List W) : List W := x.mapIdx fun i w => w ^^^ veil (a i)

theorem flip_length (a x) : (flip a x).length = x.length := List.length_mapIdx
theorem flip_flip (a x) : flip a (flip a x) = x := List.ext_getElem (by simp [flip]) fun i _ _ => by simp [flip, BitVec.xor_assoc]
theorem flip_none (x) : flip (fun _ => false) x = x := List.ext_getElem (by simp [flip]) fun i _ _ => by simp [flip, veil]

variable {hv : ℕ}

def taken (x : List W) (e : ℕ × Bool × Bool) : W := x.getD e.1 0 ^^^ veil (e.2.1 || e.2.2)

theorem arguments (hh : ∀ w, F.fn hv [w] = [w ^^^ veil true]) : ∀ (l : List (ℕ × Bool × Bool)) (i : ℕ) (r : List Stmt), Sat F σ i (l.map (argument hv) ++ r) →
    seg σ i l.length = l.map (fun e => σ e.1 ^^^ veil (e.2.1 || e.2.2)) ∧ Sat F σ (i + l.length) r
  | [], _, _, h => ⟨rfl, h⟩
  | (a, b, c) :: l, i, r, h => by
    have w : (argument hv (a, b, c)).width = 1 := by cases c <;> rfl
    obtain ⟨h1, h2⟩ := h
    rw [w] at h2
    obtain ⟨p, q⟩ := arguments hh l (i + 1) r h2
    refine ⟨?_, by rwa [Nat.add_assoc, Nat.add_comm 1] at q⟩
    rw [List.length_cons, Nat.add_comm, seg_add, p, List.map_cons]
    congr 1
    cases c
    · have : σ i = σ a ^^^ veil b := h1
      simpa [seg] using this
    · have := h1 0 (by decide); simp only [List.map, evN, hh] at this; simpa [seg] using this

theorem veiled_eval (hh : ∀ w, F.fn hv [w] = [w ^^^ veil true]) {f n k l b} (w : wfBody n (veiled hv f n k l b).body = true) (u : l.all (·.1 < n)) {x : List W} (lx : x.length = n)
    (lf : (F.fn f (l.map (taken x))).length = k) : (veiled hv f n k l b).eval F x = flip b (F.fn f (l.map (taken x))) := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (veiled hv f n k l b) x w lx
  rw [r]; clear r
  simp only [veiled, nodes_eval] at s e ⊢
  obtain ⟨s1, s2, s3⟩ := arguments hh l n _ s
  have s3 := (arguments (σ := σ) hh _ _ [] (by rw [List.append_nil]; exact s3)).1
  have e1 : seg σ n l.length = l.map (taken x) := s1.trans (List.map_congr_left fun a ha => by
    rw [taken, e, seg_getD (by simpa using List.all_eq_true.1 u a ha), Nat.zero_add])
  simp only [Stmt.Sat, nodes_eval, e1] at s2
  simp only [Stmt.width, List.length_map, List.length_range] at s3
  rw [s3, seg_of s2 lf]
  exact List.ext_getElem (by simp [flip]) fun i h _ => by simp [flip, seg]

theorem taken_inputs {n a h} {x : List W} (l : x.length = n) : (inputs n a h).map (taken x) = flip (fun i => a i || h) x :=
  List.ext_getElem (by simp [flip, inputs, l]) fun i _ h => by simp [flip] at h; simp [flip, inputs, taken, h]

theorem veiled_inputs (hh : ∀ w, F.fn hv [w] = [w ^^^ veil true]) {f n k a h b} (w : wfBody n (veiled hv f n k (inputs n a h) b).body = true) {x : List W} (lx : x.length = n)
    (lf : ∀ y, (F.fn f y).length = k) : (veiled hv f n k (inputs n a h) b).eval F x = flip b (F.fn f (flip (fun i => a i || h) x)) := by
  rw [veiled_eval hh w (by simp [inputs]) lx (lf _), taken_inputs lx]

theorem after_eval {f g n k} (w : wfBody 9 (afterFn g f n k).body = true) {x : List W} (l : x.length = 9) (l1 : (F.fn f x).length = n) (l2 : ∀ y, (F.fn g y).length = k) :
    (afterFn g f n k).eval F x = F.fn g (F.fn f x) := by
  obtain ⟨σ, s, e, z⟩ := opened (F := F) (afterFn g f n k) x w l
  simp only [afterFn, Sat, Stmt.Sat, Stmt.width, nodes_eval] at s e
  obtain ⟨a, b, -⟩ := s
  rw [← e] at a
  rw [← seg_of a l1] at b
  rw [z, seg_of b (l2 _)]; exact nodes_eval ..

/-- On the way in, words pass through memory twice, with every other bit flipped; fi begins, pa is a group, tl ends. -/
structure Veiled (F : Calls) (hv op sp nx cl up st sg la lv rd fi pa tl : ℕ) : Prop where
  halves : ∀ w, F.fn hv [w] = [w ^^^ veil true]
  first : ∃ a b a' b' c d e, (∀ y, (F.fn a y).length = 9) ∧ (∀ y, (F.fn b y).length = 36) ∧ (∀ x, F.fn st x = (afterFn b a 9 36).eval F x) ∧
    (∀ x, F.fn a' x = (veiled hv a 9 9 (inputs 9 fun _ => false) fun _ => true).eval F x) ∧ (∀ x, F.fn b' x = (veiled hv b 9 36 (inputs 9 fun _ => true) fun _ => false).eval F x) ∧
    (∀ x, F.fn c x = (afterFn b' a' 9 36).eval F x) ∧ (∀ x, F.fn d x = (veiled hv c 9 36 (inputs 9 fun _ => false) fun _ => true).eval F x) ∧
    (∀ x, F.fn e x = (veiled hv d 9 36 (inputs 9 fun _ => false) fun _ => true).eval F x) ∧ ∀ x, F.fn fi x = (startFn e).eval F x
  pass : ∀ x, F.fn pa x = (passFn op sp up nx cl).eval F x
  tail : ∀ x, F.fn tl x = (tailFn sg la lv rd).eval F x

variable {fi pa tl : ℕ}

theorem Veiled.start (V : Veiled F hv op sp nx cl up st sg la lv rd fi pa tl) {x : List W} (l : x.length = 9) : F.fn fi x = (startFn st).eval F x := by
  obtain ⟨a, b, a', b', c, d, e, la, lb, hs, ha, hb, hc, hd, he, hf⟩ := V.first
  have l9 (y) : (F.fn a' y).length = 9 := by rw [ha]; simp [Fn.eval, veiled, nodes]
  have l36 (y) : (F.fn b' y).length = 36 := by rw [hb]; simp [Fn.eval, veiled, nodes]
  have same : F.fn e x = F.fn st x := by
    rw [he, veiled_inputs V.halves rfl l (fun y => by rw [hd]; simp [Fn.eval, veiled, nodes])]
    simp only [Bool.or_false, flip_none]
    rw [hd, veiled_inputs V.halves rfl l (fun y => by rw [hc]; simp [Fn.eval, afterFn, nodes])]
    simp only [Bool.or_false, flip_flip, flip_none]
    rw [hc, hs, after_eval rfl l (l9 _) l36, after_eval rfl l (la _) lb, hb, veiled_inputs V.halves rfl (l9 _) lb, ha, veiled_inputs V.halves rfl l la]
    simp only [Bool.or_false, flip_flip, flip_none]
  have ls : (F.fn st x).length = 36 := by rw [hs]; simp [Fn.eval, afterFn, nodes]
  rw [hf, start_eval l (same ▸ ls), start_eval l ls, same]

theorem Veiled.length (V : Veiled F hv op sp nx cl up st sg la lv rd fi pa tl) (y) : (F.fn tl y).length = 9 := by
  rw [V.tail]; simp [Fn.eval, tailFn, nodes]

theorem Pieces.all (H : Pieces n m c F op sp nx cl up st sg la lv rd) {scale N} (ok : numbersOk n m c scale N) (V : Veiled F hv op sp nx cl up st sg la lv rd fi pa tl)
    {x : List W} (l : x.length = 9) (hx : number x < m) : Before n m c (number x) 0 (F.fn fi x) ∧ ∀ i y, i < N → Before n m c (number x) i y → Before n m c (number x) (i + 1) (F.fn pa y) := by
  obtain ⟨hn, odd, big, hc, -, hN⟩ := ok
  exact ⟨V.start l ▸ H.first (by have := Nat.mod_lt (64 * scale) (show 0 < m by omega); omega) l hx, fun i y hi r => V.pass y ▸ H.pass hn odd big (by omega) (by omega) (by omega) r⟩

/-- STATUS: with all groups, the parts give scale/x modulo m. -/
theorem Pieces.inverts (H : Pieces n m c F op sp nx cl up st sg la lv rd) {scale N} (ok : numbersOk n m c scale N) [_root_.Fact m.Prime] {ps}
    (V : Veiled F hv op sp nx cl up st sg la lv rd fi pa tl) (h3 : ∀ x, F.fn ps x = (repeatFn pa 43 N).eval F x)
    {x : List W} (l : x.length = 9) (hx : number x < m) : number ((inverseFn fi ps tl).eval F x) = ((scale : ZMod m) / number x).val := by
  obtain ⟨a, step⟩ := H.all ok V l hx
  obtain ⟨hn, odd, -, hc, n1, hN⟩ := ok
  have b := repeat_keeps (F := F) (f := pa) (t := N) (Before n m c (number x)) (fun _ _ h => h.length) step a
  rw [← h3] at b
  rw [inverse_eval l a.length b.length V.length, V.tail]
  exact H.finish (j := N - 1) hn odd hc hN hx (by omega) (by rwa [Nat.sub_add_cancel n1]) (.inl (by omega))

end NistP.Small.Lag
