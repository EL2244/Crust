import NistP.SmallBase.Check.Windows
import NistP.SmallBase.Math.Plan
/-! # One point by windows -/
namespace NistP.SmallBase
open Finset

section
variable {K : Type} [Field K] [DecidableEq K] {b F : K}

/-- The state holds P over F·Z. -/
def Touches (F : K) (P : Pt (-3 : K) b) (s : Tangent K) : Prop :=
  s.Z ≠ 0 ∧ Over (F * s.Z) P (s.X, s.N) ∧ s.U * s.V - s.F + s.N ^ 2 = 3 * s.X ^ 2 - 3 * (F * s.Z) ^ 4

theorem Over.opened {P : Pt (-3 : K) b} {p} (h : Over F P p) : Touches F P ((ringOps K).opened p (F ^ 2 * F ^ 2)) :=
  ⟨one_ne_zero, by simpa [Ops.opened, ringOps] using h, by simp only [Ops.opened, Ops.triple, Ops.dbl, ringOps]; ring⟩

variable (h2 : (2 : K) ≠ 0) (hF : F ≠ 0)
include h2 hF

theorem Touches.flip {P : Pt (-3 : K) b} {s} (h : Touches F P s) (o : P + P ≠ 0) : Touches F (-(P + P)) ((ringOps K).flip s) ∧ s.N ≠ 0 := by
  obtain ⟨X, N, Z, U, V, G⟩ := s
  obtain ⟨z, ⟨x, y, a, e⟩, l⟩ := h
  simp only [Prod.mk.injEq] at z e l
  have y0 : 2 * y ≠ 0 := fun c => o (a.add_self_eq_zero_iff.2 c)
  have n0 : N ≠ 0 := e.2 ▸ mul_ne_zero y0 (pow_ne_zero _ (mul_ne_zero hF z))
  have y1 : y ≠ 0 := right_ne_zero_of_mul y0
  obtain ⟨L, eL⟩ : ∃ L, L = U * V - G + N * N := ⟨_, rfl⟩
  refine ⟨⟨mul_ne_zero n0 z, ⟨_, _, (a.double y0 (div_mul_cancel₀ _ y0)).neg, ?_⟩, ?_⟩, n0⟩ <;> simp only [Ops.flip, Ops.triple, Ops.dbl, ringOps, ← eL, Prod.mk.injEq]
  · rw [show L = 3 * X ^ 2 - 3 * (F * Z) ^ 4 by linear_combination eL + l, e.1, e.2]
    constructor <;> field_simp <;> ring
  · linear_combination N ^ 4 * (eL + l)

theorem Touches.flips {P : Pt (-3 : K) b} {s} (h : Touches F P s) (o : ∀ i, (2 : ℤ) ^ i • P ≠ 0) : ∀ k, Touches F ((-2 : ℤ) ^ k • P) ((ringOps K).flips k s) ∧ ((ringOps K).flips k s).N ≠ 0 := by
  have ne (k) : (-2 : ℤ) ^ k • P + (-2 : ℤ) ^ k • P ≠ 0 := by
    rw [← two_zsmul, smul_smul, neg_pow, mul_left_comm, ← pow_succ', mul_smul]
    rcases neg_one_pow_eq_or ℤ k with e | e <;> simpa [e] using o (k + 1)
  have all (k) : Touches F ((-2 : ℤ) ^ k • P) ((ringOps K).flips k s) := by
    induction k with
    | zero => simpa [Ops.flips] using h
    | succ k ih => rw [Ops.flips]; convert (ih.flip h2 hF (ne k)).1 using 1; module
  exact fun k => ⟨all k, ((all k).flip h2 hF (ne k)).2⟩

theorem Touches.touch {P T : Pt (-3 : K) b} {s t} (h : Touches F P s) (g : Over F T t) (o : Fine P T) : Touches F (P + T) ((ringOps K).touch s t) := by
  obtain ⟨X, N, Z, U, V, G⟩ := s
  obtain ⟨z, ⟨x, y, a, e⟩, -⟩ := h
  obtain ⟨u, v, c, rfl⟩ := g
  simp only [Prod.mk.injEq] at z e
  obtain ⟨rfl, rfl⟩ := e
  have d : x - u ≠ 0 := fun q => by
    rcases (a.x_eq_iff c).1 (sub_eq_zero.1 q) with w | w
    exacts [o.1 (sub_eq_zero.2 w), o.2 (eq_neg_iff_add_eq_zero.1 w)]
  have hh : u * F ^ 2 * (Z * Z) - x * (F * Z) ^ 2 = -((x - u) * (F * Z) ^ 2) := by ring
  refine ⟨?_, ⟨_, _, a.add c (sub_ne_zero.1 d) (div_mul_cancel₀ _ d), ?_⟩, ?_⟩ <;> simp only [Ops.touch, Ops.triple, Ops.dbl, ringOps, Prod.mk.injEq, hh]
  · rw [show ∀ h : K, (Z - h) * (Z - h) - Z * Z - h * h = -2 * Z * h from fun _ => by ring]; simp [h2, z, d, hF]
  · rw [show ∀ h : K, (Z - h) * (Z - h) - Z * Z - h * h = -2 * Z * h from fun _ => by ring]; constructor <;> field_simp <;> ring
  · linear_combination (16 * (u - x) ^ 3 * (F * Z) ^ 12) * (c.eqn - a.eqn)

/-- The sums from the top window down to window j -/
def rung {G : Type} [AddCommGroup G] (T : ℕ → G) (top : ℕ) : ℕ → G
  | 0 => T top
  | k + 1 => (64 : ℤ) • rung T top k + T (top - (k + 1))

/-- STATUS: if no sum is exceptional, the ladder gives the sum of the points times 64^j, at a scale that is not zero. -/
theorem ladder_spec {T : ℕ → Pt (-3 : K) b} {n ts} (h : Holds F T (n + 1) ts) (o : ∀ k < n, (∀ i, (2 : ℤ) ^ i • rung T n k ≠ 0) ∧ Fine ((64 : ℤ) • rung T n k) (T (n - (k + 1)))) :
    ∃ Z r, Z ≠ 0 ∧ (ringOps K).ladder ts (F ^ 2) = (r, Z ^ 2, Z ^ 3) ∧ Over (F * Z) (rung T n n) r := by
  have l : ts.reverse.length = n + 1 := by simp [h.1]
  have at' (k) (hk : k < ts.reverse.length) : Over F (T (n - k)) ts.reverse[k] := by
    rw [List.getElem_reverse]; simpa [h.1] using h.2 (ts.length - 1 - k) (by simp at hk; omega)
  have all (k) (hk : k ≤ n) : Touches F (rung T n k) ((ts.reverse.tail.take k).foldl (fun s t => (ringOps K).touch ((ringOps K).flips 6 s) t) ((ringOps K).opened ((ringOps K).nth ts.reverse 0) (F ^ 2 * F ^ 2))) := by
    induction k with
    | zero => exact Over.opened (by rw [nth_eq (by omega)]; exact at' 0 _)
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by simp [h.1]; omega), List.foldl_append, List.getElem_tail]
      exact Touches.touch h2 hF (by simpa using ((ih (by omega)).flips h2 hF (o k hk).1 6).1) (at' _ _) (o k hk).2
  have := all n le_rfl
  rw [List.take_of_length_le (by simp [h.1])] at this
  exact ⟨_, _, this.1, by simp only [Ops.ladder, ringOps, Prod.mk.injEq, true_and]; constructor <;> ring, this.2.1⟩
end

variable {C : Curve}

/-- One table of six neighbouring teeth -/
def six : Shape := ⟨1, 6, 1, 0, 0⟩
/-- The digit of window j, and its value -/
def window (u j : ℕ) : ℕ := six.mark (u / 64 ^ j) 0 0
def worth (u j : ℕ) : ℤ := 2 * (u / 64 ^ j % 64 : ℕ) - 63

theorem Scaled.window (h : Room C six) {F} {P : C.Point} {t} (ht : Scaled F six P t) (u j : ℕ) :
    window u j / 2 < (t.getD 0 []).length ∧ Over F (worth u j • P) ((ops C).entry (t.getD 0 []) (window u j)) := by
  refine ⟨(ht 0 (by decide)).1 ▸ h.mark_lt .., ?_⟩
  have e : six.part P (u / 64 ^ j) 0 0 = worth u j • P := by
    rw [Shape.part, Shape.point_apply, Shape.val_apply, sum_congr rfl (g := fun i => sg ((u / 64 ^ j).testBit i) * 2 ^ i) fun v hv => by simp [Shape.seg, six, Shape.tooth, Shape.first, show v < 6 from mem_range.1 hv]]
    exact congrArg (· • P) ((sum_sg (u / 64 ^ j) 6).trans (by norm_num [worth]))
  exact e ▸ ht.entry h (m := 0) (by decide) (u / 64 ^ j) 0

theorem rung_smul (α : ℕ → ℤ) (P : C.Point) (n) : ∀ k, rung (fun j => α j • P) n k = rung α n k • P
  | 0 => rfl
  | k + 1 => by rw [rung, rung_smul α P n k, rung, smul_eq_mul]; module

theorem rung_worth {u n : ℕ} (hu : u < 64 ^ (n + 1)) : ∀ k ≤ n, rung (worth u) n k = 2 * (u / 64 ^ (n - k) : ℕ) - (64 ^ (k + 1) - 1)
  | 0, _ => by rw [rung, worth, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_succ]))]; simp
  | k + 1, h => by
    have := Nat.div_add_mod (u / 64 ^ (n - (k + 1))) 64
    rw [Nat.div_div_eq_div_mul, ← pow_succ, show n - (k + 1) + 1 = n - k by omega] at this
    rw [rung, rung_worth hu k (by omega), worth, smul_eq_mul, pow_succ _ (k + 1)]
    omega

/-- n + 1 windows have places for all scalars. -/
def Wide (C : Curve) (n : ℕ) : Prop := C.n < 64 ^ (n + 1) ∧ C.n % 128 = 9 ∧ 1 ≤ n
instance (C : Curve) (n) : Decidable (Wide C n) := by unfold Wide; infer_instance
def offsetOf (C : Curve) (n : ℕ) : ℕ := (64 ^ (n + 1) - C.n) / 2

/-- The sums are odd and small, and only the last addition, for k = 0, meets an exception. -/
theorem Wide.rungs {n k : ℕ} (w : Wide C n) (hk : k < C.n) {P : C.Point} (hP : P ≠ 0) :
    let α := worth (k + offsetOf C n)
    rung α n n = 2 * k - C.n ∧ ∀ j < n, (∀ i, (2 : ℤ) ^ i • rung α n j • P ≠ 0) ∧ (j + 1 < n ∨ k ≠ 0 → Fine ((64 : ℤ) • rung α n j • P) (α (n - (j + 1)) • P)) := by
  intro α
  obtain ⟨w1, w2, -⟩ := w
  have ev : 2 ∣ 64 ^ (n + 1) := (by decide : 2 ∣ 64).trans (dvd_pow_self _ (by omega))
  have hu : k + offsetOf C n < 64 ^ (n + 1) := by unfold offsetOf; omega
  have last : rung α n n = 2 * k - C.n := by
    rw [rung_worth hu n le_rfl, offsetOf, Nat.sub_self, pow_zero, Nat.div_one]
    have : (64 : ℤ) ^ (n + 1) = ((64 ^ (n + 1) : ℕ) : ℤ) := by push_cast; rfl
    omega
  have sm (j) : α j % 2 = 1 ∧ -63 ≤ α j ∧ α j ≤ 63 := by simp only [α, worth]; omega
  have odd (j) : rung α n j % 2 = 1 := by
    cases j with
    | zero => exact (sm _).1
    | succ j => have := sm (n - (j + 1)); simp only [rung, smul_eq_mul]; omega
  have big : 256 < C.n := by have := C.n_lower; have := C.bits_large; have : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have le (d) (hd : d ≤ n) : -C.n ≤ rung α n (n - d) ∧ rung α n (n - d) ≤ C.n ∧ (0 < d → -C.n ≤ 32 * rung α n (n - d) ∧ 32 * rung α n (n - d) ≤ C.n) := by
    induction d with
    | zero => simp only [Nat.sub_zero, last]; omega
    | succ d ih =>
      have := ih (by omega)
      rw [show n - d = n - (d + 1) + 1 by omega, rung, smul_eq_mul] at this
      have := sm (n - (n - (d + 1) + 1)); omega
  refine ⟨last, fun j hj => ⟨fun i => ?_, fun c => ?_⟩⟩
  · have := le (n - j) (by omega)
    rw [show n - (n - j) = j by omega] at this
    rw [smul_smul, Ne, C.zsmul_eq_zero_iff hP, (Int.prime_iff_natAbs_prime.2 (by simpa using C.n_prime)).dvd_mul]
    refine not_or.2 ⟨fun d => ?_, not_dvd_odd (odd j) (by rw [abs_lt]; omega)⟩
    have := Int.le_of_dvd two_pos ((Int.prime_iff_natAbs_prime.2 (by simpa using C.n_prime)).dvd_of_dvd_pow d); omega
  have nx : rung α n (j + 1) = 64 * rung α n j + α (n - (j + 1)) := rfl
  have a := le (n - (j + 1)) (by omega)
  rw [show n - (n - (j + 1)) = j + 1 by omega, nx] at a
  have s := sm (n - (j + 1))
  have o := odd j
  have e : j + 1 = n → 64 * rung α n j + α (n - (j + 1)) = 2 * k - C.n := fun q => by rw [← nx, q, last]
  rw [Fine, smul_smul, ← sub_smul, ← add_zsmul, Ne, Ne, C.zsmul_eq_zero_iff hP, C.zsmul_eq_zero_iff hP]
  generalize rung α n j = A at *
  generalize α (n - (j + 1)) = d at *
  clear le odd sm nx last hu ev w1
  rcases (show j + 1 < n ∨ j + 1 = n ∧ k ≠ 0 by omega) with q | q
  · have := a.2.2 (by omega)
    exact ⟨not_dvd_odd (x := 64 * A - d) (by omega) (abs_lt.2 ⟨by omega, by omega⟩), not_dvd_odd (x := 64 * A + d) (C := C) (by omega) (abs_lt.2 ⟨by omega, by omega⟩)⟩
  · have := e q.1
    exact ⟨not_dvd_two (abs_lt.2 ⟨by omega, by omega⟩) (by omega) (by omega) (by omega), not_dvd_two (x := 64 * A + d) (C := C) (abs_lt.2 ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)⟩

variable {n : ℕ} {F : C.F} {t}

def windows (C : Curve) (n : ℕ) (t : List (List (C.F × C.F))) (u : ℕ) : List (C.F × C.F) := (List.range (n + 1)).map fun j => (ops C).entry (t.getD 0 []) (window u j)

theorem windows_holds (h : Room C six) {P : C.Point} (ht : Scaled F six P t) (u) : Holds F (fun j => worth u j • P) (n + 1) (windows C n t u) :=
  ⟨by simp [windows], fun j _ => by simpa [windows] using (ht.window h u j).2⟩

/-- STATUS: for k in [1, n − 1], no addition of the ladder fails, and the result is [2k]P. -/
theorem windows_secret (h : Room C six) (w : Wide C n) {P : C.Point} (hP : P ≠ 0) (hF : F ≠ 0) (ht : Scaled F six P t) {k : ℕ} (hk : k < C.n) (h0 : k ≠ 0) :
    ∃ E r, E ≠ 0 ∧ (ops C).ladder (windows C n t (k + offsetOf C n)) (F ^ 2) = (r, E ^ 2, E ^ 3) ∧ Over (F * E) ((2 * k : C.S) • P) r := by
  obtain ⟨a, b⟩ := w.rungs hk hP
  obtain ⟨E, r, z, e, o⟩ := ladder_spec two_ne hF (windows_holds h ht (k + offsetOf C n)) fun j hj => by rw [rung_smul]; exact ⟨(b j hj).1, (b j hj).2 (.inr h0)⟩
  exact ⟨E, r, z, e, by rwa [rung_smul, a, smul_two_sub] at o⟩

theorem rung_tail (α : ℕ → ℤ) (n) : ∀ k ≤ n, rung (fun j => α (1 + j)) n k = rung α (n + 1) k
  | 0, _ => by simp [rung, add_comm]
  | k + 1, h => by rw [rung, rung_tail α n k (by omega), rung, show 1 + (n - (k + 1)) = n + 1 - (k + 1) by omega]

/-- STATUS: the sum of a comb of eight columns and of a key by windows, for a quarter of the key's number, is right unless its denominator is zero. -/
theorem windows_both {s : Shape} (f : Fits C s) (a : Ahead C s) (two : 2 ≤ s.count) (c8 : s.columns = 8) (h : Room C six) (w : Wide C n) {P Q : C.Point} (hQ : Q ≠ 0) (hF : F ≠ 0) {t'}
    (ht : Scaled 1 s P t) (ht' : Scaled F six Q t') {k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) :
    ∃ E r, (ops C).bothWindows s.columns ((ops C).rows s 1 t t (k₁ + 2 ^ s.columns + s.ahead C.n) (k₁ + 2 ^ s.columns + s.ahead C.n)) (F ^ 2, F ^ 3) (windows C n t' (k₂ + offsetOf C n)) = (r, E ^ 2, E ^ 3) ∧
      (E ≠ 0 → Over E ((2 * k₁ : C.S) • P + (2 * (4 * k₂) : C.S) • Q) r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := w.2.2; omega⟩
  obtain ⟨top, b⟩ := w.rungs h₂ hQ
  have H := rows_holds f ht ht 1 (k₁ + 2 ^ s.columns + s.ahead C.n) (k₁ + 2 ^ s.columns + s.ahead C.n)
  have G := windows_holds (n := m + 1) h ht' (k₂ + offsetOf C (m + 1))
  generalize windows .. = ks at G
  generalize worth _ = α at *
  obtain ⟨Y, r, y0, e, o⟩ := ladder_spec two_ne hF (n := m) (ts := ks.tail) (by simpa using G.drop 1) fun j hj => by
    rw [rung_smul (fun j => α (1 + j)), rung_tail α m j hj.le, show 1 + (m - (j + 1)) = m + 1 - (j + 1) by omega]; exact ⟨(b j (by omega)).1, (b j (by omega)).2 (.inl (by omega))⟩
  rw [rung_smul (fun j => α (1 + j)), rung_tail α m m le_rfl] at o
  obtain ⟨Z, z1, z2, z3⟩ := cols_spec (K := C.F) (a := -3) (b := C.b) two_ne a.1 (n := 1 * s.count) (by omega) H.1
  simp only [Ops.bothWindows, ops, e]
  generalize (ringOps C.F).cols _ _ = u at z1 z2 z3
  rw [z1]
  obtain ⟨e1, ll, A⟩ := adds_spec (K := C.F) (a := -3) (b := C.b) two_ne false (ps := [((ringOps C.F).nth (u.1.map ((ringOps C.F).raise · (F ^ 2, F ^ 3))) 2, (ringOps C.F).raise ((ringOps C.F).nth ks 0) (Z ^ 2, Z ^ 3))]) (by simp) [(Z ^ 2, Z ^ 3)]
  generalize (ringOps C.F).adds _ _ _ = v at e1 ll A
  have ez : (ringOps C.F).nth v.2.1 0 = ((Z * v.2.2) ^ 2, (Z * v.2.2) ^ 3) := by simp only [e1, Ops.nth, Ops.raise, ringOps, mul_pow]; rfl
  have dd : ((ringOps C.F).mul v.2.2 v.2.2, (ringOps C.F).mul ((ringOps C.F).mul v.2.2 v.2.2) v.2.2) = (v.2.2 ^ 2, v.2.2 ^ 3) := by simp only [ringOps, Prod.mk.injEq]; constructor <;> ring
  rw [ez, dd]
  generalize hc : List.set _ 2 _ = cs
  have lc : cs.length = 8 := by simp [← hc, z2, c8]
  obtain ⟨D, r', e2, B⟩ := chainUp_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne true ((ringOps C.F).raise r ((Z * v.2.2) ^ 2, (Z * v.2.2) ^ 3)) (E := Y) nofun (ts := cs) (List.ne_nil_of_length_pos (by omega))
  refine ⟨F * (Z * v.2.2) * (Y * D), r', by simp only [e2]; simp only [Ops.raise, ringOps, Prod.mk.injEq, true_and]; constructor <;> ring, fun z => ?_⟩
  simp only [mul_ne_zero_iff] at z
  have col := ((z3 1 _ one_ne_zero H).2 z.1.2.1).raise (D := F)
  rw [one_mul, mul_comm Z, c8] at col
  have sum := (A (F * Z) _ _ (mul_ne_zero hF z.1.2.1) (holds_one.2 (col.nth (i := 2) (by decide))) (holds_one.2 (G.nth (i := 0) (by omega)).raise)).2 z.1.2.2
  have := (B (F * (Z * v.2.2)) _ (fun j => s.col (k₁ + 2 ^ s.columns + s.ahead C.n) 0 s.count j • P + if j = 2 then α 0 • Q else 0) (by simp [z, hF]) (by convert o.raise (D := Z * v.2.2) using 1; ring) ⟨rfl, fun j hj => by
    have j8 : j < s.columns := by omega
    subst hc
    dsimp only
    rw [List.getElem_set, ← (s.column (Q := P) (u' := k₁ + 2 ^ s.columns + s.ahead C.n) j8).1, ← mul_assoc, c8]
    split <;> rename_i q
    · subst q; simpa using sum.nth (i := 0) (by simp [ll])
    · simpa [Ne.symm q] using col.raise.2 j (by simpa using hj)⟩).2 z.2.2
  rw [climb_eq, lc] at this
  convert this using 1
  rw [← smul_two_sub, ← (f.all a h₁).1, ← sum_smul_col, show (2 * (4 * k₂) : C.S) = ((4 * (2 * k₂ - C.n) : ℤ) : C.S) by simp; ring, C.intCast_smul, ← top, rung, Nat.sub_self, c8]
  simp only [smul_add, sum_add_distrib, smul_ite, smul_zero, sum_ite_eq', mem_range, if_pos (show 2 < 8 by decide), smul_eq_mul]
  module

/-- STATUS: the writer by windows gives all entries and the start at one scale Z ≠ 0. -/
theorem windowComb_spec (h : Room C six) {P : C.Point} (hP : P ≠ 0) {p} (e : Over 1 P p) {f : C.F} (hf : f ≠ 0) :
    let r := (ops C).windowComb p f
    ∃ Z, Z ≠ 0 ∧ List.Forall₂ (fun e q => Over Z (entryOf six P (0, e)) q) sixPlaces r.1 ∧ Over Z (2 • P) r.2.1 ∧ r.2.2 = (Z ^ 2, Z ^ 3) := by
  have fl := e.opened.flips two_ne one_ne_zero fun i c => long hP i (by rw [mul_smul, c, smul_zero])
  simp only [one_pow, mul_one] at fl
  simp only [Ops.windowComb, ops, show (ringOps C.F).one = 1 from rfl]
  have z0 : ((ringOps C.F).opened p 1).Z = 1 := rfl
  generalize (ringOps C.F).opened p 1 = s at fl z0
  have zl (v) (hv : v ≤ 5) : ((ringOps C.F).flips v s).Z * (ringOps C.F).lift s f (5 - v) = (ringOps C.F).lift s f 5 := by
    induction v with
    | zero => simp [Ops.flips, z0]
    | succ v ih => rw [← ih (by omega), show 5 - v = 5 - (v + 1) + 1 by omega, Ops.lift, show 4 - (5 - (v + 1)) = v by omega]; simp only [Ops.flips, Ops.flip, ringOps]; ring
  have F0 : (ringOps C.F).lift s f 5 ≠ 0 := by simp [Ops.lift, show (ringOps C.F).mul = (· * ·) from rfl, hf, (fl _).2]
  have th (v) (hv : v ≤ 5) : Over ((ringOps C.F).lift s f 5) (2 ^ (six.columns * (0 + v)) • P) ((ringOps C.F).tooth s f v) := by
    have o := (fl v).1.2.1
    have sc (q l) : (ringOps C.F).scaled q l = (ringOps C.F).raise q (l ^ 2, l ^ 3) := by simp only [Ops.scaled, Ops.raise, ringOps, Prod.mk.injEq]; constructor <;> ring
    rw [← zl v hv, Ops.tooth, sc, ← one_mul ((ringOps C.F).flips v s).Z, show six.columns * (0 + v) = v by simp [six], ← natCast_zsmul]
    refine Over.raise ?_
    split <;> rename_i c
    · convert o.neg using 1; rw [(Nat.odd_iff.2 c).neg_pow]; simp
    · convert o using 2; rw [(Nat.even_iff.2 (by omega)).neg_pow]; simp
  have m := made_spec two_ne (k := 5) (h.spaced hP (lo := 0) le_rfl) F0 (P := Plan.six) (order := sixOrder) rfl (by decide) (teeth := sixOrder.map ((ringOps C.F).tooth s f))
    (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v hv => th v (by revert v; decide))) [(ringOps C.F).tooth s f 1, (ringOps C.F).scaled (1, 1) ((ringOps C.F).lift s f 5)]
  rw [show Plan.six.entries sixOrder = [sixPlaces] by decide] at m
  generalize (ringOps C.F).made Plan.six _ _ = r at m ⊢
  obtain _ | ⟨⟨D, D0, a, b⟩, ⟨⟩⟩ := m
  refine ⟨_, mul_ne_zero F0 D0, b.imp fun e q o => ?_, ?_, ?_⟩
  · simpa [entryOf, Shape.first, six] using o
  · simpa [a, Ops.nth, six] using (th 1 (by decide)).raise
  · simp only [a, Ops.nth, Ops.raise, Ops.scaled, ringOps, List.headD_cons, List.map, List.getD_cons_succ, List.getD_cons_zero, Prod.mk.injEq]; constructor <;> ring

end NistP.SmallBase
