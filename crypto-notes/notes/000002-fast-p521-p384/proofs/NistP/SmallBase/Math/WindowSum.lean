import NistP.SmallBase.Math.WindowDigits
/-! # The sum by windows -/
namespace NistP.SmallBase
open Finset
variable {C : Curve} {P : C.Point} (hP : P ≠ 0)

section
include hP
theorem lasts {x : ℤ} (h : ¬ (C.n : ℤ) ∣ x) : Lasts (x • P) := fun i => by
  have p := Int.prime_iff_natAbs_prime.2 (show (C.n : ℤ).natAbs.Prime by simpa using C.n_prime)
  rw [smul_smul, Ne, C.zsmul_eq_zero_iff hP, p.dvd_mul]
  exact not_or.2 ⟨fun d => by have := Int.le_of_dvd two_pos (p.dvd_of_dvd_pow d); have := C.three_lt_n; omega, h⟩
theorem fine_of {x y : ℤ} (a : ¬ (C.n : ℤ) ∣ x - y) (b : ¬ (C.n : ℤ) ∣ x + y) : Fine (x • P) (y • P) := by
  rw [Fine, ← sub_smul, ← add_zsmul, Ne, Ne, C.zsmul_eq_zero_iff hP, C.zsmul_eq_zero_iff hP]; exact ⟨a, b⟩
theorem fine_odd {x y : ℤ} (o : (x + y) % 2 = 1) (a : -C.n < x - y ∧ x - y < C.n) (b : -C.n < x + y ∧ x + y < C.n) : Fine (x • P) (y • P) :=
  fine_of hP (not_dvd_odd (by omega) (abs_lt.2 a)) (not_dvd_odd o (abs_lt.2 b))
end

namespace Chain
variable {h : Chain} (r : h.Room C) {F : C.F} (hF : F ≠ 0)
include r hP

/-- The second and the fourth of four parts -/
theorem Room.even (e : h.tables = 4) (u j) : Fine (h.part C u 1 j • P) (h.part C u 3 j • P) := by
  have a := (r.part u j (m := 1) (by omega)).1
  have b := (r.part u j (m := 3) (by omega)).1
  have g : h.gap C.bits * 3 = h.gap C.bits * 1 + (2 * h.gap C.bits - 1 + 1) := by
    have : 0 < h.gap C.bits := by have := r.2.2.2.1; have := r.2.2.2.2.1; unfold gap; split <;> positivity
    omega
  have o := oddAt_odd (show 1 ≤ h.teeth by have := r.2.2.2.2.1; omega) u (h.place C.bits 1 j)
  have ne (s : ℤ) : h.part C u 1 j + s * h.part C u 3 j ≠ 0 := by
    rw [Chain.part, Chain.part, g, pow_add, pow_succ, mul_assoc, mul_left_comm s, ← mul_add]
    exact mul_ne_zero (by positivity) (by rw [mul_right_comm, ← mul_assoc]; omega)
  exact fine_of hP (not_dvd (by simpa [sub_eq_add_neg] using ne (-1)) (by rw [abs_lt]; omega)) (not_dvd (by simpa using ne 1) (by rw [abs_lt]; omega))

include hF
theorem Room.columns {u ps} (H : Holds F (fun i => h.part C u (i / h.columns C.bits) (i % h.columns C.bits) • P) (h.tables * h.columns C.bits) ps) :
    let c := h.columns C.bits
    let t := (ringOps C.F).columnsOf h c ps (F ^ 2, F ^ 3)
    ∃ G, G ≠ 0 ∧ t.2.2 = G ^ 2 ∧ t.1.length = c ∧ (∀ j < c, j + 1 < c ∨ ¬ h.parts → Over G (h.column C u j • P) ((ringOps C.F).nth t.1 j)) ∧
      (h.parts → Over G (h.part C u 0 (c - 1) • P) ((ringOps C.F).nth t.1 (c - 1)) ∧ Over G (h.part C u 1 (c - 1) • P) t.2.1) := by
  intro c t
  have c3 : 3 ≤ c := r.2.2.2.1
  have at' (m j) (hm : m < h.tables) (hj : j < c) {i} (e : i = c * m + j) : Over F (h.part C u m j • P) ((ringOps C.F).nth ps i) := by
    have := H.nth (i := c * m + j) (by nlinarith)
    rwa [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, add_zero, ← e] at this
  have p (j m) := r.part u j (m := m)
  rcases r.1 with e | e | e
  · have np : ¬ h.parts := fun q => by have := r.2.1 q; omega
    simp only [t, Ops.columnsOf, e, reduceIte, OfNat.one_ne_ofNat]
    exact ⟨F, hF, rfl, by simpa [e] using H.1, fun j hj _ => by simpa [Chain.column, e] using at' 0 j (by omega) hj (i := j) (by omega), fun q => absurd q np⟩
  · have l : ps.length = 2 * c := e ▸ H.1
    have k1 : h.parts.toNat ≤ 1 := Bool.toNat_le _
    simp only [t, Ops.columnsOf, if_pos e]
    generalize hz : (ps.take _).zip _ = z
    have lz : z.length = c - h.parts.toNat := by simp [← hz]; omega
    obtain ⟨e1, ll, A⟩ := adds_spec (K := C.F) (a := -3) (b := C.b) two_ne false (ps := z) (List.ne_nil_of_length_pos (by omega))
      ((if h.parts then [(ringOps C.F).nth ps (c - 1), (ringOps C.F).nth ps (2 * c - 1)] else []) ++ [(F ^ 2, F ^ 3)])
    obtain ⟨d, S⟩ := A F (h.part C u 0 · • P) (h.part C u 1 · • P) hF
      ⟨by simp, fun i hi => by subst hz; simp at hi; simpa [Ops.nth, show i < ps.length by omega] using at' 0 i (by omega) (by omega) (i := i) (by omega)⟩
      ⟨by simp, fun i hi => by subst hz; simp at hi; simpa [Ops.nth, show c + i < ps.length by omega] using at' 1 i (by omega) (by omega) (i := c + i) (by omega)⟩
    have d := d.2 fun i _ => by have := p i 0 (by omega); have := p i 1 (by omega); simp at *; exact fine_odd hP (by omega) (by omega) (by omega)
    have S := S d
    generalize (ringOps C.F).adds _ _ _ = v at *
    simp only [Bool.false_eq_true, if_false, one_mul, lz] at ll S
    have col (j) (hj : j < c - h.parts.toNat) (x) : Over (F * v.2.2) (h.column C u j • P) ((ringOps C.F).nth (v.1 ++ x) j) := by
      have := S.nth (ll ▸ hj)
      rw [if_pos hj, ← add_zsmul] at this
      simpa [Chain.column, e, sum_range_succ, Ops.nth, List.getElem?_append_left (ll ▸ hj)] using this
    refine ⟨F * v.2.2, mul_ne_zero hF d, ?_, ?_, fun j hj q => col j (by cases q' : h.parts <;> simp [q'] at q ⊢ <;> omega) _, fun q => ?_⟩
    · rw [e1]; cases h.parts <;> simp [Ops.nth, Ops.raise, ringOps, mul_pow]
    · rw [List.length_append, ll, e1]; cases h.parts <;> simp; omega
    · simp only [q, Bool.toNat_true, if_true] at ll e1 ⊢
      simpa [e1, Ops.nth, ← ll] using And.intro (at' 0 (c - 1) (by omega) (by omega) (i := c - 1) (by omega)).raise (at' 1 (c - 1) (by omega) (by omega) (i := 2 * c - 1) (by omega)).raise
  · have np : ¬ h.parts := fun q => by have := r.2.1 q; omega
    simp only [t, Ops.columnsOf, e, reduceIte, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff]
    have one (j) (hj : j < c) : let l := (ringOps C.F).adds false [((ringOps C.F).nth ps j, (ringOps C.F).nth ps (2 * c + j)), ((ringOps C.F).nth ps (c + j), (ringOps C.F).nth ps (3 * c + j))] []
        l.2.2 ≠ 0 ∧ Over (F * l.2.2) ((h.part C u 0 j + h.part C u 2 j) • P) ((ringOps C.F).nth l.1 0) ∧ Over (F * l.2.2) ((h.part C u 1 j + h.part C u 3 j) • P) ((ringOps C.F).nth l.1 1) := by
      obtain ⟨-, ll, A⟩ := adds_spec (K := C.F) (a := -3) (b := C.b) two_ne false
        (ps := [((ringOps C.F).nth ps j, (ringOps C.F).nth ps (2 * c + j)), ((ringOps C.F).nth ps (c + j), (ringOps C.F).nth ps (3 * c + j))]) (by simp) []
      obtain ⟨d, S⟩ := A F (h.part C u · j • P) (fun m => h.part C u (2 + m) j • P) hF
        ⟨rfl, fun | 0, _ => at' 0 j (by omega) hj (by omega) | 1, _ => at' 1 j (by omega) hj (by omega)⟩
        ⟨rfl, fun | 0, _ => at' 2 j (by omega) hj (by omega) | 1, _ => at' 3 j (by omega) hj (by omega)⟩
      have d := d.2 fun
        | 0, _ => by have := p j 0 (by omega); have := p j 2 (by omega); simp at *; exact fine_odd hP (by omega) (by omega) (by omega)
        | 1, _ => r.even hP e u j
      exact ⟨d, by simpa [add_zsmul] using (S d).nth (i := 0) (by simp [ll]), by simpa [add_zsmul] using (S d).nth (i := 1) (by simp [ll])⟩
    generalize hz : List.map _ (List.range c) = z
    have lz : z.length = c := by simp [← hz]
    obtain ⟨Z, z1, z2, z3, z4⟩ := merge_spec (K := C.F) (a := -3) (b := C.b) two_ne (ps := z) (by omega)
    have z0 : Z ≠ 0 := z3.2 fun i hi => by
      subst hz
      obtain ⟨a, b, d⟩ := one i (by simpa using hi)
      have := p i 0 (by omega); have := p i 1 (by omega); have := p i 2 (by omega); have := p i 3 (by omega)
      simp only [List.getElem_map, List.getElem_range]
      exact ⟨a, (d.fine_iff (mul_ne_zero hF a) b).2 (fine_odd hP (by simp at *; omega) (by omega) (by omega))⟩
    refine ⟨F * Z, mul_ne_zero hF z0, by rw [z1, mul_pow]; rfl, z2.trans lz, fun j hj _ => ?_, fun q => absurd q np⟩
    have := z4 F (mul_ne_zero hF z0) j (lz ▸ hj) _ _ (by subst hz; simpa using (one j hj).2.1) (by subst hz; simpa using (one j hj).2.2)
    convert this using 1
    simp only [Chain.column, e, sum_range_succ, sum_range_zero]; module

/-- STATUS: for k in [1, n − 1] no formula meets an exception but the last addition of a chain that selects, and the result is the abscissa of [2k]P times a denominator that is not zero. -/
theorem Room.window_sum (so : h.Sound) {t} (ht : h.Tabled F P t) {k : ℕ} (h0 : 0 < k) (hk : k < C.n) {n s : C.F} (hn : n ≠ 0)
    (hs : s = if h.selected ∧ (k : C.S) ^ 2 = (h.bad C : C.S) ^ 2 then -n else n) :
    ∃ x y E, E ≠ 0 ∧ IsAff ((2 * k : C.S) • P) x y ∧ (ringOps C.F).windowSum h (h.columns C.bits) (h.rows C t (k + h.offset C)) (F ^ 2, F ^ 3) s n = (x * E, E) := by
  obtain ⟨I, f⟩ := so C.F C.b two_ne three_ne
  obtain ⟨G, g0, g, lt, col, top⟩ := r.columns hP hF (r.rows ht (k + h.offset C))
  have T := r.column (k + h.offset C)
  have p (m) := r.part (k + h.offset C) (h.columns C.bits - 1) (m := m)
  have fails := fun s => r.fails s h0 hk
  have all := (down_eq _ _ (h.columns C.bits - 1) _ le_rfl).trans (by simpa [show h.columns C.bits - 1 + 1 = h.columns C.bits by have := r.2.2.2.1; omega] using r.total hk)
  obtain ⟨w, hw⟩ : ∃ w, h.width = w + 4 := ⟨h.width - 4, by have := r.2.2.2.2.1; unfold width; split <;> omega⟩
  obtain ⟨c, hc⟩ : ∃ c, h.columns C.bits = c + 2 := ⟨_, (Nat.sub_add_cancel (by have := r.2.2.2.1; omega)).symm⟩
  simp only [Ops.windowSum, g, Fails]
  simp only [hc, Nat.add_one_sub_one, Fails] at *
  generalize (ringOps C.F).columnsOf .. = q at *
  have sum2 : h.parts → h.column C (k + h.offset C) (c + 1) = h.part C (k + h.offset C) 0 (c + 1) + h.part C (k + h.offset C) 1 (c + 1) := fun z => by simp [Chain.column, r.2.1 z, sum_range_succ]
  generalize h.column C (k + h.offset C) = α at *
  set A := down (2 ^ h.width) α (c + 1) with hA
  have next (j) : A (j + 1) = 16 * (2 ^ w * A j) + α (c - j) := by rw [hA, down, hw, Nat.add_sub_add_right]; ring
  have odd (j) : A j % 2 = 1 := by
    cases j with
    | zero => exact (T _).2
    | succ j => have := T (c - j); rw [next]; omega
  have shrink {a : ℤ} {N : ℤ} (b : -N < 2 ^ w * a ∧ 2 ^ w * a < N) : -N < a ∧ a < N := by
    have : (1 : ℤ) ≤ 2 ^ w := one_le_pow₀ one_le_two
    constructor <;> nlinarith
  have small (d) (hd : d ≤ c) : -C.n < 8 * (2 ^ w * A (c - d)) ∧ 8 * (2 ^ w * A (c - d)) < C.n := by
    induction d with
    | zero => have := next c; have := T (c - c); simp only [Nat.sub_zero]; omega
    | succ d ih =>
      have := shrink (a := 8 * A (c - d)) (by rw [mul_left_comm]; exact ih (by omega))
      rw [show c - d = c - (d + 1) + 1 by omega, next] at this
      have := T (c - (c - (d + 1))); omega
  have small (j) (hj : j ≤ c) : (-C.n < 8 * (2 ^ w * A j) ∧ 8 * (2 ^ w * A j) < C.n) ∧ -C.n < 8 * A j ∧ 8 * A j < C.n := by
    have := small (c - j) (by omega)
    rw [show c - (c - j) = j by omega] at this
    exact ⟨this, shrink (by rw [mul_left_comm]; exact this)⟩
  have la (j) (hj : j ≤ c) : Lasts (A j • P) := lasts hP (not_dvd_odd (odd j) (by have := small j hj; rw [abs_lt]; omega))
  have W (a : ℤ) : (2 : ℤ) ^ h.width • a • P = (16 * (2 ^ w * a)) • P := by rw [hw]; module
  have ll : (q.1.take (c + 1)).tail.reverse.length = c := by simp [lt]
  have run (j) (hj : j ≤ c) : I G (A j • P) (((q.1.take (c + 1)).tail.reverse.take j).foldl ((ringOps C.F).window h) ((ringOps C.F).opening h ((ringOps C.F).nth q.1 (c + 1)) q.2.1 (G ^ 2))) := by
    induction j with
    | zero =>
      have l0 : Lasts (α (c + 1) • P) := la 0 hj
      by_cases z : h.parts
      · have a := p 0 (by have := r.2.1 z; omega)
        have b := p 1 (by have := r.2.1 z; omega)
        simp only [if_true, one_ne_zero, if_false] at a b
        have := f.opening g0 (top z).1 (lasts hP (not_dvd_odd a.2 (by rw [abs_lt]; omega))) fun _ => ⟨(top z).2,
          lasts hP (not_dvd (mul_ne_zero (by positivity) fun e => by have := oddAt_odd (show 1 ≤ h.teeth by have := r.2.2.2.2.1; omega) (k + h.offset C) (h.place C.bits 1 (c + 1)); omega) (by rw [abs_lt]; omega)),
          fine_odd hP (by omega) (by omega) (by omega), by rwa [← add_zsmul, ← sum2 z]⟩
        rwa [if_pos z, ← add_zsmul, ← sum2 z] at this
      · simpa [z, hA, down] using f.opening (U := 0) (u := q.2.1) g0 (col _ (by omega) (.inr z)) l0 fun y => absurd y z
    | succ j ih =>
      have e : (2 : ℤ) ^ h.width • A j • P + α (c - j) • P = A (j + 1) • P := by rw [W, next, add_zsmul]
      have := small (j + 1) hj; have := T (c - j); have := next j
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, ← e]
      refine f.window g0 (ih (by omega)) (la j (by omega)) ?_ (W _ ▸ fine_odd hP (by omega) (by omega) (by omega)) fun _ => e ▸ la _ hj
      have := col (c - j) (by omega) (.inl (by omega))
      rw [nth_eq (by omega)] at this
      simpa [lt, show c - 1 - j + 1 = c - j by omega] using this
  have run := run c le_rfl
  rw [List.take_of_length_le ll.le] at run
  have c0 := col 0 (by omega) (.inl (by omega))
  have fin := f.closing g0 run (la c le_rfl) c0
  have last := next c
  rw [all, Nat.sub_self] at last
  have t0 := T 0
  have sm := (small c le_rfl).1
  rw [← smul_two_sub]
  generalize (ringOps C.F).closing .. = v at *
  have nz : ¬ (C.n : ℤ) ∣ 2 * k - C.n := not_dvd_odd (by have := odd (c + 1); omega) (by rw [abs_lt]; omega)
  by_cases z : h.selected
  · simp only [z, if_true, true_and, ← fails z] at fin hs ⊢
    have out {R : C.Point} {a b : C.F × C.F} (e : Across G R a) (σ : C.F) (hσ : σ = 1 ∨ σ = -1) (s : C.F) (es : s = σ * n) {a' b' : C.F × C.F} (o : (a', b') = if σ = 1 then (a, b) else (b, a)) :
        ∃ x y E, E ≠ 0 ∧ IsAff R x y ∧ ((a'.1 + b'.1) * n + (a'.1 - b'.1) * s, ((a'.2 + b'.2) * n + (a'.2 - b'.2) * s) * G ^ 2) = (x * E, E) := by
      obtain ⟨x, y, Z, i, z0, rfl⟩ := e
      refine ⟨x, y, 2 * n * (G * Z) ^ 2, by simp [two_ne, hn, g0, z0], i, ?_⟩
      have : (-1 : C.F) ≠ 1 := fun e => two_ne (C := C) (by linear_combination -e)
      rcases hσ with rfl | rfl <;> simp only [this, if_true, if_false, Prod.mk.injEq] at o <;> simp only [o.1, o.2, es, Prod.mk.injEq] <;> constructor <;> ring
    split at hs <;> rename_i b
    · have : (2 : ℤ) ^ (h.width + 1) • A c • P = (2 * k - C.n : ℤ) • P := by
        rw [pow_succ', mul_smul, W, smul_smul, ← sub_eq_zero, ← sub_smul, C.zsmul_eq_zero_iff hP]
        have := dvd_sub b (dvd_refl (C.n : ℤ)); convert this using 1; omega
      exact out (b := v.1) (this ▸ fin.2) (-1) (.inr rfl) s (by simp [hs]) (if_neg fun e => two_ne (C := C) (by linear_combination -e)).symm
    · have := fin.1 (W _ ▸ fine_of hP (fun d => b (by have := dvd_add d (dvd_refl (C.n : ℤ)); convert this using 1; omega)) (last ▸ nz))
      rw [W, ← add_zsmul, ← last] at this
      exact out (b := v.2) this 1 (.inl rfl) s (by simp [hs]) (if_pos rfl).symm
  · simp only [z, Bool.false_eq_true, if_false] at fin ⊢
    obtain ⟨Z, z0, e, o⟩ := fin
    obtain ⟨D, r', e2, B⟩ := chainUp_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne true v.1 (E := Z) nofun (ts := [(ringOps C.F).nth q.1 0]) (by simp)
    rw [show (2 : ℤ) ^ (h.width - 1) • A c • P = (8 * (2 ^ w * A c)) • P by rw [hw, show w + 4 - 1 = w + 3 from rfl]; module] at o
    obtain ⟨b1, b2⟩ := B G _ (fun _ => α 0 • P) (mul_ne_zero g0 z0) o (holds_one.2 c0)
    have s : 2 • (8 * (2 ^ w * A c)) • P + α 0 • P = (2 * k - C.n : ℤ) • P := by rw [last]; module
    have d0 := b1.2 ⟨⟨fun x => not_dvd_odd (C := C) (x := 8 * (2 ^ w * A c) - α 0) (by omega) (abs_lt.2 (by omega)) (by rw [← C.zsmul_eq_zero_iff hP, sub_smul, x, sub_self]),
      by rw [s, Ne, C.zsmul_eq_zero_iff hP]; exact nz⟩, trivial⟩
    obtain ⟨x, y, i, rfl⟩ := b2 d0
    exact ⟨x, y, (G * (Z * D)) ^ 2, by simp [g0, z0, d0], s ▸ i, by simp only [e, e2]; simp only [ringOps, Prod.mk.injEq, true_and]; ring⟩

end Chain
end NistP.SmallBase
