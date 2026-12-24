import NistP.Small.Extra.Teeth
import NistP.Small.Extra.Lift
import NistP.Small.Check.ExtraBatch
import NistP.Protocol.Batch
/-! # Batches: rows of affine additions, tables of any teeth, and the sum of the columns -/
namespace NistP.Small
open Finset NistP.SmallBase
set_option exponentiation.threshold 600
section
variable {K : Type} [Field K] [DecidableEq K] {a b : K}

theorem unchain_spec {u : K} : ∀ (r : List K) (l : K), u * r.foldl (· * ·) l = 1 →
    ((ringOps K).unchain u l r).2 * l = 1 ∧ List.Forall₂ (fun h i => i * h = 1) r ((ringOps K).unchain u l r).1
  | [], _, h => ⟨h, .nil⟩
  | x :: r, l, h => by
    obtain ⟨e, f⟩ := unchain_spec r (l * x) h
    exact ⟨by show ((ringOps K).unchain u (l * x) r).2 * x * l = 1; linear_combination e, .cons (by show l * ((ringOps K).unchain u (l * x) r).2 * x = 1; linear_combination e) f⟩

theorem inverses_spec {run m : ℕ} (hr : 0 < run) {h : List K} (l : h.length = run * (m + 1)) {i : K} (hi : i * ((ringOps K).ends run h).2 = 1) :
    List.Forall₂ (fun h i => i * h = 1) h ((ringOps K).inverses run h i) := by
  have c : List.Forall₂ (fun a b => b * a = ((ringOps K).ends run h).2) ((List.range run).map fun c => ((ringOps K).strand run h c).foldl (· * ·) (h.getD c 0)) ((ringOps K).ends run h).1 :=
    (others_spec (by simp; omega)).2
  refine List.forall₂_of_length_eq_of_get (by simp [Ops.inverses]) fun j hj _ => ?_
  have lt := Nat.mod_lt j hr
  have q : j / run < m + 1 := Nat.div_lt_of_lt_mul (l ▸ hj)
  have e := c.get (i := j % run) (by simpa) (by rw [← c.length_eq]; simpa)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at e
  obtain ⟨a1, a2⟩ := unchain_spec (u := ((ringOps K).ends run h).1.getD (j % run) 0 * i) ((ringOps K).strand run h (j % run)) (h.getD (j % run) 0) (by
    rw [← hi, ← e, List.getD_eq_getElem _ _ (by rw [← c.length_eq]; simpa)]; ring)
  simp only [Ops.inverses, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (show j % run < _ by simpa), List.getElem_map, List.getElem_range]
  have s : ((ringOps K).strand run h (j % run)).length = m := by simp [Ops.strand, l, Nat.mul_div_cancel_left _ hr]
  cases d : j / run with
  | zero =>
    have : j % run = j := Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt hr).1 d)
    rw [List.getD_cons_zero, ← List.getD_eq_getElem h 0 hj]; rw [this] at a1 ⊢; exact a1
  | succ d' =>
    have := a2.get (i := d') (by omega) (by rw [← a2.length_eq]; omega)
    rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by erw [← a2.length_eq]; omega), ← List.getD_eq_getElem h 0 hj]
    simp only [Ops.strand, List.get_eq_getElem, List.getElem_map, List.getElem_range, ← d, Nat.div_add_mod] at this
    exact this

/-- The list has the points as (x, y). -/
def Plain (f : ℕ → Pt a b) (n : ℕ) (l : List (K × K)) : Prop := l.length = n ∧ ∀ i (h : i < l.length), IsAff (f i) l[i].1 l[i].2

theorem over_one (h2 : (2 : K) ≠ 0) {P : Pt a b} {x y : K} : Over 1 P (x, y + y) ↔ IsAff P x y :=
  ⟨fun ⟨u, v, h, e⟩ => by
    simp only [one_pow, mul_one, Prod.mk.injEq, ← two_mul, mul_eq_mul_left_iff, h2, or_false] at e
    exact e.1 ▸ e.2 ▸ h, fun h => ⟨x, y, h, by simp [two_mul]⟩⟩

theorem plus_spec (h2 : (2 : K) ≠ 0) {P Q : Pt a b} {p : (K × K) × K × K} (hp : IsAff P p.1.1 p.1.2) (hq : IsAff Q p.2.1 p.2.2) {l} (hl : l * (p.1.1 - p.2.1) = 1) :
    IsAff (P + Q) ((ringOps K).plus p l).1 ((ringOps K).plus p l).2 := by
  have := ((over_one h2).2 hp).secant h2 one_ne_zero (l := l / 2) (Q := 1 / 2) (by simpa) ((over_one h2).2 hq) (by rw [← hl]; ring)
  rw [show (1 : K) / 2 + 1 / 2 = 1 by field_simp; ring, one_mul] at this
  refine (over_one h2).1 (cast (congrArg _ ?_) this)
  simp only [Ops.secant, Ops.plus, Ops.dbl, ringOps, Prod.mk.injEq]
  rw [show (p.2.2 + p.2.2 - (p.1.2 + p.1.2)) * (l / 2) = (p.2.2 - p.1.2) * l by field_simp; ring]
  refine ⟨by ring, ?_⟩
  field_simp
  linear_combination (2 * (p.2.2 - p.1.2)) * hl

/-- STATUS: a row adds affine points, unless what it inverts is zero. -/
theorem row_spec (h2 : (2 : K) ≠ 0) {run m : ℕ} (hr : 0 < run) {f g : ℕ → Pt a b} {p q} (hp : Plain f (run * (m + 1)) p) (hq : Plain g (run * (m + 1)) q)
    (z : (((ringOps K).ends run ((ringOps K).gaps (p.zip q))).2)⁻¹ ≠ 0) :
    Plain (fun i => f i + g i) (run * (m + 1)) ((ringOps K).row run (p.zip q) (((ringOps K).ends run ((ringOps K).gaps (p.zip q))).2)⁻¹) := by
  have l : (p.zip q).length = run * (m + 1) := by simp [hp.1, hq.1]
  have c := inverses_spec hr (h := (ringOps K).gaps (p.zip q)) (by rw [Ops.gaps, List.length_map, l]) (inv_mul_cancel₀ fun c => z (by rw [c, inv_zero]))
  have n := c.length_eq
  rw [Ops.gaps, List.length_map] at n
  refine ⟨by rw [Ops.row, List.length_zipWith, Ops.gaps, ← n, min_self, l], fun i hi => ?_⟩
  have lt : i < (p.zip q).length := by rw [Ops.row, List.length_zipWith] at hi; omega
  simp only [Ops.row, List.getElem_zipWith]
  refine plus_spec h2 ?_ ?_ ?_
  · simpa using hp.2 i (by rw [hp.1, ← l]; exact lt)
  · simpa using hq.2 i (by rw [hq.1, ← l]; exact lt)
  · simpa [Ops.gaps, ringOps] using c.get (i := i) (by simpa [Ops.gaps] using lt) (n ▸ lt)

theorem Plain.doubled (h2 : (2 : K) ≠ 0) {f : ℕ → Pt a b} {n l} : Plain f n l ↔ Holds 1 f n (l.map fun p => (p.1, p.2 + p.2)) := by
  simp only [Plain, Holds, List.length_map, List.getElem_map, over_one h2]
end

variable {C : Curve}

theorem offAll_iff {g} (all : (∀ k < 7 * g, toothAt g k < 7 * g) ∧ ∀ j < 7 * g, ∃ k < 7 * g, toothAt g k = j) (off : C.F) {ps : List (C.F × C.F)} (l : ps.length = 7 * g) :
    (ops C).offAll g (4 * C.b) off ((ops C).twiceY ps) = 0 ↔ off = 0 ∧ ∀ p ∈ ps, p.2 ^ 2 = Curve.rhs p.1 := by
  have h4 : (4 : C.F) ≠ 0 := by rw [show (4 : C.F) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne two_ne
  have one (j) (hj : j < ps.length) : (ops C).sub ((ops C).cubic (4 * C.b) ((ops C).nth ((ops C).twiceY ps) j).1) ((ops C).mul ((ops C).nth ((ops C).twiceY ps) j).2 ((ops C).nth ((ops C).twiceY ps) j).2) = 0 ↔
      ps[j].2 ^ 2 = Curve.rhs ps[j].1 := by
    rw [nth_eq (by simpa [Ops.twiceY])]
    simp only [Ops.twiceY, List.getElem_map]
    show (ops C).cubic (4 * C.b) ps[j].1 - (ps[j].2 + ps[j].2) * (ps[j].2 + ps[j].2) = 0 ↔ _
    rw [cubic_eq, show 4 * Curve.rhs ps[j].1 - (ps[j].2 + ps[j].2) * (ps[j].2 + ps[j].2) = 4 * (Curve.rhs ps[j].1 - ps[j].2 ^ 2) by ring, mul_eq_zero, or_iff_right h4, sub_eq_zero, eq_comm]
  rw [Ops.offAll, show ∀ a : C.F, (ops C).sub a (ops C).zero = a from sub_zero, allZero_iff _ _ (by simp) (by simp), List.forall_mem_append, and_comm, List.forall_mem_singleton, List.forall_mem_map]
  refine and_congr_right fun _ => ⟨fun h p hp => ?_, fun h k hk => (one _ (l ▸ all.1 k (List.mem_range.1 hk))).2 (h _ (List.getElem_mem _))⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨k, hk, rfl⟩ := all.2 j (l ▸ hj)
  exact (one _ hj).1 (h k (List.mem_range.2 hk))
theorem teethOk : ∀ g ∈ [3, 4], (∀ k < 7 * g, toothAt g k < 7 * g) ∧ ∀ j < 7 * g, ∃ k < 7 * g, toothAt g k = j := by decide

/-- The signs of the heads -/
def headSigns (g : ℕ) : List Signed := (headLevels g).foldl Signed.next (Signed.teeth (List.range (7 * g)))
def HeadsOk (g : ℕ) : Prop := Signed.sound (Signed.teeth (List.range (7 * g))) (headLevels g) ∧ (headSigns g).length = 12 * g ∧ ∀ e < 64 * g, Signed.apart (headSigns g) [summands g e] ∧
  (Signed.both (headSigns g) [summands g e]).getD (if e % 8 < 4 then 1 else 0) (0, 0) = (127 * 2 ^ (7 * (e / 64)), (64 + e % 64) * 2 ^ (7 * (e / 64)))
theorem headsOk : ∀ g ∈ [3, 4], HeadsOk g := by unfold HeadsOk; decide +kernel

/-- Entry e, counted over all tables -/
def entryAt (T : ℕ → C.Point) (e : ℕ) : C.Point := tableF (fun v => T (7 * (e / 64) + v)) (T (7 * (e / 64) + 6)) 6 (e % 64)
def Headed (g : ℕ) (T : ℕ → C.Point) (l : List (C.F × C.F)) : Prop := Plain (fun i => ((headSigns g).getD i (0, 0)).val T (7 * g)) (12 * g) l

theorem heads_spec {g} (ok : HeadsOk g) {T : ℕ → C.Point} {ps} (h : Plain T (7 * g) ps) (z : (((ops C).heads g ((ops C).twiceY ps)).2.2)⁻¹ ≠ 0) :
    Headed g T ((ops C).affine ((ops C).heads g ((ops C).twiceY ps)) (((ops C).heads g ((ops C).twiceY ps)).2.2)⁻¹) := by
  obtain ⟨D, e, q⟩ := levels_any (T := T) (t := 7 * g) two_ne (headLevels g) ((ops C).twiceY ps) ok.1 [((ops C).one, (ops C).one)]
  have H := (Plain.doubled two_ne).1 h
  simp only [Ops.heads, e, show (ops C).nth ([((ops C).one, (ops C).one)].map ((ops C).raise · (D ^ 2, D ^ 3))) 0 = (D ^ 2, D ^ 3) from Prod.ext (one_mul _) (one_mul _)] at z ⊢
  have D0 : D ≠ 0 := fun c => z (by simp [c, Ops.dbl, ops, ringOps])
  have p := q 1 one_ne_zero D0 (List.forall₂_of_length_eq_of_get (by simp [Signed.teeth, Ops.twiceY, h.1]) fun v hv hv' => by
    have lt : v < 7 * g := by simpa [Signed.teeth] using hv
    simp only [Signed.teeth, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    refine ⟨⟨fun _ => id, v, lt, by simp⟩, ?_⟩
    rw [Signed.val, Finset.sum_eq_single_of_mem v (Finset.mem_range.2 lt) fun w _ c => by simp [Signed.coef, c.symm], show Signed.coef (2 ^ v, 2 ^ v) v = 1 by simp [Signed.coef, sg], one_smul]
    exact H.2 v hv')
  have l := p.length_eq.symm.trans ok.2.1
  refine ⟨by rw [Ops.affine, List.length_map, l], fun i hi => ?_⟩
  have lt : i < 12 * g := by rwa [Ops.affine, List.length_map, l] at hi
  obtain ⟨x, y, a, c⟩ := (p.nth (ok.2.1 ▸ lt)).2
  rw [nth_eq (l ▸ lt)] at c
  have := two_ne (C := C)
  simp only [Ops.affine, List.getElem_map]
  erw [c]
  simp only [Ops.raise, Ops.dbl, ops, ringOps, sub_zero, ← two_mul]
  convert a using 1
  exacts [rfl, by field_simp, by field_simp]

theorem val_table {g e} (he : e < 64 * g) (T : ℕ → C.Point) : Signed.val T (7 * g) (127 * 2 ^ (7 * (e / 64)), (64 + e % 64) * 2 ^ (7 * (e / 64))) = entryAt T e := by
  have := Signed.val_full (fun v => T (7 * (e / 64) + v)) (k := 6) (x := (127, 64 + e % 64)) rfl (by have : ∀ r < 64, (64 + r).testBit 6 := by decide
                                                                                                     exact this _ (Nat.mod_lt _ (by decide)))
  rw [entryAt, ← show 64 + e % 64 - 2 ^ 6 = e % 64 by omega, ← this, Signed.val, Signed.val, show 7 * g = 7 * (e / 64) + 7 + (7 * g - 7 * (e / 64) - 7) by omega, sum_range_add, sum_range_add,
    sum_eq_zero fun v hv => by rw [Signed.coef, if_neg (by have := mem_range.1 hv; simp [Nat.testBit_mul_two_pow]; omega), zero_zsmul],
    sum_eq_zero (s := range (_ - 7)) fun v _ => by
      rw [Signed.coef, if_neg (by rw [Nat.testBit_mul_two_pow, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 127 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp), zero_zsmul], zero_add, add_zero]
  exact sum_congr rfl fun v _ => by simp [Signed.coef, Nat.testBit_mul_two_pow]

theorem good_heads {g} (ok : HeadsOk g) : ∀ x ∈ headSigns g, x.Good (7 * g) := by
  have step : ∀ (L : List Level) (pool : List Signed), Signed.sound pool L → (∀ x ∈ pool, x.Good (7 * g)) → ∀ x ∈ L.foldl Signed.next pool, x.Good (7 * g) := fun L => by
    induction L with
    | nil => exact fun _ _ h => h
    | cons a L ih =>
      intro pool s h
      simp only [Signed.sound, Signed.apart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at s
      have get (i) (hi : i < pool.length) : (pool.getD i (0, 0)).Good (7 * g) := by rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
      refine ih _ s.2 fun x hx => ?_
      simp only [Signed.next, Signed.both, List.map_map, List.mem_append, List.mem_map, Function.comp_def] at hx
      rcases hx with (⟨y, m, rfl⟩ | ⟨y, m, rfl⟩) | ⟨y, m, rfl⟩
      · exact (Signed.both_spec (fun _ => (0 : ℤ)) (s.1.1.2 y m).2 (get _ (s.1.1.2 y m).1.1) (get _ (s.1.1.2 y m).1.2)).1.1
      · exact (Signed.both_spec (fun _ => (0 : ℤ)) (s.1.1.2 y m).2 (get _ (s.1.1.2 y m).1.1) (get _ (s.1.1.2 y m).1.2)).2.1
      · exact get _ (s.1.2 y m)
  refine step _ _ ok.1 fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  exact ⟨fun _ => id, v, List.mem_range.1 hv, by simp⟩

/-- The summands of n entries from first on -/
theorem halves_plain {g} (ok : HeadsOk g) {T : ℕ → C.Point} {l} (h : Headed g T l) {first n} (le : first + n ≤ 64 * g) :
    ∃ p q f f', (ops C).halves g first n l = List.zip p q ∧ Plain f n p ∧ Plain f' n q ∧ ∀ i < n, f i + f' i = entryAt T (first + i) := by
  have nth (i) (hi : i < 12 * g) : IsAff (((headSigns g).getD i (0, 0)).val T (7 * g)) ((ops C).nth l i).1 ((ops C).nth l i).2 := by rw [nth_eq (h.1 ▸ hi)]; exact h.2 i _
  have ap (i) (hi : i < n) := (ok.2.2 (first + i) (by omega)).1
  simp only [Signed.apart, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ok.2.1] at ap
  refine ⟨_, _, fun i => ((headSigns g).getD (summands g (first + i)).1 (0, 0)).val T (7 * g),
    fun i => if (first + i) % 8 < 4 then -((headSigns g).getD (summands g (first + i)).2 (0, 0)).val T (7 * g) else ((headSigns g).getD (summands g (first + i)).2 (0, 0)).val T (7 * g),
    (List.zip_map' ..).symm, ⟨by simp, fun i hi => ?_⟩, ⟨by simp, fun i hi => ?_⟩, fun i hi => ?_⟩
  · simpa only [List.getElem_map, List.getElem_range', one_mul] using nth _ (ap i (by simpa using hi)).1.1
  · have := nth _ (ap i (by simpa using hi)).1.2
    simp only [List.getElem_map, List.getElem_range', one_mul]
    split
    · simpa [Ops.neg, ops, ringOps] using this.neg
    · exact this
  · have get (j) (hj : j < 12 * g) : ((headSigns g).getD j (0, 0)).Good (7 * g) := by rw [List.getD_eq_getElem _ _ (ok.2.1 ▸ hj)]; exact good_heads ok _ (List.getElem_mem _)
    obtain ⟨⟨-, a⟩, -, b⟩ := Signed.both_spec T (ap i hi).2 (get _ (ap i hi).1.1) (get _ (ap i hi).1.2)
    rw [← val_table (g := g) (by omega), ← (ok.2.2 (first + i) (by omega)).2]
    dsimp only
    split
    · rw [← sub_eq_add_neg, ← b]; rfl
    · rw [← a]; rfl

theorem join_spec (r : C.F × C.F) (E : C.F) {l : List (C.F × C.F)} (ne : l ≠ []) : ∃ r' E', (ops C).chainUp true r (E ^ 2, E ^ 3) ((ops C).twiceY l) = (r', E' ^ 2, E' ^ 3) ∧
    ∀ (A : C.Point) f, Arrived A E r → Plain f l.length l → Arrived (climb f l.length A) E' r' := by
  obtain ⟨D, r', e, g⟩ := chainUp_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne true r (E := E) nofun (ts := (ops C).twiceY l) (by simpa [Ops.twiceY])
  rw [show ((ops C).twiceY l).length = l.length from List.length_map ..] at g
  exact ⟨r', E * D, e, fun A f o H z => by
    simpa using (g 1 A f (by simpa using left_ne_zero_of_mul z) (by simpa using o (left_ne_zero_of_mul z)) ((Plain.doubled two_ne).1 H)).2 (right_ne_zero_of_mul z)⟩

theorem climb_add {G : Type} [AddCommGroup G] (T : ℕ → G) (k : ℕ) : ∀ n R, climb T (k + n) R = climb T k (climb (fun i => T (k + i)) n R)
  | 0, _ => rfl
  | n + 1, _ => climb_add T k n _

theorem index_bit (s : Shape) (u j : ℕ) : ∀ t lo, s.index u j lo t < 2 ^ t ∧ ∀ v < t, (s.index u j lo t).testBit v = u.testBit (s.columns * (lo + v) + j)
  | 0, _ => ⟨by simp [Shape.index], nofun⟩
  | t + 1, lo => by
    obtain ⟨a, b⟩ := index_bit s u j t (lo + 1)
    have c := Bool.toNat_lt (u.testBit (s.columns * lo + j))
    refine ⟨by rw [Shape.index, pow_succ]; omega, fun v hv => ?_⟩
    rw [Shape.index]
    cases v with
    | zero => rw [Nat.testBit_zero, add_zero]; cases u.testBit (s.columns * lo + j) <;> simp <;> omega
    | succ v => rw [Nat.testBit_succ, show ((u.testBit (s.columns * lo + j)).toNat + 2 * s.index u j (lo + 1) t) / 2 = s.index u j (lo + 1) t by omega, b v (by omega), add_assoc lo, add_comm 1]

/-- The entry that a digit names is the sum of the teeth with the bits of its column as signs. -/
theorem entry_spec {T : ℕ → C.Point} {t : ℕ} {tab} (h : Holds 1 (tableF T (T t) t) (2 ^ t) tab) (k u j : ℕ) :
    digitAt k 0 t u j / 2 < 2 ^ t ∧ Over 1 (∑ v ∈ range (t + 1), sg (u.testBit (k * v + j)) • T v) ((ops C).entry tab (digitAt k 0 t u j)) := by
  obtain ⟨a, b⟩ := index_bit ⟨k, 0, 0, 0, 0⟩ u j t 0
  simp only [zero_add] at b
  simp only [digitAt, Nat.sub_zero, Ops.entry, sum_range_succ]
  generalize Shape.index _ u j 0 t = low at a b
  cases u.testBit (k * t + j)
  · have e : (2 * (2 ^ t - 1 - low) + 1) / 2 = 2 ^ t - (low + 1) := by omega
    simp only [Bool.false_eq_true, if_false, e, show (2 * (2 ^ t - 1 - low) + 1) % 2 = 1 by omega, if_true]
    refine ⟨by omega, ?_⟩
    refine cast (congrArg (Over 1 · _) ?_) (h.nth (i := 2 ^ t - (low + 1)) (by omega)).neg
    rw [tableF, neg_add, add_comm, ← sum_neg_distrib]
    refine congrArg₂ _ ?_ (by simp [sg])
    · exact sum_congr rfl fun v hv => by
        rw [Nat.testBit_two_pow_sub_succ a, ← b v (mem_range.1 hv), decide_eq_true (mem_range.1 hv)]; cases low.testBit v <;> simp [sg]
  · simp only [if_true, Nat.mul_div_cancel_left _ two_pos, show ¬ 2 * low % 2 = 1 by omega, if_false]
    refine ⟨a, ?_⟩
    refine cast (congrArg (Over 1 · _) ?_) (h.nth a)
    rw [tableF, add_comm]
    refine congrArg₂ _ ?_ (by simp [sg])
    · exact sum_congr rfl fun v hv => by rw [b v (mem_range.1 hv)]

/-- As entry_spec, for tables of (x, y) -/
theorem entry_plain {T : ℕ → C.Point} {t : ℕ} {tab} (h : Plain (tableF T (T t) t) (2 ^ t) tab) (k u j : ℕ) :
    digitAt k 0 t u j / 2 < 2 ^ t ∧ IsAff (∑ v ∈ range (t + 1), sg (u.testBit (k * v + j)) • T v) ((ops C).entry tab (digitAt k 0 t u j)).1 ((ops C).entry tab (digitAt k 0 t u j)).2 := by
  obtain ⟨a, o⟩ := entry_spec ((Plain.doubled two_ne).1 h) k u j
  refine ⟨a, (over_one two_ne).1 (cast (congrArg _ ?_) o)⟩
  have lt := h.1 ▸ a
  simp only [Ops.entry, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
  split
  · simp only [Ops.neg, ops, ringOps]; congr 1; ring
  · rfl

/-- Points with signs: point q has the bits of bits q as signs at the places from first q on, count q of them. -/
structure Signs (C : Curve) where
  all : ℕ
  places : ℕ
  point : ℕ → C.Point
  first : ℕ → ℕ
  count : ℕ → ℕ
  bits : ℕ → ℕ

namespace Signs
variable (B : Signs C)
def cell (q j : ℕ) : C.Point := if B.first q ≤ j ∧ j < B.first q + B.count q then sg ((B.bits q).testBit (j - B.first q)) • B.point q else 0
def column (j : ℕ) : C.Point := ∑ q ∈ range B.all, B.cell q j
def factor (q : ℕ) : ℤ := 2 ^ B.first q * (2 * B.bits q - (2 ^ B.count q - 1))

theorem total (h : ∀ q < B.all, B.first q + B.count q ≤ B.places ∧ B.bits q < 2 ^ B.count q) (A : C.Point) :
    climb B.column B.places A = 2 ^ B.places • A + ∑ q ∈ range B.all, B.factor q • B.point q := by
  rw [climb_eq]
  simp only [column, Finset.smul_sum]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun q hq => ?_)
  obtain ⟨le, lt⟩ := h q (mem_range.1 hq)
  obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le le
  rw [e, sum_range_add, sum_range_add, sum_eq_zero fun j hj => by rw [cell, if_neg (by have := mem_range.1 hj; omega), nsmul_zero],
    sum_eq_zero (s := range r) fun j hj => by rw [cell, if_neg (by omega), nsmul_zero], zero_add, add_zero,
    sum_congr rfl fun j hj => by rw [cell, if_pos (by have := mem_range.1 hj; omega), Nat.add_sub_cancel_left, pow_add, mul_smul], ← Finset.smul_sum, sum_smul_col,
    factor, ← Nat.mod_eq_of_lt lt, ← sum_sg, Nat.mod_eq_of_lt lt, mul_smul, ← natCast_zsmul]
  simp [mul_comm]

/-- A point with all places and the bits of k + (2^places − 1 − n)/2 is taken 2k times. -/
theorem factor_long {q k} (f : B.first q = 0) (c : C.n ≤ 2 ^ B.count q) (p : B.count q ≠ 0) (hk : k < C.n) (e : B.bits q = k + (2 ^ B.count q - C.n) / 2) :
    B.bits q < 2 ^ B.count q ∧ (B.factor q : C.S) = 2 * k := by
  have o := n_odd (C := C)
  have ev : 2 ∣ 2 ^ B.count q := dvd_pow_self 2 p
  refine ⟨by omega, ?_⟩
  have : 2 * B.bits q + C.n + 1 = 2 * k + 2 ^ B.count q := by omega
  have := congrArg (Nat.cast : ℕ → C.S) this
  push_cast at this
  rw [ZMod.natCast_self] at this
  rw [factor, f]; push_cast; linear_combination this

/-- STATUS: if the points are taken as often as the weights w ask, the sum from 2G on is G and the weighted defects of the claims [s]G = R + [h]A;
G is point g, and claim i has its key at κ i and its R at ρ i. -/
theorem equation (h : ∀ q < B.all, B.first q + B.count q ≤ B.places ∧ B.bits q < 2 ^ B.count q) {g n : ℕ} (hg : g < B.all) (G0 : B.point g = C.G) {κ ρ : ℕ → ℕ}
    (lt : ∀ i < n, κ i < B.all ∧ ρ i < B.all) (w : ℕ → ℤ) (s t : ℕ → C.S)
    (e : ∀ q < B.all, (B.factor q : C.S) = (if q = g then 1 - 2 * 2 ^ B.places + ∑ i ∈ range n, (w i : C.S) * s i else 0) - ∑ i ∈ range n with κ i = q, (w i : C.S) * t i - ∑ i ∈ range n with ρ i = q, (w i : C.S)) :
    climb B.column B.places (2 • C.G) = C.G + ∑ i ∈ range n, w i • (s i • C.G - t i • B.point (κ i) - B.point (ρ i)) := by
  have fib (φ : ℕ → ℕ) (hφ : ∀ i < n, φ i < B.all) (c : ℕ → C.S) : ∑ i ∈ range n, c i • B.point (φ i) = ∑ q ∈ range B.all, (∑ i ∈ range n with φ i = q, c i) • B.point q := by
    rw [← sum_fiberwise_of_maps_to (t := range B.all) (g := φ) fun i hi => mem_range.2 (hφ i (mem_range.1 hi))]
    exact sum_congr rfl fun q _ => by rw [sum_smul]; exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  rw [B.total h]
  simp only [← C.intCast_smul, smul_sub, smul_smul, sum_sub_distrib, fib κ fun i hi => (lt i hi).1, fib ρ fun i hi => (lt i hi).2, ← sum_smul]
  rw [sum_congr rfl fun q hq => by rw [e q (mem_range.1 hq), sub_smul, sub_smul, ite_smul, show (0 : C.S) • B.point q = 0 from Module.zero_smul _], sum_sub_distrib, sum_sub_distrib, sum_ite_eq', if_pos (mem_range.2 hg), G0, ← Nat.cast_smul_eq_nsmul C.S (2 ^ B.places * 2)]
  push_cast
  module
end Signs

/-- The weight whose negative has the bits of r as signs at l places from a on -/
def weightAt (a l r : ℕ) : ℤ := 2 ^ a * (2 ^ l - (2 * r + 1))

theorem Signs.factor_short (B : Signs C) (q) : B.factor q = -weightAt (B.first q) (B.count q) (B.bits q) := by rw [factor, weightAt]; ring

theorem weightAt_inj (a l : ℕ) : Vartime.InjMod C.n fun r : Fin (2 ^ 128) => some (weightAt a l r) := by
  intro x y _ _ ex ey e
  rw [← Option.some.inj ex, ← Option.some.inj ey] at e
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  have lt : (2 : ℤ) ^ 130 < C.n := by
    have := C.n_lower; have := C.bits_large
    have : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (show 2 ^ 130 < C.n by omega)
  have d : weightAt a l y - weightAt a l x = 2 ^ a * (2 * (x - y)) := by unfold weightAt; ring
  have p : Prime (C.n : ℤ) := Nat.prime_iff_prime_int.1 C.n_prime
  rcases p.dvd_or_dvd (d ▸ e.dvd) with c | c
  · have := Int.le_of_dvd (by decide) (p.dvd_of_dvd_pow c)
    omega
  · have := Int.eq_zero_of_abs_lt_dvd c (by rw [abs_lt]; omega)
    exact Fin.ext (show x = y by omega)

/-- STATUS: if a claim is false, the equation holds for at most one in 2^128 of all strings. -/
theorem weightAt_sound {count : ℕ} {D : Fin count → C.Point} {j} (hj : D j ≠ 0) (a l : Fin count → ℕ) :
    Vartime.share (fun r : Fin count → Fin (2 ^ 128) => ∑ i, weightAt (a i) (l i) (r i) • D i = 0) ≤ 1 / 2 ^ 128 := by
  have := Vartime.batch_sound C.primeExponent hj (W := fun i (r : Fin (2 ^ 128)) => some (weightAt (a i) (l i) r)) (weightAt_inj (a j) (l j))
  rw [Fintype.card_fin] at this
  convert this using 2
  · funext r; exact propext ⟨fun e => ⟨_, fun _ => rfl, e⟩, fun ⟨w, a, e⟩ => by rwa [show w = _ from funext fun i => (Option.some.inj (a i)).symm] at e⟩
  · push_cast; rfl

end NistP.Small
