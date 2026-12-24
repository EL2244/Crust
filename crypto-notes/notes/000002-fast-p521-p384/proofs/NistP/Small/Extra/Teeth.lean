import NistP.Small.Verify
import NistP.Small.Comb
import NistP.Small.Check.ExtraHalves
/-! # Combs whose teeth are any six points -/
namespace NistP.Small
open Finset NistP.SmallBase
variable {C : Curve}

/-- The columns of the comb of a point seen once, in the calls of public.h -/
def Consts.across (K : Consts) : ℕ := (K.bits + 5) / 6

/-- The sum that c columns give for the teeth T, with the bits of u as signs -/
def spanned (T : ℕ → C.Point) (c u : ℕ) : C.Point := ∑ j ∈ range c, 2 ^ j • ∑ v ∈ range 6, sg (u.testBit (c * v + j)) • T v

/-- The teeth that `bases` takes from count points: each has its share of the six. -/
def toothOf (B : ℕ → C.Point) (count c v : ℕ) : C.Point := 2 ^ (c * (v % (6 / count))) • B (v / (6 / count))

/-- The inputs 100 and 101 are a table, 26 and 27 a start, 24 and 25 the square and cube of their scale; unless that is zero, they are those of the teeth T and the start A. -/
def HasTeeth (ι : ℕ → List ℕ) (T : ℕ → C.Point) (A : C.Point) : Prop :=
  ∃ (F : C.F) (t : List (C.F × C.F)) (q : C.F × C.F), t.length = 32 ∧ Describes 1 ι [t] ∧ Paired ι 24 (F ^ 2, F ^ 3) ∧ Paired ι 26 q ∧
    (F ≠ 0 → Holds F (tableF T (T 5) 5) 32 t ∧ Over F A q)

/-- (X, N) over E is the point A, unless E is zero: what HALVES_SUM leaves. -/
def Arrived (A : C.Point) (E : C.F) (r : C.F × C.F) : Prop := E ≠ 0 → Over E A r

section
variable {K : Type} [Field K] [DecidableEq K] {a b : K} {T : ℕ → Pt a b} {t : ℕ} (h2 : (2 : K) ≠ 0)
include h2

/-- A level on any teeth: it rescales what is carried, and is right unless its factor is zero. -/
theorem adds_any {pool : List Signed} (l : List (K × K)) {ps} (ap : Signed.apart pool ps) (more) :
    let r := (ringOps K).adds true ((ringOps K).picked l ps) more
    r.1.length = 2 * ps.length ∧ r.2.1 = more.map ((ringOps K).raise · (r.2.2 ^ 2, r.2.2 ^ 3)) ∧
      ∀ F, F ≠ 0 → r.2.2 ≠ 0 → Pool F T t pool l → Pool (F * r.2.2) T t (Signed.both pool ps) r.1 := by
  simp only [Signed.apart, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at ap
  obtain ⟨e, len, H⟩ := adds_spec (a := a) (b := b) h2 true (ps := (ringOps K).picked l ps) (by simpa [Ops.picked] using ap.1) more
  have n : ((ringOps K).picked l ps).length = ps.length := by simp [Ops.picked]
  have m (i) (hi : i < ps.length) := ap.2 _ (List.getElem_mem hi)
  rw [n] at len H
  refine ⟨len, e, fun F hF D h => ?_⟩
  obtain ⟨-, k2⟩ := H F (fun i => (pool.getD (ps.getD i (0, 0)).1 (0, 0)).val T t) (fun i => (pool.getD (ps.getD i (0, 0)).2 (0, 0)).val T t) hF
    ⟨by simp [n], fun i hi => by have hi : i < ps.length := by simpa [n] using hi
                                 simpa [Ops.picked, hi] using (h.nth (m i hi).1.1).2⟩
    ⟨by simp [n], fun i hi => by have hi : i < ps.length := by simpa [n] using hi
                                 simpa [Ops.picked, hi] using (h.nth (m i hi).1.2).2⟩
  refine List.forall₂_of_length_eq_of_get (by simp [len, Signed.both, two_mul]) fun i hi hi' => ?_
  have o := (k2 D).2 i hi'
  have s (i) (hi : i < ps.length) := Signed.both_spec T (m i hi).2 (h.nth (m i hi).1.1).1 (h.nth (m i hi).1.2).1
  simp only [Signed.both, List.get_eq_getElem, List.getElem_append, List.length_map, List.getElem_map, List.length_append] at hi o ⊢
  split <;> rename_i c
  · rw [if_pos c, List.getD_eq_getElem ps _ c, ← (s i c).1.2] at o; exact ⟨(s i c).1.1, o⟩
  · have c' : i - ps.length < ps.length := by omega
    rw [if_neg c, List.getD_eq_getElem ps _ c', ← (s _ c').2.2] at o; exact ⟨(s _ c').2.1, o⟩

theorem levels_any : ∀ (L : List Level) {pool} (l : List (K × K)), Signed.sound pool L → ∀ more,
    ∃ D, (L.foldl (ringOps K).next (l, more)).2 = more.map ((ringOps K).raise · (D ^ 2, D ^ 3)) ∧
      ∀ F, F ≠ 0 → D ≠ 0 → Pool F T t pool l → Pool (F * D) T t (L.foldl Signed.next pool) (L.foldl (ringOps K).next (l, more)).1
  | [], _, _, _, _ => ⟨1, by simp [Ops.raise, ringOps], fun _ _ _ h => by simpa using h⟩
  | x :: L, pool, l, s, more => by
    simp only [Signed.sound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s
    obtain ⟨-, e, p⟩ := adds_any (T := T) (t := t) h2 l s.1.1 (x.pass.map ((ringOps K).nth l) ++ more)
    simp only [List.foldl_cons, Ops.next, e, List.map_append]
    generalize (ringOps K).adds _ _ _ = r at p
    rw [List.take_left' (by simp), List.drop_left' (by simp)]
    obtain ⟨E, e', q⟩ := levels_any L (pool := Signed.next pool x) (r.1 ++ (x.pass.map ((ringOps K).nth l)).map ((ringOps K).raise · (r.2.2 ^ 2, r.2.2 ^ 3))) s.2 (more.map ((ringOps K).raise · (r.2.2 ^ 2, r.2.2 ^ 3)))
    refine ⟨r.2.2 * E, by rw [e', List.map_map]; exact List.map_congr_left fun q _ => raise_raise .., fun F hF z h => mul_assoc F .. ▸ q _ (mul_ne_zero hF (left_ne_zero_of_mul z)) (right_ne_zero_of_mul z)
      (List.rel_append (p F hF (left_ne_zero_of_mul z) h) ?_)⟩
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun i hi => (h.nth (s.1.2 i hi)).imp_right (·.raise)

/-- once_table on any six teeth -/
theorem six_any (teeth more : List (K × K)) : let r := ((ringOps K).made Plan.six teeth more).headD ([], [])
    ∃ D, r.1.length = 32 ∧ r.2 = more.map ((ringOps K).raise · (D ^ 2, D ^ 3)) ∧ ∀ F, F ≠ 0 → D ≠ 0 → List.Forall₂ (fun v q => Over F (T v) q) sixOrder teeth →
      List.Forall₂ (fun e q => Over (F * D) (tableF T (T 5) 5 e) q) sixPlaces r.1 := by
  obtain ⟨D, e, q⟩ := levels_any (T := T) (t := 6) h2 Plan.six.levels (pool := Signed.teeth sixOrder) teeth (by decide) more
  obtain ⟨l, e', r⟩ := adds_any (T := T) (t := 6) h2 (pool := Plan.six.levels.foldl Signed.next (Signed.teeth sixOrder)) (Plan.six.levels.foldl (ringOps K).next (teeth, more)).1
    (ps := cross [1, 3, 5, 7] [0, 2, 4, 6]) (by decide) (more.map ((ringOps K).raise · (D ^ 2, D ^ 3)))
  rw [← e] at l e' r
  refine ⟨D * _, l, e'.trans (by rw [e, List.map_map]; exact List.map_congr_left fun q _ => raise_raise ..), fun F hF z h => ?_⟩
  have p : Pool F T 6 (Signed.teeth sixOrder) teeth := by
    rw [Pool, Signed.teeth, List.forall₂_map_left_iff]
    refine (List.forall₂_and_left (p := (· < 6)) _ _).2 ⟨by decide, h⟩ |>.imp fun v q ⟨hv, o⟩ => ⟨⟨fun _ => id, v, hv, by simp⟩, ?_⟩
    rwa [Signed.val, Finset.sum_eq_single_of_mem v (Finset.mem_range.2 hv) fun w _ c => by simp [Signed.coef, c.symm], show Signed.coef (2 ^ v, 2 ^ v) v = 1 by simp [Signed.coef, sg], one_smul]
  have k := r _ (mul_ne_zero hF (left_ne_zero_of_mul z)) (right_ne_zero_of_mul z) (q F hF (left_ne_zero_of_mul z) p)
  rw [show sixPlaces = (Signed.both (Plan.six.levels.foldl Signed.next (Signed.teeth sixOrder)) (cross [1, 3, 5, 7] [0, 2, 4, 6])).map (·.2 - 2 ^ 5) by decide, List.forall₂_map_left_iff]
  exact ((List.forall₂_and_left (p := fun x : Signed => x.1 = 2 ^ (5 + 1) - 1 ∧ x.2.testBit 5) _ _).2 ⟨by decide, k⟩).imp fun x q ⟨c, o⟩ => by rw [← Signed.val_full T c.1 c.2, ← mul_assoc]; exact o.2
end

/-- once_from: the table of six teeth and the start, from their states, over a scale Z that may be zero -/
theorem from_spec {T : ℕ → C.Point} {A : C.Point} {ps : List (Plane C.F)} (h : List.Forall₂ (fun P p => InPlane P p.sixth) (sixOrder.map T ++ [A]) ps) {f : C.F} (hf : f ≠ 0) :
    let r := (ops C).onceFrom ps f
    ∃ Z, r.1.length = 32 ∧ r.2.2 = (Z ^ 2, Z ^ 3) ∧ (Z ≠ 0 → List.Forall₂ (fun e q => Over Z (tableF T (T 5) 5 e) q) sixPlaces r.1 ∧ Over Z A r.2.1) := by
  obtain ⟨F, F0, z, o⟩ := common3_over (f := sixOrder.map T ++ [A]) (ps := ps.map (ops C).exit3) (rest := [((0, 0), f)])
    (List.forall₂_map_right_iff.2 (h.imp fun _ _ i => exit3_spec two_ne three_ne i)) (by simpa) (by simp [← h.length_eq, sixOrder])
  simp only [Ops.onceFrom, show (ringOps C.F).zero = 0 from rfl]
  generalize (ringOps C.F).common3 _ = c at z o ⊢
  have o6 := List.forall₂_take 6 o
  have o7 : Over F A ((ops C).nth c.1 6) := by
    have l := o.length_eq
    simp only [sixOrder, List.length_take, List.length_append, List.length_map, List.length_cons, List.length_nil] at l
    have := o.get (i := 6) (by simp [sixOrder]) (by simp [sixOrder]; omega)
    rw [Ops.nth, List.getD_eq_getElem _ _ (by omega)]
    simpa [sixOrder] using this
  rw [List.take_left' (by rfl), List.take_take, List.forall₂_map_left_iff] at o6
  obtain ⟨D, l, a, b⟩ := six_any (T := T) two_ne (c.1.take 6) [(ops C).nth c.1 6, c.2]
  generalize List.headD _ _ = r at l a b ⊢
  refine ⟨F * D, l, by simp [a, z, Ops.nth, Ops.raise, ringOps, mul_pow], fun n => ⟨b F F0 (right_ne_zero_of_mul n) o6, ?_⟩⟩
  simpa [a, Ops.nth] using o7.raise

/-- The shape of these combs -/
def wide (c : ℕ) : Shape := ⟨c, 6, 1, 0, 0⟩

theorem mark_teeth (T : ℕ → C.Point) (c u j : ℕ) : (wide c).mark u 0 j / 2 < 32 ∧
    (if (wide c).mark u 0 j % 2 = 1 then -1 else 1 : ℤ) • tableF T (T 5) 5 ((wide c).mark u 0 j / 2) = ∑ v ∈ range 6, sg (u.testBit (c * v + j)) • T v := by
  obtain ⟨a, b⟩ := (wide c).mark_spec u 0 j (by simp [wide, Shape.first]) (t := 5) (by simp [wide, Shape.first])
  refine ⟨a, ?_⟩
  let φ : (ℕ → ℤ) →+ C.Point := { toFun a := ∑ v ∈ range 6, a v • T v, map_zero' := by simp, map_add' := fun x y => by simp only [Pi.add_apply, add_zsmul, sum_add_distrib] }
  have s (v) (hv : v < 6) : φ (Pi.single v 1) = T v := by
    show ∑ w ∈ range 6, (Pi.single v 1 : ℕ → ℤ) w • T w = _
    rw [sum_eq_single v] <;> simp +contextual [Pi.single_apply, hv]
  have := congrArg φ b
  rw [map_zsmul, map_tableF] at this
  simp only [wide, Shape.first, zero_mul, Nat.zero_div, zero_add] at this ⊢
  rw [s 5 (by decide), tableF, sum_congr rfl fun v hv => by rw [s v (by have := mem_range.1 hv; omega)]] at this
  exact this.trans (show ∑ v ∈ range 6, _ • T v = _ from sum_congr rfl fun v hv => by simp [Shape.seg, mem_range.1 hv])

/-- STATUS: the sum of the columns of a comb of P and of a table of any six teeth, unless its scale is zero. -/
theorem halves_spec {s : Shape} (h : Fits C s) (a : Ahead C s) (two : 2 ≤ s.count) {c} (lt : s.columns < c) {P : C.Point} {t} (ht : Scaled 1 s P t) {k : ℕ} (hk : k < C.n)
    (F : C.F) (t' : List (C.F × C.F)) (q) (u : ℕ) :
    ∃ E r, (ops C).bothSum s.columns ((ops C).rows s 1 t t (k + 2 ^ s.columns + s.ahead C.n) (k + 2 ^ s.columns + s.ahead C.n)) q (F ^ 2, F ^ 3)
        ((List.range c).map fun j => (ops C).entry t' ((wide c).mark u 0 j)) = (r, E ^ 2, E ^ 3) ∧
      ∀ T A, (F ≠ 0 → Holds F (tableF T (T 5) 5) 32 t' ∧ Over F A q) → Arrived ((2 * k : C.S) • P + (2 ^ c • A + spanned T c u)) E r := by
  have H := rows_holds h ht ht 1 (k + 2 ^ s.columns + s.ahead C.n) (k + 2 ^ s.columns + s.ahead C.n)
  obtain ⟨D, r, e, g⟩ := bothSum_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne a.1 (n := 1 * s.count) (by omega) H.1
    (ks := (List.range c).map fun j => (ops C).entry t' ((wide c).mark u 0 j)) (by simpa) q F
  refine ⟨F * D, r, e, fun T A i z => ?_⟩
  obtain ⟨i, o⟩ := i (left_ne_zero_of_mul z)
  have := (g _ (fun j => ∑ v ∈ range 6, sg (u.testBit (c * v + j)) • T v) _ (left_ne_zero_of_mul z) H ⟨rfl, fun j hj => ?_⟩ o).2 (right_ne_zero_of_mul z)
  · rwa [List.length_map, List.length_range, climb_eq, sum_congr rfl fun j hj => congrArg _ (s.column (mem_range.1 hj)).1, sum_smul_col P, (h.all a hk).1, smul_two_sub, add_comm] at this
  obtain ⟨m, n⟩ := mark_teeth T c u j
  have w := i.nth m
  simp only [List.getElem_map, List.getElem_range, Ops.entry, ← n]
  split
  · rw [neg_one_zsmul]; exact w.neg
  · rw [one_zsmul]; exact w

end NistP.Small
