import NistP.GoSmall.Check.Model
import NistP.SmallBase.Math.Plan
/-! # The combs that comb.go makes -/
namespace NistP.GoSmall
export SmallBase (ops ringOps Fits Ahead Over Holds Fine tableF sg)
open SmallBase

variable {C : Curve}

/-- The lists hold the tables of `P`: entry `e` of table `m` is, at scale `F`, the point with the top tooth positive and the signs of `e`. -/
def Tables (s : Shape) (F : C.F) (P : C.Point) (t : List (List (C.F × C.F))) : Prop :=
  ∀ m < s.count, let k := s.first (m + 1) - s.first m - 1
    Holds F (tableF (fun v => 2 ^ s.tooth (s.first m + v) • P) (2 ^ s.tooth (s.first m + k) • P) k) (2 ^ k) (t.getD m [])

/-- The start 2P at scale `F`, with the square and the cube of `F`. -/
def Starts (F : C.F) (P : C.Point) (h : Ops.Head C.F) : Prop := Over F (2 • P) h.1 ∧ h.2 = (F ^ 2, F ^ 3)

/-- What the sums and the writers ask of a shape. -/
def Suits (C : Curve) (s : Shape) : Prop :=
  Fits C s ∧ Ahead C s ∧ ∀ m < s.count, let t := s.first (m + 1) - s.first m; (Plan.joined t).ok (List.range t) ∧ (Plan.joined t).pieces.length = 1 ∧ (order t).length = 2 ^ (t - 1)

instance (C : Curve) (s : Shape) : Decidable (Fits C s) :=
  decidable_of_iff (1 ≤ s.columns ∧ 2 ≤ s.teeth ∧ (1 ≤ s.count ∧ s.count ≤ s.teeth) ∧ C.n < 2 ^ (s.columns * s.teeth) ∧ s.bound < C.n ∧ s.shift = 0)
    ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, .inl h.2.2.2.2.2⟩, h.2.2.2.1, h.2.2.2.2.2⟩, fun h => ⟨h.columns, h.teeth, h.count, h.places, h.small, h.plain⟩⟩
instance (C : Curve) (s : Shape) : Decidable (Suits C s) := by unfold Suits; infer_instance

/-- Tooth v, and behind the teeth 2P. -/
def prong (s : Shape) (P : C.Point) (v : ℕ) : C.Point := if v < s.teeth then 2 ^ s.tooth v • P else 2 • P

theorem prongs_spec {s : Shape} (h : Fits C s) {P : C.Point} {x y : C.F} (hP : IsAff P x y) :
    let p := (ops C).prongs 3 216 s x y
    p.length = s.teeth + 1 ∧ ∀ v (hv : v < p.length), p[v].2 ≠ 0 ∧ Over p[v].2 (prong s P v) p[v].1 := by
  have H := long hP.ne_zero
  have e : InPlane P ((ops C).entered x (y + y)) := by
    convert InPlane.enter two_ne three_ne hP H using 1
    simp only [Ops.entered, Ops.plane, Ops.enter, Ops.triple, Ops.dbl, ops, ringOps, Plane.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩
  have d := e.double two_ne three_ne H
  obtain ⟨l, k⟩ := InPlane.chain two_ne three_ne s.columns (s.teeth - 1) (d.doubles two_ne three_ne (s.columns - 1) (H.pow 1)) ((H.pow 1).pow _)
  have := h.teeth; have := h.columns
  simp only [Ops.prongs, Ops.states, h.plain, if_true, show (ops C).add y y = y + y from rfl]
  simp only [ops] at *
  refine ⟨by simp [l]; omega, fun v hv => ?_⟩
  rw [List.getElem_map]
  refine InPlane.leave two_ne three_ne ?_
  by_cases c : v < s.teeth
  · rw [prong, Shape.tooth_plain h.plain, if_pos c, List.getElem_append_left (by simp [l]; omega)]
    match v with
    | 0 => simpa using e
    | v + 1 =>
      have := k v (by omega)
      rw [smul_smul, smul_smul, ← pow_add, ← pow_add, show s.columns * v + (s.columns - 1) + 1 = s.columns * (v + 1) by rw [mul_add]; omega] at this
      exact this
  · rw [prong, Shape.tooth_plain h.plain, if_neg c, List.getElem_append_right (by simp [l]; omega)]
    simpa using d

theorem common_at {p : List ((C.F × C.F) × C.F)} (h2 : 2 ≤ p.length) (z : ∀ q ∈ p, q.2 ≠ 0) :
    let r := (ops C).common (p.map (·.1)) (p.map (·.2))
    ∃ F, F ≠ 0 ∧ r.2 = (F ^ 2, F ^ 3) ∧ r.1.length = p.length ∧ ∀ (P : C.Point) i (h : i < p.length), Over p[i].2 P p[i].1 → Over F P ((ops C).nth r.1 i) := by
  obtain ⟨e, k⟩ := cofactors_spec (h := p.map (·.2)) (by simpa)
  have l : ((ops C).common (p.map (·.1)) (p.map (·.2))).1.length = p.length := by simp [Ops.common, ops, ← k.length_eq]
  refine ⟨(p.map (·.2)).prod, fun c => ?_, by simp only [Ops.common, ops, e, show (ringOps C.F).mul = (· * ·) from rfl, Prod.mk.injEq]; constructor <;> ring, l, fun P i hi ⟨x, y, o, e'⟩ => ⟨x, y, o, ?_⟩⟩
  · obtain ⟨q, hq, c⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 c); exact z q hq c
  have := List.Forall₂.get k (i := i) (by simpa) (k.length_eq ▸ by simpa)
  simp only [List.get_eq_getElem, List.getElem_map, e] at this
  rw [Ops.nth, List.getD_eq_getElem _ _ (l ▸ hi)]
  simp only [Ops.common, ops, List.getElem_zipWith, List.getElem_map, e', ← this, show (ringOps C.F).mul = (· * ·) from rfl, Prod.mk.injEq]
  constructor <;> ring

theorem sorted_spec {s : Shape} (h : Suits C s) {P : C.Point} (hP : P ≠ 0) {m} (hm : m < s.count) {F : C.F} (hF : F ≠ 0) {teeth}
    (l : teeth.length = s.first (m + 1) - s.first m) (o : ∀ v < teeth.length, Over F (2 ^ s.tooth (s.first m + v) • P) ((ops C).nth teeth v)) (more) :
    let k := s.first (m + 1) - s.first m - 1
    ∃ D, D ≠ 0 ∧ ((ops C).sorted teeth more).2 = more.map ((ops C).raise · (D ^ 2, D ^ 3)) ∧
      Holds (F * D) (tableF (fun v => 2 ^ s.tooth (s.first m + v) • P) (2 ^ s.tooth (s.first m + k) • P) k) (2 ^ k) ((ops C).sorted teeth more).1 := by
  obtain ⟨ok, one, len⟩ := h.2.2 m hm
  have l1 := h.1.first_lt m
  have l2 := h.1.first_le (m := m + 1) hm
  obtain ⟨k, hk⟩ : ∃ k, s.first (m + 1) - s.first m = k + 1 := ⟨s.first (m + 1) - s.first m - 1, by omega⟩
  simp only [hk, Nat.add_sub_cancel] at l ok one len ⊢
  have M := made_spec two_ne (h.1.spaced hP (lo := s.first m) (t := k + 1) (by omega)) hF List.length_range (Plan.ok.fine ok) (teeth := teeth)
    (List.forall₂_of_length_eq_of_get (by simp [l]) fun v _ hv => by simpa [Ops.nth, hv] using o v hv) more
  have all : ∀ e < 2 ^ k, e ∈ order (k + 1) := by
    simp only [Plan.ok, Bool.and_eq_true, List.all_eq_true, List.length_range, Nat.add_sub_cancel, List.mem_range, List.contains_iff_mem] at ok
    exact ok.2
  simp only [Ops.sorted, l]
  unfold order at all len ⊢
  have n : ((Plan.joined (k + 1)).entries (List.range (k + 1))).length = 1 := by simpa [Plan.entries] using one
  generalize (Plan.joined (k + 1)).entries _ = es at *
  generalize Ops.made _ _ _ _ = r at M
  obtain _ | ⟨⟨D, D0, a, b⟩, rest⟩ := M
  · cases n
  obtain rfl := List.length_eq_zero_iff.1 (Nat.succ.inj n)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.headD_cons] at *
  refine ⟨D, D0, a, by simp [← b.length_eq, len], fun e he => ?_⟩
  have he : e < 2 ^ k := by simpa [← b.length_eq, len] using he
  have i := List.idxOf_lt_length_of_mem (all e he)
  have := b.get i (b.length_eq ▸ i)
  simpa [Ops.nth, b.length_eq ▸ i] using this

theorem nth_map (l : List (C.F × C.F)) (g) {i} (h : i < l.length) : (ops C).nth (l.map g) i = g ((ops C).nth l i) := by simp [Ops.nth, h]

/-- STATUS: for a shape with `Suits`, `newComb` makes the start and the tables of a point of the curve, at the random scale if there is one. -/
theorem kept_spec {s : Shape} (h : Suits C s) {P : C.Point} {x y : C.F} (hP : IsAff P x y) {a : Option C.F} (ha : a ≠ some 0) :
    let r := (ops C).kept (·⁻¹) 3 216 s x y a
    Starts (a.getD 1) P r.1 ∧ Tables s (a.getD 1) P r.2 ∧ r.2.length = s.count := by
  obtain ⟨l, p⟩ := prongs_spec h.1 hP
  obtain ⟨F, F0, z, n, o⟩ := common_at (p := (ops C).prongs 3 216 s x y) (by have := h.1.teeth; omega) fun q hq => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq; exact (p i hi).1
  have w : (ops C).powers a = (a.getD 1 ^ 2, a.getD 1 ^ 3) := by cases a <;> simp [Ops.powers, ops, ringOps, pow_succ, mul_assoc]
  simp only [Ops.kept, Ops.together, w]
  generalize (ops C).common _ _ = t at z n o ⊢
  have aff (v) (hv : v ≤ s.teeth) : Over 1 (prong s P v) ((ops C).nth ((ops C).affine t t.2.2⁻¹) v) := by
    rw [Ops.affine, nth_map _ _ (by omega), z]; exact (o _ v (by omega) (p v _).2).affine F0
  have n' : ((ops C).affine t t.2.2⁻¹).length = s.teeth + 1 := by simp [Ops.affine, n, l]
  generalize (ops C).affine t _ = u at aff n'
  refine ⟨⟨by simpa [prong] using (aff _ le_rfl).raise (D := a.getD 1), rfl⟩, fun m hm => ?_, by simp⟩
  have l1 := h.1.first_lt m
  have l2 := h.1.first_le (m := m + 1) hm
  obtain ⟨D, D0, e, H⟩ := sorted_spec h hP.ne_zero hm one_ne_zero (teeth := (u.take (s.first (m + 1))).drop (s.first m)) (by simp; omega) (fun v hv => by
    have hv : s.first m + v < s.first (m + 1) := by simp at hv; omega
    have := aff (s.first m + v) (by omega)
    rw [prong, if_pos (by omega)] at this
    simpa [Ops.nth, List.getElem?_take, hv] using this) [((ops C).one, (ops C).one)]
  rw [one_mul] at H
  have H' := H.affine D0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.getD_some, Ops.tabled, e,
    show (ops C).nth (List.map (fun x => (ops C).raise x (D ^ 2, D ^ 3)) [((ops C).one, (ops C).one)]) 0 = (D ^ 2, D ^ 3) by simp [Ops.nth, Ops.raise, ops, ringOps]]
  exact ⟨by simpa using H'.1, fun i hi => by simpa using (H'.2 i (by simpa using hi)).raise (D := a.getD 1)⟩

/-- STATUS: for a shape with `Suits` and one table, `seen` makes the start and the table at some nonzero scale. -/
theorem seen_spec {s : Shape} (h : Suits C s) (one : s.count = 1) {P : C.Point} {x y : C.F} (hP : IsAff P x y) {a : C.F} (ha : a ≠ 0) :
    let r := (ops C).seen 3 216 s x y a
    ∃ E, E ≠ 0 ∧ Starts E P r.1 ∧ Tables s E P [r.2] := by
  obtain ⟨l, p⟩ := prongs_spec h.1 hP
  obtain ⟨F, F0, z, n, o⟩ := common_at (p := (ops C).prongs 3 216 s x y ++ [((0, 0), a)]) (by simp; omega) fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq; exact (p i hi).1
    · rwa [List.mem_singleton.1 hq]
  simp only [Ops.seen, show (ops C).zero = 0 from rfl]
  generalize (ops C).common _ _ = t at z n o ⊢
  rw [List.length_append, l, List.length_singleton] at n
  have at' (v) (hv : v ≤ s.teeth) : Over F (prong s P v) ((ops C).nth t.1 v) := o _ v (by simp; omega) (by rw [List.getElem_append_left (by omega)]; exact (p v _).2)
  have f0 : s.first 0 = 0 := Shape.first_zero
  have f1 : s.first (0 + 1) = s.teeth := by simp [Shape.first, one]
  obtain ⟨D, D0, e, H⟩ := sorted_spec h hP.ne_zero (m := 0) (by omega) F0 (teeth := t.1.take s.teeth) (by rw [List.length_take]; omega) (fun v hv => by
    have hv : v < s.teeth := by simp at hv; omega
    have := at' v hv.le
    rw [prong, if_pos hv] at this
    simpa [Ops.nth, List.getElem?_take, hv, f0] using this) [(ops C).nth t.1 s.teeth, t.2]
  refine ⟨F * D, mul_ne_zero F0 D0, ⟨?_, ?_⟩, fun m hm => ?_⟩
  · rw [e]; simpa [Ops.nth, prong] using (at' _ le_rfl).raise (D := D)
  · rw [e]; simp [z, Ops.nth, Ops.raise, ops, ringOps, mul_pow]
  · obtain rfl : m = 0 := by omega
    exact H

end NistP.GoSmall
