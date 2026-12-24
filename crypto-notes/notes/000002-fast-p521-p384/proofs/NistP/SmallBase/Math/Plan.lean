import NistP.SmallBase.Math.Rows
import NistP.SmallBase.Math.Six
import NistP.SmallBase.Math.Signed
/-! # The writers of combs -/
namespace NistP.SmallBase
variable {C : Curve} {s : Shape}

/-- σ, η, t and H hold P in the slope plane, with η six times as large. -/
def Entered (P : C.Point) (σ η t H : C.F) : Prop := InPlane P ((ops C).plane σ (η / 6) t H)

/-- Entry e of table m; behind the tables, the start. -/
def entryOf (s : Shape) (P : C.Point) (x : ℕ × ℕ) : C.Point :=
  let k := s.first (x.1 + 1) - s.first x.1 - 1
  if x.1 = s.count then 2 • P else tableF (fun v => 2 ^ s.tooth (s.first x.1 + v) • P) (2 ^ s.tooth (s.first x.1 + k) • P) k x.2

/-- What the writer asks of a shape: plans that make all entries; for a point seen once, one table of six teeth. -/
def Writable (s : Shape) (once : Bool) : Prop :=
  if once then s.count = 1 ∧ s.teeth = 6 else ∀ m < s.count, let t := s.first (m + 1) - s.first m; 2 ≤ t ∧ (∀ P ∈ Plan.kept t, P.fine (List.range t)) ∧ ∀ e < 2 ^ (t - 1), e ∈ Plan.keptPlaces t
instance (s once) : Decidable (Writable s once) := by unfold Writable; infer_instance

theorem Room.entry (h : Room C s) {P : C.Point} (hP : P ≠ 0) {m} (hm : m < s.count) (e : ℕ) : entryOf s P (m, e) ≠ 0 := by
  have l1 := h.first_lt m
  have l2 := h.first_le (m := m + 1) hm
  obtain ⟨k, hk⟩ : ∃ k, s.first (m + 1) - s.first m - 1 = k := ⟨_, rfl⟩
  rw [entryOf, if_neg hm.ne, hk, show tableF _ _ k e = s.point P (tableF (fun w => Pi.single (s.first m + w) 1) (Pi.single (s.first m + k) 1) k e) by
    rw [map_tableF, s.point_single P (by omega), tableF, tableF]
    exact congrArg _ (Finset.sum_congr rfl fun w hw => by rw [s.point_single P (by simp at hw; omega)])]
  refine h.unit hP (fun w => ?_) (v := s.first m + k) (by omega) (by simp [tableF_single _ _ _ _ _ le_rfl])
  rw [tableF_single _ _ _ _ _ le_rfl]
  split_ifs <;> simp [abs_sg]

theorem entry6_off (x y : C.F) : ((ops C).entry6 x (y + y)).2 = 4 * (y ^ 2 - (x ^ 3 + -3 * x)) := by
  simp only [Ops.entry6, Ops.dbl, ops, ringOps]; ring

theorem long {P : C.Point} (hP : P ≠ 0) : Long P := fun i e => by
  rw [C.zsmul_eq_zero_iff hP, show (3 * 2 ^ i : ℤ) = (3 * 2 ^ i : ℕ) by push_cast; rfl, Int.natCast_dvd_natCast, C.n_prime.dvd_mul] at e
  have := C.three_lt_n
  rcases e with e | e
  · have := Nat.le_of_dvd (by decide) e; omega
  · have := Nat.le_of_dvd (by decide) (C.n_prime.dvd_of_dvd_pow e); omega

/-- STATUS: `entry6`, the model of plane_enter, takes an affine point into the slope plane. -/
theorem entry6_spec {P : C.Point} {x y : C.F} (h : IsAff P x y) : ∃ σ η t H, ((ops C).entry6 x (y + y)).1 = [σ, η, t, H] ∧ Entered P σ η t H := by
  refine ⟨_, _, _, _, rfl, ?_⟩
  have h6 : (6 : C.F) ≠ 0 := by rw [show (6 : C.F) = 2 * 3 by norm_num]; exact mul_ne_zero two_ne three_ne
  unfold Entered
  convert InPlane.enter two_ne three_ne h (long h.ne_zero) using 1
  simp only [Ops.plane, Ops.enter, Ops.triple, Ops.dbl, ops, ringOps, Plane.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by field_simp; ring⟩

/-- STATUS: for a shape that fits the curve, signed sums of different teeth are neither equal nor opposite. -/
theorem Room.spaced (h : Room C s) {P : C.Point} (hP : P ≠ 0) {lo t : ℕ} (ht : lo + t ≤ s.teeth) : Spaced (fun v => 2 ^ s.tooth (lo + v) • P) t := by
  let A (x : Signed) (w : ℕ) : ℤ := if lo ≤ w ∧ w < lo + t then x.coef (w - lo) else 0
  have e (x : Signed) : x.val (fun v => 2 ^ s.tooth (lo + v) • P) t = s.point P (A x) := by
    have : A x = ∑ w ∈ Finset.range t, x.coef w • Pi.single (lo + w) 1 := by
      funext u
      simp only [A, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split <;> rename_i c
      · rw [Finset.sum_eq_single_of_mem (u - lo) (by simp; omega) fun w _ _ => if_neg (by omega), if_pos (by omega)]
      · exact (Finset.sum_eq_zero fun w hw => if_neg (by simp at hw; omega)).symm
    rw [this, map_sum, Signed.val]
    exact Finset.sum_congr rfl fun w hw => by rw [map_zsmul, s.point_single P (by simp at hw; omega)]
  rintro x y ⟨-, v, hv, on⟩ d
  rw [e, e]
  refine h.fine hP (fun w => ?_) (v := lo + v) (by omega) (by simpa [A, hv, Signed.coef, on, ← abs_ne_zero, abs_sg])
  have := Signed.disjoint d (w - lo)
  simp only [A, Signed.coef]
  split_ifs <;> simp_all [abs_sg]

theorem Over.affine {F : C.F} (hF : F ≠ 0) {P : C.Point} {q} (h : Over F P q) : Over 1 P ((ops C).raise q (F ^ 2 * (F ^ 3)⁻¹ * (F ^ 2 * (F ^ 3)⁻¹), (F ^ 3)⁻¹)) := by
  obtain ⟨x, y, i, rfl⟩ := h
  exact ⟨x, y, i, by simp only [Ops.raise, ops, ringOps, Prod.mk.injEq]; constructor <;> field_simp⟩

/-- common3 on points that exit3 left, and others whose Z is not zero. -/
theorem common3_over {f : List C.Point} {ps rest : List ((C.F × C.F) × C.F)} (h : List.Forall₂ Left f ps) (z : ∀ q ∈ rest, q.2 ≠ 0) (hn : 2 ≤ (ps ++ rest).length) :
    ∃ F, F ≠ 0 ∧ ((ops C).common3 (ps ++ rest)).2 = (F ^ 2, F ^ 3) ∧ List.Forall₂ (Over F) f (((ops C).common3 (ps ++ rest)).1.take f.length) := by
  obtain ⟨e, l, k⟩ := common3_spec (K := C.F) (a := -3) (b := C.b) three_ne hn
  refine ⟨_, fun c => ?_, e, List.forall₂_of_length_eq_of_get (by simp [ops, l, h.length_eq]) fun i hi hi' => ?_⟩
  · obtain ⟨q, hq, c⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 c)
    rcases List.mem_append.1 hq with m | m
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      exact (h.get (h.length_eq ▸ hi) hi).1 c
    · exact z q m c
  · have lt : i < ps.length := h.length_eq ▸ hi
    have := k f[i] i (by simp; omega) (by rw [List.getElem_append_left lt]; exact h.get hi lt)
    rw [Ops.nth, List.getD_eq_getElem _ _ (by rw [l]; simp; omega)] at this
    simpa using this

theorem flat {α β γ : Type} {r : β → γ → Prop} {f : α → List β} {g : α → List γ} : ∀ {l : List α}, (∀ a ∈ l, List.Forall₂ r (f a) (g a)) → List.Forall₂ r (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | a :: _, h => List.rel_append (h a (by simp)) (flat fun b hb => h b (by simp [hb]))

/-- STATUS: the writer of a comb that is kept gives the start and all entries, affine. -/
theorem keptComb_spec (h : Room C s) (w : Writable s false) {P : C.Point} (hP : P ≠ 0) {σ η t H} (e : Entered P σ η t H) :
    List.Forall₂ (fun a q => Over 1 (entryOf s P a) q) s.places (((ops C).keptComb s ((ops C).plane σ η t H)).flatMap fun c => (ops C).affine c c.2.2⁻¹) := by
  obtain ⟨two, len, st⟩ := states_spec two_ne three_ne (s := s) h.columns (by have := h.teeth; omega) (p := (ops C).plane σ η t H) e (long hP)
  rw [Shape.places, Ops.keptComb, List.flatMap_assoc]
  refine flat fun m hm => ?_
  have hm := List.mem_range.1 hm
  have ok := w m hm
  have l1 := h.first_lt m
  have l2 := h.first_le (m := m + 1) hm
  generalize (ops C).states s _ = u at two len st ⊢
  obtain ⟨k, hk⟩ : ∃ k, s.first (m + 1) - s.first m = k + 1 := ⟨s.first (m + 1) - s.first m - 1, by omega⟩
  have lt : ((u.2.take (s.first (m + 1))).drop (s.first m)).length = k + 1 := by simp [len]; omega
  simp only [hk, lt] at ok ⊢
  obtain ⟨F, F0, z, o⟩ := common3_over (f := (List.range (k + 1)).map (fun v => 2 ^ s.tooth (s.first m + v) • P) ++ if m = 0 ∧ s.join = 0 then [2 • P] else [])
    (ps := ((u.2.take (s.first (m + 1))).drop (s.first m) ++ if m = 0 ∧ s.join = 0 then [u.1] else []).map (ops C).exit3) (rest := []) (by
      rw [List.map_append]
      refine List.rel_append (List.forall₂_of_length_eq_of_get (by simp only [List.length_map, lt, List.length_range]) fun v _ hv => ?_) (by split; exacts [.cons two .nil, .nil])
      simpa using st (s.first m + v) (by simp only [List.length_map, lt] at hv; omega)) nofun (by
      simp only [List.length_append, List.length_map, lt]; omega)
  have all : ((ops C).common3 (((u.2.take (s.first (m + 1))).drop (s.first m) ++ if m = 0 ∧ s.join = 0 then [u.1] else []).map (ops C).exit3)).1.length ≤ k + 1 + if m = 0 ∧ s.join = 0 then 1 else 0 := by
    simp only [Ops.common3, List.length_zipWith, List.length_map, List.length_append, lt]; split <;> simp
  rw [List.append_nil] at z o
  generalize (ops C).common3 _ = c at z o all ⊢
  rw [List.take_of_length_le (by split <;> simp_all)] at o
  have o1 := List.forall₂_take (k + 1) o
  have o2 := List.forall₂_drop (k + 1) o
  rw [List.take_left' (by simp), List.forall₂_map_left_iff] at o1
  rw [List.drop_left' (by simp)] at o2
  rw [List.flatMap_append]
  refine List.rel_append ?_ ?_
  · rw [Plan.keptPlaces, List.map_flatMap, List.flatMap_assoc]
    refine flat fun Q hQ => ?_
    have := made_spec two_ne (h.spaced hP (lo := s.first m) (by omega)) F0 List.length_range (ok.2.1 Q hQ) o1 [c.2]
    rw [List.flatMap_map, List.map_flatten]
    refine List.rel_flatten (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (this.imp fun es x ⟨D, D0, a, b⟩ => ?_)))
    have zz : (ops C).nth x.2 0 = ((F * D) ^ 2, (F * D) ^ 3) := by simp [a, z, Ops.nth, Ops.raise, ringOps, mul_pow]
    simp only [Ops.affine, zz, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine b.imp fun e q o => ?_
    rw [entryOf, if_neg hm.ne]
    simp only [hk, Nat.add_sub_cancel]
    exact o.affine (mul_ne_zero F0 D0)
  · split <;> rename_i c0
    · rw [if_pos c0] at o2
      generalize c.1.drop _ = d at o2
      obtain _ | ⟨a, ⟨⟩⟩ := o2
      simpa [Ops.affine, z, entryOf, ops, ringOps] using a.affine F0
    · exact .nil

/-- STATUS: the writer for a point seen once gives all entries and the start at one scale Z ≠ 0. -/
theorem onceComb_spec (h : Fits C s) (w : Writable s true) {P : C.Point} (hP : P ≠ 0) {σ η t H} (e : Entered P σ η t H) {f : C.F} (hf : f ≠ 0) :
    let r := (ops C).onceComb s ((ops C).plane σ η t H) f
    ∃ Z, Z ≠ 0 ∧ List.Forall₂ (fun e q => Over Z (entryOf s P (0, e)) q) sixPlaces r.1 ∧ Over Z (2 • P) r.2.1 ∧ r.2.2 = (Z ^ 2, Z ^ 3) := by
  obtain ⟨two, len, st⟩ := states_spec two_ne three_ne (s := s) h.columns (by have := h.teeth; omega) (p := (ops C).plane σ η t H) e (long hP)
  obtain ⟨w1, w6⟩ : s.count = 1 ∧ s.teeth = 6 := w
  simp only [Ops.onceComb]
  generalize (ringOps C.F).states s _ = u at two len st ⊢
  obtain ⟨F, F0, z, o⟩ := common3_over (f := sixOrder.map (fun v => 2 ^ s.tooth (0 + v) • P) ++ [2 • P])
    (ps := (sixOrder.map (u.2.getD · ((ops C).plane σ η t H)) ++ [u.1]).map (ops C).exit3) (rest := [((0, 0), f)]) (by
      rw [List.map_append, List.map_map]
      refine List.rel_append ?_ (.cons two .nil)
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro v hv
      have : v < u.2.length := by rw [len, w6]; revert v; decide
      simpa [this] using st v this) (by simpa) (by simp [sixOrder])
  simp only [show (ringOps C.F).zero = 0 from rfl]
  generalize (ringOps C.F).common3 _ = c at z o ⊢
  have o6 := List.forall₂_take 6 o
  have o7 : Over F (2 • P) ((ops C).nth c.1 6) := by
    have l := o.length_eq
    simp only [sixOrder, List.length_take, List.length_append, List.length_map, List.length_cons, List.length_nil] at l
    have := o.get (i := 6) (by simp [sixOrder]) (by simp [sixOrder]; omega)
    rw [Ops.nth, List.getD_eq_getElem _ _ (by omega)]
    simpa [sixOrder] using this
  rw [List.take_left' (by rfl), List.take_take, List.forall₂_map_left_iff] at o6
  have m : List.Forall₂ _ _ ((ops C).made Plan.six (c.1.take 6) [(ops C).nth c.1 6, c.2]) := made_spec two_ne (k := 5) (h.spaced hP (lo := 0) (by omega)) F0 (P := Plan.six) (order := sixOrder) rfl (by decide) o6 [(ops C).nth c.1 6, c.2]
  have six : Plan.six.entries sixOrder = [sixPlaces] := by decide
  rw [six] at m
  generalize (ops C).made Plan.six _ _ = r at m ⊢
  obtain _ | ⟨⟨D, D0, a, b⟩, ⟨⟩⟩ := m
  refine ⟨F * D, mul_ne_zero F0 D0, b.imp fun e q o => ?_, ?_, ?_⟩
  · simpa [entryOf, Shape.first, w1, w6] using o
  · simpa [a, Ops.nth] using o7.raise
  · simp [a, z, Ops.nth, Ops.raise, ringOps, mul_pow]

end NistP.SmallBase
