import NistP.SmallBase.Math.Tabled
/-! # The writers of the tables of a chain -/
namespace NistP.SmallBase
open Finset

section
variable {K : Type} [Field K] [DecidableEq K] {a b : K}

/-- The top tooth, with the first j teeth taken off where q has a bit and else added -/
def taken {G : Type} [AddCommGroup G] (T : ℕ → G) (top : G) (j q : ℕ) : G := top + ∑ v ∈ range j, sg (!q.testBit v) • T v

theorem taken_eq {G : Type} [AddCommGroup G] (T : ℕ → G) (top : G) {j q} (h : q < 2 ^ j) : taken T top j q = tableF T top j (2 ^ j - 1 - q) :=
  congrArg _ (sum_congr rfl fun v hv => by rw [Nat.sub_sub, add_comm 1, Nat.testBit_two_pow_sub_succ h]; simp [mem_range.1 hv])

theorem taken_two {G : Type} [AddCommGroup G] (P : G) (lo k i q : ℕ) :
    taken (fun v => 2 ^ (lo + v) • P) (2 ^ (lo + k) • P) i q = (2 ^ k + ∑ v ∈ range i, sg (!q.testBit v) * 2 ^ v : ℤ) • 2 ^ lo • P := by
  have e (v) : 2 ^ (lo + v) • P = (2 ^ v : ℤ) • 2 ^ lo • P := by rw [pow_add, mul_comm, mul_smul, ← natCast_zsmul]; simp
  simp only [taken, add_smul, sum_smul, mul_smul, e]

/-- grow for g tables: from level j on, k more rows are used up. -/
theorem spreadBy_spec (h2 : (2 : K) ≠ 0) {g : ℕ} (g0 : 0 < g) {T : ℕ → ℕ → Pt a b} {top : ℕ → Pt a b} : ∀ (k j : ℕ) {F : K} {ps rows : List (K × K)}, F ≠ 0 →
    (∀ m, ∀ i < j + k, ∀ q, Fine (taken (T m) (top m) i q) (T m i)) → Holds F (fun i => taken (T (i % g)) (top (i % g)) j (i / g)) (g * 2 ^ j) ps →
    Holds F (fun i => T (i % g) (j + i / g)) (g * k) rows →
    let r := (ringOps K).spreadBy g k (ps, rows ++ [(F ^ 2, F ^ 3)])
    ∃ Z, Z ≠ 0 ∧ Holds Z (fun i => taken (T (i % g)) (top (i % g)) (j + k) (i / g)) (g * 2 ^ (j + k)) r.1 ∧ r.2 = [(Z ^ 2, Z ^ 3)]
  | 0, j, F, ps, rows, hF, _, p, t => ⟨F, hF, p, by simp [Ops.spreadBy, List.length_eq_zero_iff.1 t.1]⟩
  | k + 1, j, F, ps, rows, hF, fine, p, t => by
    have n0 : 0 < g * 2 ^ j := by positivity
    have gl : g ≤ rows.length := t.1 ▸ Nat.le_mul_of_pos_right _ k.succ_pos
    obtain ⟨e, len, H⟩ := adds_spec (a := a) (b := b) h2 true (ps := ps.zipIdx.map fun x => (x.1, (ringOps K).nth (rows ++ [(F ^ 2, F ^ 3)]) (x.2 % g)))
      (List.ne_nil_of_length_pos (by simpa [p.1])) ((rows ++ [(F ^ 2, F ^ 3)]).drop g)
    simp only [List.length_map, List.length_zipIdx, p.1, if_true] at len H
    obtain ⟨k1, k2⟩ := H F _ (fun i => T (i % g) j) hF (by simpa [Function.comp_def] using p) ⟨by simp [p.1], fun i hi => by
      have m := (Nat.mod_lt i g0).trans_le gl
      simpa [Ops.nth, List.getElem?_append_left m, m, Nat.div_eq_of_lt (Nat.mod_lt i g0)] using t.2 _ m⟩
    have D := k1.2 fun i _ => fine _ _ (by omega) _
    simp only [Ops.spreadBy]
    generalize (ringOps K).adds _ _ _ = r at e len k2 D
    rw [List.drop_append_of_le_length gl, List.map_append, List.map_singleton, show (ringOps K).raise (F ^ 2, F ^ 3) _ = ((F * r.2.2) ^ 2, (F * r.2.2) ^ 3) by simp [Ops.raise, ringOps, mul_pow]] at e
    rw [e, show j + (k + 1) = j + 1 + k by omega]
    refine spreadBy_spec h2 g0 k (j + 1) (mul_ne_zero hF D) (fun m i hi => fine m i (by omega)) ?_ (Holds.raise ⟨by simp [t.1, mul_add], fun i hi => ?_⟩)
    · rw [show g * 2 ^ (j + 1) = r.1.length by rw [len]; ring]
      refine (k2 D).congr fun i hi => ?_
      have step (m q) : taken (T m) (top m) (j + 1) q = taken (T m) (top m) j q + sg (!q.testBit j) • T m j := by rw [taken, sum_range_succ, ← add_assoc]; rfl
      split <;> rename_i c
      · rw [step, Nat.testBit_lt_two_pow (Nat.div_lt_of_lt_mul c)]; simp [sg]
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
        have lt : u / g < 2 ^ j := Nat.div_lt_of_lt_mul (by omega)
        rw [step, Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mul_add_div g0, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lt, sub_eq_add_neg]
        refine congrArg₂ _ (congrArg (top _ + ·) (sum_congr rfl fun v hv => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hv)])) (by simp [sg])
    · have := t.2 (g + i) (by simp at hi; omega)
      simp only [Nat.add_mod_left, Nat.add_div_left _ g0] at this
      simpa [add_assoc, add_comm 1] using this

theorem along_spec (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : ∀ (l : List ℕ) {P : Pt (-3 : K) b} {p : Plane K}, InPlane P p.sixth → Long P →
    ∀ i < l.length, ∀ q, Left (2 ^ (l.take (i + 1)).sum • P) ((ringOps K).exit3 (((ringOps K).along l p).getD i q))
  | k :: l, P, p, h, H, i, hi, q => by
    have d := h.doubles h2 h3 k H
    rw [← doubles_sixth] at d
    cases i with
    | zero => simpa [Ops.along] using exit3_spec h2 h3 d
    | succ i => simpa [Ops.along, smul_smul, ← pow_add, add_comm k] using along_spec h2 h3 l d (H.pow k) i (by simpa using hi) q
end

variable {C : Curve}

/-- A signed sum of neighbouring teeth under the top one, and one more of them -/
theorem teeth_fine {P : C.Point} (hP : P ≠ 0) (lo : ℕ) {i k : ℕ} (hi : i < k) (hk : k < 200) (q : ℕ) :
    Fine (taken (fun v => 2 ^ (lo + v) • P) (2 ^ (lo + k) • P) i q) (2 ^ (lo + i) • P) := by
  have Q : (2 ^ lo • P) ≠ 0 := by rw [← natCast_zsmul]; exact (long hP).of lo (by push_cast; exact Dvd.intro_left _ rfl)
  obtain ⟨s, es, lt⟩ : ∃ s : ℤ, taken (fun v => 2 ^ (lo + v) • P) (2 ^ (lo + k) • P) i q = (2 ^ k + s) • 2 ^ lo • P ∧ |s| < 2 ^ i := by
    refine ⟨∑ v ∈ range i, sg (!q.testBit v) * 2 ^ v, ?_, (abs_sum_le_sum_abs ..).trans_lt ?_⟩
    · exact taken_two P lo k i q
    · simp only [abs_mul, abs_sg, one_mul, abs_pow, abs_two]
      have := mul_geom_sum (2 : ℤ) i; linarith
  have p1 : (2 : ℤ) * 2 ^ i ≤ 2 ^ k := by rw [← pow_succ']; exact pow_le_pow_right₀ (by decide) hi
  have p2 : (2 : ℤ) ^ k ≤ 2 ^ 200 := pow_le_pow_right₀ (by decide) hk.le
  have big : 2 ^ 255 ≤ C.n := by have := C.n_lower; have := C.bits_large; have : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have e : 2 ^ (lo + i) • P = (2 ^ i : ℤ) • 2 ^ lo • P := by rw [pow_add, mul_comm, mul_smul, ← natCast_zsmul]; simp
  rw [abs_lt] at lt
  rw [Fine, es, e, ← sub_smul, ← add_zsmul, Ne, Ne, C.zsmul_eq_zero_iff Q, C.zsmul_eq_zero_iff Q]
  exact ⟨not_dvd (by omega) (abs_lt.2 ⟨by omega, by omega⟩), not_dvd (by omega) (abs_lt.2 ⟨by omega, by omega⟩)⟩

/-- Two tables of five teeth or four of four, one after the other -/
def Chain.Laid (h : Chain) (bits : ℕ) : Prop := (h.tables = 2 ∧ h.teeth = 5 ∨ h.tables = 4 ∧ h.teeth = 4) ∧ h.teeth ≤ h.gap bits
instance (h : Chain) (bits) : Decidable (h.Laid bits) := by unfold Chain.Laid; infer_instance

/-- STATUS: the writer for two or four tables gives all entries at one scale Z ≠ 0. -/
theorem windowTables_spec {h : Chain} (w : h.Laid C.bits) {P : C.Point} (hP : P ≠ 0) {σ η t H} (e : Entered P σ η t H) {f : C.F} (hf : f ≠ 0) :
    let r := (ops C).windowTables h C.bits ((ops C).plane σ η t H) f
    ∃ Z, Z ≠ 0 ∧ List.Forall₂ (fun x q => Over Z (h.entry P x.1 x.2) q) h.places r.1 ∧ r.2 = (Z ^ 2, Z ^ 3) := by
  obtain ⟨w, gap⟩ := w
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le gap
  have st := along_spec two_ne three_ne ((List.range (h.tables * h.teeth)).map fun i => if i = 0 then 0 else if i % h.teeth = 0 then h.gap C.bits - h.teeth + 1 else 1) (p := (ops C).plane σ η t H) e (long hP)
  simp only [Ops.windowTables, Chain.entry, Chain.places, ops] at st ⊢
  generalize (ringOps C.F).along _ _ = u at st ⊢
  generalize h.gap C.bits = G at *
  generalize h.tables = g at *
  generalize h.teeth = k at *
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨F, F0, z, o⟩ := common3_over (f := (List.range (g * (k + 1))).map fun q => 2 ^ (G * (q % g) + q / g) • P)
    (ps := (List.range (g * (k + 1))).map fun q => (ringOps C.F).exit3 (u.getD (q % g * (k + 1) + q / g) ((ringOps C.F).plane σ η t H))) (rest := [((0, 0), f)]) (by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro q hq
      have hq := List.mem_range.1 hq
      convert st (q % g * (k + 1) + q / g) (by rcases w with ⟨rfl, w⟩ | ⟨rfl, w⟩ <;> cases w <;> simp <;> omega) _ using 3
      subst hd
      rcases w with ⟨rfl, w⟩ | ⟨rfl, w⟩ <;> cases w <;> interval_cases q <;> simp [List.range_succ] <;> omega) (by simpa) (by rcases w with ⟨rfl, w⟩ | ⟨rfl, w⟩ <;> simp <;> omega)
  simp only [show (ringOps C.F).zero = 0 from rfl, ops, List.length_map, List.length_range] at z o ⊢
  generalize (ringOps C.F).common3 _ = c at z o ⊢
  have len : g * k + g ≤ c.1.length := by have := o.length_eq; simp only [List.length_map, List.length_range, List.length_take, mul_add] at this; omega
  have all (i) (hi : i < g * k + g) : Over F (2 ^ (G * (i % g) + i / g) • P) (c.1[i]'(by omega)) := by
    simpa using o.get (i := i) (by simpa [mul_add]) (by simp only [List.length_take, mul_add]; omega)
  have g0 : 0 < g := by omega
  have n : g * 2 ^ k = 32 ∧ 32 / g = 2 ^ k ∧ k < 200 := by rcases w with ⟨rfl, w⟩ | ⟨rfl, w⟩ <;> cases w <;> decide
  rw [show g * (k + 1) - g = g * k by simp [mul_add], z]
  obtain ⟨Z, Z0, p, s⟩ := spreadBy_spec two_ne g0 (T := fun m v => 2 ^ (G * m + v) • P) (top := fun m => 2 ^ (G * m + k) • P) k 0 (ps := (c.1.take (g * (k + 1))).drop (g * k)) (rows := c.1.take (g * k)) F0
    (fun m i hi => teeth_fine hP _ (by omega) n.2.2) ⟨by simp only [List.length_drop, List.length_take, mul_add]; omega, fun i hi => by
      have lt : i < g := by simp only [List.length_drop, List.length_take, mul_add] at hi; omega
      simpa [taken, Nat.mul_add_div g0, Nat.div_eq_of_lt lt] using all (g * k + i) (by omega)⟩
    ⟨by simp only [List.length_take]; omega, fun i hi => by simpa using all i (by simp only [List.length_take] at hi; omega)⟩
  refine ⟨Z, Z0, List.forall₂_of_length_eq_of_get (by simp [p.1, n.1]) fun i hi hi' => ?_, by simp [s, Ops.nth]⟩
  have := p.2 i hi'
  simp only [zero_add] at this
  rw [taken_eq _ _ (Nat.div_lt_of_lt_mul (n.1 ▸ by simpa using hi))] at this
  simpa [n.2.1] using this

/-- The points of l, by table and entry -/
def laidOut (places : List (ℕ × ℕ)) (tables size : ℕ) (l : List (C.F × C.F)) : List (List (C.F × C.F)) :=
  (List.range tables).map fun m => (List.range size).map fun e => l.getD (places.idxOf (m, e)) (0, 0)

theorem Chain.tabled {h : Chain} {places} (all : ∀ m < h.tables, ∀ e < 2 ^ (h.teeth - 1), (m, e) ∈ places) {Z} {P : C.Point} {l}
    (o : List.Forall₂ (fun x q => Over Z (h.entry P x.1 x.2) q) places l) : h.Tabled Z P (laidOut places h.tables (2 ^ (h.teeth - 1)) l) := fun m hm => by
  rw [laidOut, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
  refine ⟨by simp, fun e he => ?_⟩
  have lt := List.idxOf_lt_length_of_mem (all m hm e (by simpa using he))
  have := o.get lt (o.length_eq ▸ lt)
  simp only [List.get_eq_getElem, List.getElem_idxOf] at this
  simpa [List.getElem?_eq_getElem (o.length_eq ▸ lt : _ < l.length)] using this

theorem Chain.Laid.all {h : Chain} {bits} (w : h.Laid bits) : ∀ m < h.tables, ∀ e < 2 ^ (h.teeth - 1), (m, e) ∈ h.places := by
  rcases w.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [Chain.places, a, b] <;> decide

/-- For one table of six teeth, the entries are those of the shape six. -/
theorem Chain.entry_six {h : Chain} (t : h.teeth = 6) (P : C.Point) (e : ℕ) : h.entry P 0 e = entryOf SmallBase.six P (0, e) := by
  simp [Chain.entry, entryOf, t, SmallBase.six, Shape.first, Shape.tooth]

theorem Chain.tabled_six {h : Chain} (w : h.tables = 1 ∧ h.teeth = 6) {Z} {P : C.Point} {l} (o : List.Forall₂ (fun e q => Over Z (entryOf SmallBase.six P (0, e)) q) sixPlaces l) :
    h.Tabled Z P (laidOut (sixPlaces.map (0, ·)) 1 32 l) := by
  have := Chain.tabled (h := h) (places := sixPlaces.map (0, ·)) (by rw [w.1, w.2]; decide) (List.forall₂_map_left_iff.2 (o.imp fun e q o => (h.entry_six w.2 P e).symm ▸ o))
  rwa [w.1, w.2] at this

/-- STATUS: the writer for a point seen once, with one column, gives the odd multiples at one scale Z ≠ 0. -/
theorem onceComb_six (h : Room C six) {P : C.Point} (hP : P ≠ 0) {σ η t H} (e : Entered P σ η t H) {f : C.F} (hf : f ≠ 0) :
    let r := (ops C).onceComb six ((ops C).plane σ η t H) f
    ∃ Z, Z ≠ 0 ∧ List.Forall₂ (fun e q => Over Z (entryOf SmallBase.six P (0, e)) q) sixPlaces r.1 ∧ Over Z (2 • P) r.2.1 ∧ r.2.2 = (Z ^ 2, Z ^ 3) := by
  obtain ⟨two, len, st⟩ := states_spec two_ne three_ne (s := six) h.columns (by decide) (p := (ops C).plane σ η t H) e (long hP)
  simp only [Ops.onceComb]
  generalize (ringOps C.F).states six _ = u at two len st ⊢
  obtain ⟨F, F0, z, o⟩ := common3_over (f := sixOrder.map (fun v => 2 ^ six.tooth (0 + v) • P) ++ [2 • P])
    (ps := (sixOrder.map (u.2.getD · ((ops C).plane σ η t H)) ++ [u.1]).map (ops C).exit3) (rest := [((0, 0), f)]) (by
      rw [List.map_append, List.map_map]
      refine List.rel_append ?_ (.cons two .nil)
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro v hv
      have : v < u.2.length := by rw [len]; revert v; decide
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
  have m : List.Forall₂ _ _ ((ops C).made Plan.six (c.1.take 6) [(ops C).nth c.1 6, c.2]) := made_spec two_ne (k := 5) (h.spaced hP (lo := 0) le_rfl) F0 (P := Plan.six) (order := sixOrder) rfl (by decide) o6 [(ops C).nth c.1 6, c.2]
  rw [show Plan.six.entries sixOrder = [sixPlaces] by decide] at m
  generalize (ops C).made Plan.six _ _ = r at m ⊢
  obtain _ | ⟨⟨D, D0, a, b⟩, ⟨⟩⟩ := m
  refine ⟨F * D, mul_ne_zero F0 D0, b.imp fun e q o => ?_, ?_, ?_⟩
  · simpa [entryOf, Shape.first, six] using o
  · simpa [a, Ops.nth] using o7.raise
  · simp [a, z, Ops.nth, Ops.raise, ringOps, mul_pow]

end NistP.SmallBase
