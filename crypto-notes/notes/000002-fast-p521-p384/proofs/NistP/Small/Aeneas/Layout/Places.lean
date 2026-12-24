import NistP.Small.Aeneas.Contract
/-! # Where elements and entries lie -/
namespace NistP.Small.Aeneas.Layout
open Seam

/-- limbs, step, unit, entry, least -/
def forms : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(6, 1, 6, 12, 4), (9, 1, 9, 18, 4), (9, 1, 12, 18, 4), (8, 1, 8, 16, 8), (9, 1, 9, 18, 8), (6, 1, 6, 12, 8), (9, 600, 1, 18, 4), (8, 600, 1, 16, 4), (8, 600, 1, 16, 8), (11, 600, 1, 22, 8)]
def shape (F : Form) := (F.limbs, F.step, F.unit, F.entry, F.least)
def at' (D : Dump) (i k : ℕ) : ℕ := (D.comb i).at'.getD k 0
/-- The tables, with that of the start -/
def tabs (D : Dump) (i : ℕ) : ℕ := (D.comb i).at'.length - 1
/-- Elements below this number lie in the memory. -/
def room (F : Form) : ℕ := if F.step = 1 then 7200 / F.unit else 600

def Sane (D : Dump) : Prop := shape D.form ∈ forms ∧
  (∀ i < 4, ∀ k < tabs D i, (decide (i ≠ 0) = true → size D i k % D.form.least = 0) ∧ size D i k ≤ 1024 ∧ at' D i k + D.form.entry * size D i k ≤ Seam.words D i ∧
    ∀ k' < tabs D i, k < k' → at' D i k + D.form.entry * size D i k ≤ at' D i k') ∧
  (∀ i < 4, (D.comb i).shape.count ≤ tabs D i ∧ (¬ (i = 2 ∨ (D.comb i).shape.join ≠ 0) → (D.comb i).shape.count < tabs D i ∧ 0 < size D i (D.comb i).shape.count)) ∧
  ∀ c ∈ picks D, c.getD 0 0 + c.getD 2 0 ≤ c.getD 1 0 ∧ c.getD 1 0 + c.getD 2 0 ≤ room D.form ∧ c.getD 4 0 + c.getD 2 0 ≤ 256 ∧ ∃ g < 11, c.getD 3 0 = 2 ^ g
set_option synthInstance.maxSize 1024 in
instance (D) : Decidable (Sane D) := by unfold Sane; infer_instance

def cell (F : Form) (e j : ℕ) : ℕ := if F.limbs < F.unit then 504 + e * F.unit + 4 * (j % 3) + j / 3 else 504 + e * F.unit + j * F.step
theorem element_eq (F : Form) (e) : F.element e = (List.range F.limbs).map (cell F e) := rfl

macro "by_forms " h:ident : tactic => `(tactic| (
  simp only [forms, shape, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at $h:ident
  rcases $h:ident with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨h1, h2, h3, h4, h5⟩ := h <;> simp only [h1, h2, h3, h4, h5] at * <;> norm_num at * <;> omega))

variable {F : Form} (f : shape F ∈ forms)
include f

theorem cell_in {e j} (he : e < room F) (hj : j < F.limbs) : 504 ≤ cell F e j ∧ cell F e j < 7704 := by
  unfold cell room at *; by_forms f
theorem cell_inj {e e' j j'} (he : e < room F) (he' : e' < room F) (hj : j < F.limbs) (hj' : j' < F.limbs) (h : cell F e j = cell F e' j') : e = e' ∧ j = j' := by
  unfold cell room at *; by_forms f

omit f in
/-- Limb j of half h of entry e, from the start of its table. -/
def loc (F : Form) (secret : Bool) (size e h j : ℕ) : ℕ :=
  if secret then (if F.step = 1 then h * F.limbs * size + ((e / F.least * F.limbs + j) * F.least + e % F.least) else (2 * (e / F.least) + h) * F.least * F.limbs + (j * F.least + e % F.least))
  else F.entry * e + h * F.limbs + j

theorem loc_lt {s z e h j} (hz : s = true → z % F.least = 0) (he : e < z) (hh : h < 2) (hj : j < F.limbs) : loc F s z e h j < F.entry * z := by
  unfold loc; cases s <;> interval_cases h <;> by_forms f
theorem loc_inj {s z e h j e' h' j'} (hz : s = true → z % F.least = 0) (he : e < z) (hh : h < 2) (hj : j < F.limbs) (he' : e' < z) (hh' : h' < 2) (hj' : j' < F.limbs)
    (q : loc F s z e h j = loc F s z e' h' j') : e = e' ∧ h = h' ∧ j = j' := by
  unfold loc at q; cases s <;> interval_cases h <;> interval_cases h' <;> by_forms f

omit f in
theorem blocks (g : ℕ → ℕ) (B : ℕ) : ∀ n, ((List.range n).flatMap fun i => List.range' (g i) B).length = n * B ∧
    ∀ i < n, ∀ r < B, ((List.range n).flatMap fun i => List.range' (g i) B).getD (i * B + r) 0 = g i + r
  | 0 => by simp
  | n + 1 => by
    obtain ⟨l, v⟩ := blocks g B n
    rw [List.range_succ, List.flatMap_append]
    refine ⟨by simp [l, Nat.add_mul], fun i hi r hr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · rw [List.getD_append _ _ _ _ (by rw [l]; nlinarith), v i c r hr]
    · rw [List.getD_append_right _ _ _ _ (by omega), l]; simp [hr]

theorem half_length (a z h) (hz : z % F.least = 0) : (F.half a z h).length = F.limbs * z := by
  unfold Form.half; split
  · simp
  · rw [(blocks _ _ _).1]; by_forms f

/-- Word r of group g of a half. -/
theorem half_get {a z h g r} (hz : z % F.least = 0) (hg : g < z / F.least) (hr : r < F.least * F.limbs) : (F.half a z h).getD (g * (F.least * F.limbs) + r) 0 =
    a + if F.step = 1 then h * F.limbs * z + (g * (F.least * F.limbs) + r) else (2 * g + h) * F.least * F.limbs + r := by
  unfold Form.half; split
  · have : g * (F.least * F.limbs) + r < F.limbs * z := by by_forms f
    simp [this, Nat.add_assoc]
  · rw [(blocks _ _ _).2 g hg r hr, Nat.add_assoc]

omit f
variable {D : Dump} (c : Sane D)
include c

theorem cells_plain {split i k e h} (s : split = false ∨ i = 0) (hi : i < 4) (hk : k < tabs D i) (he : e < size D i k) :
    cells D split i (k, e, h) = (List.range D.form.limbs).map fun j => at' D i k + loc D.form (i ≠ 0) (size D i k) e h j := by
  unfold cells
  by_cases z : i = 0
  · simp [z, loc, List.range'_eq_map_range, at', Nat.add_assoc]
  have f := c.1
  have hz := (c.2.1 i hi k hk).1 (by simpa)
  simp only [z, if_false, s.resolve_right z, Bool.false_eq_true]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  have := half_get f (a := at' D i k) (h := h) (g := e / D.form.least) (r := j * D.form.least + e % D.form.least) hz (by by_forms f) (by by_forms f)
  rw [show (e / D.form.least * D.form.limbs + j) * D.form.least + e % D.form.least = e / D.form.least * (D.form.least * D.form.limbs) + (j * D.form.least + e % D.form.least) by ring]
  refine Eq.trans (by simp [at']) (this.trans ?_)
  simp only [loc, z, ne_eq, not_false_eq_true, decide_true, if_true]
  split <;> ring

omit c in
/-- The word of the half b of limb j, if entries lie in halves of words. -/
def loc2 (F : Form) (z e h j b : ℕ) : ℕ :=
  (if F.step = 1 then h * F.limbs * z + e / F.least * (F.least * F.limbs) else (2 * (e / F.least) + h) * F.least * F.limbs) + (F.least * j + e % F.least / 2 + F.least / 2 * b)

omit c in
theorem loc2_lt {F} (f : shape F ∈ forms) {z e h j b} (hz : z % F.least = 0) (he : e < z) (hh : h < 2) (hj : j < F.limbs) (hb : b < 2) : loc2 F z e h j b < F.entry * z := by
  unfold loc2; interval_cases h <;> by_forms f
omit c in
theorem loc2_inj {F} (f : shape F ∈ forms) {z e h j b e' h' j' b'} (hz : z % F.least = 0) (he : e < z) (hh : h < 2) (hj : j < F.limbs) (hb : b < 2) (he' : e' < z) (hh' : h' < 2) (hj' : j' < F.limbs) (hb' : b' < 2)
    (q : loc2 F z e h j b = loc2 F z e' h' j' b') : e / 2 = e' / 2 ∧ h = h' ∧ j = j' ∧ b = b' := by
  unfold loc2 at q; interval_cases h <;> interval_cases h' <;> by_forms f

theorem cells_split {i k e h} (z : i ≠ 0) (hi : i < 4) (hk : k < tabs D i) (he : e < size D i k) :
    cells D true i (k, e, h) = ((List.range D.form.limbs).map fun j => at' D i k + loc2 D.form (size D i k) e h j 0) ++ (List.range D.form.limbs).map fun j => at' D i k + loc2 D.form (size D i k) e h j 1 := by
  have hz := (c.2.1 i hi k hk).1 (by simpa)
  have f := c.1
  have g (j) (hj : j < D.form.limbs) (b) (hb : b < 2) : (D.form.half (at' D i k) (size D i k) h).toArray.getD (lowAt D.form.least D.form.limbs e j + D.form.least / 2 * b) 0 = at' D i k + loc2 D.form (size D i k) e h j b := by
    have := half_get c.1 (a := at' D i k) (h := h) (g := e / D.form.least) (r := D.form.least * j + e % D.form.least / 2 + D.form.least / 2 * b) hz (by by_forms f) (by by_forms f)
    rw [show lowAt D.form.least D.form.limbs e j + D.form.least / 2 * b = e / D.form.least * (D.form.least * D.form.limbs) + (D.form.least * j + e % D.form.least / 2 + D.form.least / 2 * b) by unfold lowAt; ring]
    refine Eq.trans (by simp) (this.trans ?_)
    unfold loc2; split <;> ring
  simp only [cells, z, if_false, if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1 <;> refine List.map_congr_left fun j hj => ?_
  exacts [g j (List.mem_range.1 hj) 0 (by decide), by have := g j (List.mem_range.1 hj) 1 (by decide); rw [Nat.mul_one] at this; exact this]

theorem of_places {i q} (hi : i < 4) (h : q ∈ places D i) : q.1 < tabs D i ∧ q.2.1 < size D i q.1 ∧ q.2.2 < 2 := by
  obtain ⟨a, b⟩ := c.2.2.1 i hi
  simp only [places, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨m, hm, e, he, rfl | rfl⟩ | h := h
  iterate 2 exact ⟨hm.trans_le a, he, by simp⟩
  split at h
  · cases h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨(b ‹_›).1, (b ‹_›).2, by simp⟩

theorem inside_of {split} : inside D split = true := by
  simp only [inside, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  intro i hi q hq j hj
  obtain ⟨a, b, -⟩ := of_places c (by simp at hi; omega) hq
  have hz := (c.2.1 i (by simp at hi; omega) _ a).1 (by simp at hi ⊢; omega)
  have f := c.1
  rw [half_length f _ _ _ hz]
  generalize size D i q.1 = z at *
  generalize q.2.1 = e at *
  clear hi hq a c
  split <;> (try unfold lowAt) <;> by_forms f

end NistP.Small.Aeneas.Layout
