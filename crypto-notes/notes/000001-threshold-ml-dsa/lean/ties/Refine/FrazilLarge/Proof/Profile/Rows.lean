import Refine.FrazilLarge.Statement.Profile
import Rust.Std.Spec
/-! What follows from Listed, Part and Seated. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)

theorem word_val {n : ℕ} (h : n < 2 ^ 32) : (word n).val = n := usize_mk_val n (by have := usize_big; omega)
@[simp] theorem word_self (x : Usize) : word x.val = x := UScalar.eq_of_val_eq (usize_mk_val _ (by scalar_tac))
theorem panels_eq (p : Profile) : nats p.panels.val = [panelSize p 0, panelSize p 1] := by
  have h : p.panels.val.length = 2 := p.panels.property
  match e : p.panels.val, h with
  | [a, b], _ => simp [panelSize, e, nats]
theorem rising_length {n : ℕ} {m : List ℕ} (h : Rising n m) : m.length ≤ n := by
  simpa using (List.subperm_of_subset (List.Pairwise.imp Nat.ne_of_lt h.1) fun j hj => List.mem_range.2 (h.2 j hj)).length_le
theorem rising_range (n : ℕ) : Rising n (List.range n) := ⟨List.pairwise_lt_range, fun _ h => List.mem_range.1 h⟩
theorem rising_full {n : ℕ} {m : List ℕ} (h : Rising n m) (e : m.length = n) : m = List.range n := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a (by omega)) h.1 List.pairwise_lt_range ?_
  exact (List.subperm_of_subset (List.Pairwise.imp Nat.ne_of_lt h.1) fun j hj => List.mem_range.2 (h.2 j hj)).perm_of_length_le (by simp [e])
theorem rising_getD {n : ℕ} {m : List ℕ} (h : Rising n m) {i j : ℕ} (hi : i < j) (hj : j < m.length) : m.getD i 0 < m.getD j 0 := by
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hi.trans hj)]
  exact List.pairwise_iff_getElem.1 h.1 i j _ hj hi
theorem terms_ext {t t' : Terms} (hn : t.n.val = t'.n.val) (hf : t.f.val = t'.f.val) (hs : t.slots.val = t'.slots.val)
    (hb : t.base.val = t'.base.val) (h : ∀ j < 256, numberAt t j = numberAt t' j) : t = t' := by
  obtain ⟨n, f, s, b, a⟩ := t
  obtain ⟨n', f', s', b', a'⟩ := t'
  obtain rfl := UScalar.eq_of_val_eq hn
  obtain rfl := UScalar.eq_of_val_eq hf
  obtain rfl := UScalar.eq_of_val_eq hs
  obtain rfl := UScalar.eq_of_val_eq hb
  have l : a.val.length = 256 := a.property
  have l' : a'.val.length = 256 := a'.property
  congr 1
  refine Std.Array.ext _ _ (List.ext_getElem (l.trans l'.symm) fun j h1 h2 => UScalar.eq_of_val_eq ?_)
  have := h j (by omega)
  simp only [numberAt, Nat.mod_eq_of_lt (show j < 256 by omega)] at this
  rwa [getElem!_pos a.val j h1, getElem!_pos a'.val j h2] at this
theorem arr_at (N : Usize) (f : Fin N.val → Fin 256) {i j : ℕ} (h : j < N.val) (e : i = j) : ((arr N f).val[i]!).val = (f ⟨j, h⟩).val := by
  subst e
  rw [getElem!_pos (arr N f).val i (by simpa using h)]
  simp [arr, unbytes]
theorem numberAt_lt (t : Terms) (j : ℕ) : numberAt t j < 256 := by unfold numberAt; scalar_tac

/-! ## Rows -/
/-- One row: N, f, the slots, T₁, T₂, r_w and T. -/
def Row (p : Profile) (n f s a b r t : ℕ) : Prop := p.terms.n.val = n ∧ p.terms.f.val = f ∧ p.terms.slots.val = s ∧
  panelSize p 0 = a ∧ panelSize p 1 = b ∧ p.digits.val = r ∧ (p.few = false → p.t.val = t)
namespace Listed
variable {k : Profile} (h : Listed k)
include h
theorem rows : Row k 7 2 2 4 5 12 5 ∨ Row k 13 4 3 7 9 12 9 ∨ Row k 25 8 5 13 19 12 17 ∨ Row k 50 16 9 25 36 13 34 ∨
    Row k 100 33 17 50 68 13 67 := by
  obtain ⟨⟨-, -, hs, -⟩, x, hx, e, ht⟩ := h
  rw [panels_eq] at e
  have ht' : k.few = false → k.t.val = x.1 := fun c => by simpa [c] using ht
  unfold table at hx
  split at hx <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hx
  all_goals subst hx; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
  · exact .inl ⟨‹_›, ‹_›, by omega, e.1, e.2.1, e.2.2, ht'⟩
  · exact .inr <| .inl ⟨‹_›, ‹_›, by omega, e.1, e.2.1, e.2.2, ht'⟩
  · exact .inr <| .inr <| .inl ⟨‹_›, ‹_›, by omega, e.1, e.2.1, e.2.2, ht'⟩
  · exact .inr <| .inr <| .inr <| .inl ⟨‹_›, ‹_›, by omega, e.1, e.2.1, e.2.2, ht'⟩
  · exact .inr <| .inr <| .inr <| .inr ⟨‹_›, ‹_›, by omega, e.1, e.2.1, e.2.2, ht'⟩
theorem few (c : k.few = true) : k.absent = true ∧ k.terms.f.val < k.t.val ∧ k.t.val ≤ k.terms.n.val := by
  obtain ⟨-, x, -, -, ht⟩ := h
  simpa [c] using ht
theorem whole : Whole k.terms := h.terms.2.2.2
theorem base : k.terms.base = k.terms.slots := h.whole.1
theorem number {j : ℕ} (hj : j < 256) : numberAt k.terms j = j := h.whole.2 j hj
theorem sizes : 7 ≤ k.terms.n.val ∧ k.terms.n.val ≤ 100 ∧ 2 ≤ k.terms.f.val ∧ k.terms.f.val ≤ 33 ∧ 2 ≤ k.terms.slots.val ∧
    k.terms.slots.val ≤ 17 ∧ 2 * (k.terms.f.val + k.terms.slots.val - 1) < k.terms.n.val ∧ 3 * k.terms.f.val < k.terms.n.val := by
  have := h.rows; simp only [Row] at this; omega
theorem signers : k.terms.f.val < k.t.val ∧ k.t.val ≤ k.terms.n.val ∧ (k.few = false → deg k.terms < k.t.val ∧ 2 * k.terms.f.val < k.t.val) := by
  have := h.rows
  simp only [Row, deg] at this ⊢
  cases c : k.few
  · simp only [c, forall_const] at this ⊢; omega
  · simpa using (h.few c).2
theorem panels {a : ℕ} (ha : a < 2) : k.terms.f.val < panelSize k a ∧ panelSize k a ≤ k.terms.n.val ∧ deg k.terms < panelSize k a := by
  have := h.rows
  simp only [Row, deg] at this ⊢
  interval_cases a <;> omega
theorem digits : k.digits.val = 12 ∨ k.digits.val = 13 := by have := h.rows; simp only [Row] at this; omega
theorem valid : Valid k.terms := by
  have s := h.sizes
  have b := congrArg UScalar.val h.base
  refine ⟨fun i hi => by rw [h.number (by omega), h.number (by omega)]; omega, by omega, by omega, by unfold deg; omega, ?_⟩
  rw [h.number (by omega)]; omega
theorem members : membersOf k = List.range k.terms.n.val := by
  have s := h.sizes
  unfold membersOf
  conv_rhs => rw [← List.map_id (List.range _)]
  exact List.map_congr_left fun j hj => h.number (by have := List.mem_range.1 hj; omega)
theorem admitted {slots : ℕ} (h1 : 1 ≤ slots) (h2 : slots ≤ k.terms.slots.val) : Admitted k (List.range k.terms.n.val) slots := by
  have := h.sizes
  exact ⟨rising_range _, .inr (by simpa using h.signers.2.1), h1, h2, by simp; omega⟩
theorem partOf_all (slots : ℕ) : partOf k (List.range k.terms.n.val) slots = onSlots k slots := by
  unfold partOf onSlots
  congr 1
  refine Std.Array.ext _ _ ?_
  have e := panels_eq k
  have l : k.panels.val.length = 2 := k.panels.property
  match e' : k.panels.val, l with
  | [a, b], _ =>
    rw [e'] at e
    simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    rw [List.length_range, min_eq_left (h.panels (a := 0) (by omega)).2.1, min_eq_left (h.panels (a := 1) (by omega)).2.1, ← e.1, ← e.2]
    simp
theorem among_all : among k (List.range k.terms.n.val) k.terms.slots.val = some k := by
  rw [among, if_pos (h.admitted (by have := h.sizes; omega) le_rfl), h.partOf_all]
  simp [onSlots, termsAmong]
theorem part : Part k k := ⟨_, _, h.among_all⟩
theorem seated : Seated k := ⟨k, h, h.part⟩
theorem part_onSlots {slots : ℕ} (h1 : 1 ≤ slots) (h2 : slots ≤ k.terms.slots.val) : Part k (onSlots k slots) :=
  ⟨_, slots, by rw [among, if_pos (h.admitted h1 h2), h.partOf_all]⟩
end Listed

/-! ## Parts -/
section
variable {k : Profile} {m : List ℕ} {slots : ℕ}
theorem among_f (t : Terms) : (termsAmong t m slots).f = t.f := by unfold termsAmong; split <;> rfl
theorem among_base (t : Terms) : (termsAmong t m slots).base = t.base := by unfold termsAmong; split <;> rfl
theorem among_n (t : Terms) (h : m.length < 2 ^ 32) : (termsAmong t m slots).n.val = m.length := by
  unfold termsAmong; split
  · omega
  · exact word_val h
theorem among_slots (t : Terms) (h : slots < 2 ^ 32) : (termsAmong t m slots).slots.val = slots := by
  unfold termsAmong; split
  · omega
  · exact word_val h
theorem among_number (t : Terms) {j : ℕ} (hj : j < 256) : numberAt (termsAmong t m slots) j =
    if m.length = t.n.val ∧ slots = t.slots.val then numberAt t j else m.getD j 0 % 256 := by
  unfold termsAmong; split
  · rfl
  · exact arr_at _ _ hj (Nat.mod_eq_of_lt hj)
theorem Admitted.number (hk : Listed k) (h : Admitted k m slots) {j : ℕ} (hj : j < m.length) :
    numberAt (termsAmong k.terms m slots) j = m.getD j 0 := by
  have s := hk.sizes
  have l := rising_length h.1
  have := h.1.2 _ (List.getElem_mem hj)
  rw [among_number _ (by omega)]
  split
  · rw [hk.number (by omega), rising_full h.1 ‹_ ∧ _›.1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range]
  · rw [List.getD_eq_getElem _ _ hj]; omega
theorem Admitted.n_eq (hk : Listed k) (h : Admitted k m slots) : (partOf k m slots).terms.n.val = m.length :=
  among_n _ (by have := hk.sizes; have := rising_length h.1; omega)
theorem Admitted.slots_eq (hk : Listed k) (h : Admitted k m slots) : (partOf k m slots).terms.slots.val = slots :=
  among_slots _ (by have := hk.sizes; have := h.2.2.2.1; omega)
theorem Admitted.members (hk : Listed k) (h : Admitted k m slots) : membersOf (partOf k m slots) = m := by
  rw [membersOf, h.n_eq hk]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
  exact h.number hk h2
theorem Admitted.panel (hk : Listed k) (h : Admitted k m slots) {a : ℕ} (ha : a < 2) :
    panelSize (partOf k m slots) a = min (panelSize k a) m.length := by
  have s := hk.sizes
  have l := rising_length h.1
  have w : ∀ a, (word (min (panelSize k a) m.length)).val = min (panelSize k a) m.length := fun a => word_val (by omega)
  rw [← w]
  interval_cases a <;> rfl
theorem Admitted.valid (hk : Listed k) (h : Admitted k m slots) : Valid (partOf k m slots).terms := by
  have s := hk.sizes
  have l := rising_length h.1
  have b : (partOf k m slots).terms.base.val = k.terms.slots.val := by rw [← hk.base]; exact congrArg _ (among_base _)
  have f : (partOf k m slots).terms.f.val = k.terms.f.val := congrArg _ (among_f _)
  have n := h.n_eq hk
  have sl := h.slots_eq hk
  obtain ⟨r, -, h1, h2, h3⟩ := id h
  refine ⟨fun i hi => ?_, by omega, by omega, by unfold deg; omega, ?_, by omega⟩
  · rw [n] at hi
    exact (h.number hk (by omega)).trans_lt ((rising_getD r i.lt_succ_self hi).trans_eq (h.number hk hi).symm)
  · have e := h.number hk (j := m.length - 1) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)] at e
    have := r.2 _ (List.getElem_mem (show m.length - 1 < m.length by omega))
    rw [n]
    change _ + numberAt (termsAmong k.terms m slots) _ < _
    omega
end

namespace Part
variable {k p : Profile} (hk : Listed k) (h : Part k p)
include h
theorem shape : ∃ m slots, Admitted k m slots ∧ p = partOf k m slots := by
  obtain ⟨m, s, e⟩ := h
  unfold among at e
  split at e
  · exact ⟨m, s, ‹_›, (Option.some.inj e).symm⟩
  · cases e
theorem same : p.t = k.t ∧ p.digits = k.digits ∧ p.chain = k.chain ∧ p.groups = k.groups ∧ p.absent = k.absent ∧ p.few = k.few ∧
    p.terms.f = k.terms.f ∧ p.terms.base = k.terms.base := by
  obtain ⟨m, s, -, rfl⟩ := h.shape
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, among_f _, among_base _⟩
include hk
theorem admitted : Admitted k (membersOf p) p.terms.slots.val := by
  obtain ⟨m, s, a, rfl⟩ := h.shape
  rwa [a.members hk, a.slots_eq hk]
theorem eq_partOf : p = partOf k (membersOf p) p.terms.slots.val := by
  obtain ⟨m, s, a, rfl⟩ := h.shape
  rw [a.members hk, a.slots_eq hk]
theorem among_members : among k (membersOf p) p.terms.slots.val = some p := by
  rw [among, if_pos (h.admitted hk), ← h.eq_partOf hk]
theorem valid : Valid p.terms := by
  obtain ⟨m, s, a, rfl⟩ := h.shape
  exact a.valid hk
theorem rising : Rising k.terms.n.val (membersOf p) := (h.admitted hk).1
theorem n_le : p.terms.n.val ≤ k.terms.n.val := by simpa [membersOf] using rising_length (h.rising hk)
theorem slots_le : 1 ≤ p.terms.slots.val ∧ p.terms.slots.val ≤ k.terms.slots.val := ⟨(h.admitted hk).2.2.1, (h.admitted hk).2.2.2.1⟩
theorem member_lt {j : ℕ} (hj : j ∈ membersOf p) : j < k.terms.n.val := (h.rising hk).2 j hj
theorem number_lt {i : ℕ} (hi : i < p.terms.n.val) : numberAt p.terms i < k.terms.n.val :=
  h.member_lt hk (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
theorem panel {a : ℕ} (ha : a < 2) : panelSize p a = min (panelSize k a) p.terms.n.val := by
  obtain ⟨m, s, c, rfl⟩ := h.shape
  rw [c.panel hk ha, c.n_eq hk]
theorem signers (c : k.few = false) : k.t.val ≤ p.terms.n.val := by simpa [membersOf, c] using (h.admitted hk).2.1
theorem seated : Seated p := ⟨k, hk, h⟩
/-- A part with all holders is the key on other slots. -/
theorem all (e : p.terms.n.val = k.terms.n.val) : p = onSlots k p.terms.slots.val := by
  rw [← hk.partOf_all, ← rising_full (h.rising hk) (by simpa [membersOf] using e)]
  exact h.eq_partOf hk
theorem unique {p' : Profile} (h' : Part k p') (e : membersOf p = membersOf p') (e' : p.terms.slots.val = p'.terms.slots.val) : p = p' := by
  rw [h.eq_partOf hk, h'.eq_partOf hk, e, e']
end Part

end Refine.FrazilLarge
