import Refine.FrazilRobust.Proof.List.Base
/-! # Counts of a view, and a view after one more step -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

variable {y y' : Tale} {s : Stride}
theorem maskedIn_succ {n : ℕ} (h : n < y.steps.length) : y.maskedIn (n + 1) = y.maskedIn n + y.steps[n].masked := by
  simp [Tale.maskedIn, List.take_succ_eq_append_getElem h, -List.take_append_getElem, -List.map_take]
theorem releasedIn_succ {n : ℕ} (h : n < y.steps.length) : y.releasedIn (n + 1) = y.releasedIn n + y.steps[n].released := by
  simp [Tale.releasedIn, List.take_succ_eq_append_getElem h, -List.take_append_getElem, -List.map_take]
theorem turn_at (h : y.InTurn) {n : ℕ} (hn : n < y.steps.length) :
    y.steps[n].released = y.maskedIn n - y.releasedIn n ∧ 0 < y.steps[n].masked + y.steps[n].released :=
  h (y.steps[n], n) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hn))
theorem turn_le (h : y.InTurn) {n : ℕ} (hn : n ≤ y.steps.length) : y.releasedIn n ≤ y.maskedIn n ∧ n ≤ y.maskedIn n + y.releasedIn n := by
  induction n with
  | zero => simp [Tale.releasedIn]
  | succ n ih =>
    have := ih (by omega); have := turn_at h hn
    rw [maskedIn_succ hn, releasedIn_succ hn]; omega
theorem turn_all (h : y.InTurn) : y.released ≤ y.masked ∧ y.steps.length ≤ y.masked + y.released := turn_le h le_rfl
theorem counts_nil (h : y.steps = []) : y.masked = 0 ∧ y.released = 0 := by simp [Tale.masked, Tale.released, Tale.maskedIn, Tale.releasedIn, h]
theorem small_counts {g n} (h : y.Sized g n) : y.released ≤ y.masked ∧ y.masked ≤ 16 ∧ y.steps.length ≤ 32 := by
  have := turn_all h.counts.2.1; have := h.counts.2.2.1; omega

theorem maskedIn_snoc (e : y'.steps = y.steps ++ [s]) {n : ℕ} (h : n ≤ y.steps.length) : y'.maskedIn n = y.maskedIn n := by
  rw [Tale.maskedIn, e, List.take_append_of_le_length h]; rfl
theorem releasedIn_snoc (e : y'.steps = y.steps ++ [s]) {n : ℕ} (h : n ≤ y.steps.length) : y'.releasedIn n = y.releasedIn n := by
  rw [Tale.releasedIn, e, List.take_append_of_le_length h]; rfl
theorem masked_snoc (e : y'.steps = y.steps ++ [s]) : y'.masked = y.masked + s.masked := by simp [Tale.masked, Tale.maskedIn, e]
theorem released_snoc (e : y'.steps = y.steps ++ [s]) : y'.released = y.released + s.released := by simp [Tale.released, Tale.releasedIn, e]
theorem d_snoc (e : y'.steps = y.steps ++ [s]) : y'.d = s.d := by simp [Tale.d, e]
theorem inTurn_snoc (e : y'.steps = y.steps ++ [s]) (h : y.InTurn) (h1 : s.released = y.masked - y.released) (h2 : 0 < s.masked + s.released) :
    y'.InTurn := by
  intro x hx
  rw [e, List.zipIdx_append, List.mem_append] at hx
  rcases hx with hx | hx
  · have lt : x.2 < y.steps.length := by simpa using (List.mem_zipIdx' hx).1
    rw [maskedIn_snoc e lt.le, releasedIn_snoc e lt.le]; exact h x hx
  · obtain rfl : x = (s, y.steps.length) := by simpa using hx
    rw [maskedIn_snoc e le_rfl, releasedIn_snoc e le_rfl]; exact ⟨h1, h2⟩

/-- The open elements of one step, after a released and m masked positions. -/
def ofStep (p : Profile) (h a m : ℕ) (s : Stride) : List Sheaf :=
  (if a = 0 ∧ 0 < a + s.released then [⟨s.d, 1, 0, 0, p.t.val⟩] else []) ++ (if a < a + s.released then [⟨s.d, 2, a, a + s.released, p.f.val + 1⟩] else []) ++
    (List.range' a (min (a + s.released) h - a)).map (⟨s.d, 3, ·, 0, p.t.val⟩) ++ (List.range' m s.masked).map (⟨s.d, 4, ·, 0, 1⟩)
theorem sheaves_eq (y : Tale) (p : Profile) (h : ℕ) :
    y.sheaves p h = ⟨y.first, 0, 0, 0, 2⟩ :: y.steps.zipIdx.flatMap fun s => ofStep p h (y.releasedIn s.2) (y.maskedIn s.2) s.1 := rfl
theorem sheaves_snoc (e : y'.steps = y.steps ++ [s]) (e' : y'.first = y.first) (p : Profile) (h : ℕ) :
    y'.sheaves p h = y.sheaves p h ++ ofStep p h y.released y.masked s := by
  rw [sheaves_eq, sheaves_eq, e', List.cons_append]
  congr 1
  conv_lhs => rw [e]
  rw [List.zipIdx_append, List.flatMap_append]
  congr 1
  · refine List.flatMap_congr fun x hx => ?_
    have lt : x.2 < y.steps.length := by simpa using (List.mem_zipIdx' hx).1
    rw [maskedIn_snoc e lt.le, releasedIn_snoc e lt.le]
  · simp [maskedIn_snoc e le_rfl, releasedIn_snoc e le_rfl, Tale.masked, Tale.released]
theorem countsOf_append (a b : List Sheaf) : countsOf (a ++ b) = ((countsOf a).1 + (countsOf b).1, (countsOf a).2 + (countsOf b).2) := by
  simp [countsOf]
/-- The counts of elements of one kind. -/
def ofKind (z : List Sheaf) (kind : ℕ) : ℕ × ℕ := countsOf (z.filter (·.kind = kind))
theorem ofKind_append (a b : List Sheaf) (k : ℕ) : ofKind (a ++ b) k = ((ofKind a k).1 + (ofKind b k).1, (ofKind a k).2 + (ofKind b k).2) := by
  rw [ofKind, List.filter_append, countsOf_append]; rfl
theorem ofKind_map (l : List ℕ) (d : Bytes) (kind c k : ℕ) : ofKind (l.map (⟨d, kind, ·, 0, c⟩)) k =
    if kind = k then (if OverP k then (0, l.length * c) else (l.length * c, 0)) else (0, 0) := by
  induction l with
  | nil => simp [ofKind, countsOf]
  | cons a l ih =>
    rw [List.map_cons, ← List.singleton_append, ofKind_append, ih]
    by_cases e : kind = k
    · subst e; by_cases o : OverP kind <;> simp [ofKind, countsOf, o, Nat.succ_mul, Nat.add_comm]
    · simp [ofKind, countsOf, e]
theorem ofKind_step (p : Profile) (h a m : ℕ) (s : Stride) : ofKind (ofStep p h a m s) 0 = (0, 0) ∧
    ofKind (ofStep p h a m s) 1 = (if a = 0 ∧ 0 < s.released then p.t.val else 0, 0) ∧
    ofKind (ofStep p h a m s) 2 = (0, if 0 < s.released then p.f.val + 1 else 0) ∧
    ofKind (ofStep p h a m s) 3 = ((min (a + s.released) h - a) * p.t.val, 0) ∧ ofKind (ofStep p h a m s) 4 = (0, s.masked) := by
  simp only [ofStep, ofKind_append, ofKind_map]
  by_cases c : a = 0 <;> by_cases d : 0 < s.released <;> simp [ofKind, countsOf, OverP, c, d]

/-- Counts of all kinds, by induction on the steps. -/
theorem tale_ind {I : Tale → Prop} (y : Tale) (h0 : I { y with steps := [] })
    (hs : ∀ l s, l ++ [s] <+: y.steps → I { y with steps := l } → I { y with steps := l ++ [s] }) : I y := by
  suffices h : ∀ l, l <+: y.steps → I { y with steps := l } from h _ List.prefix_rfl
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => h0
  | append_singleton l s ih => exact fun h => hs l s h (ih ((List.prefix_append ..).trans h))
theorem kinds (y : Tale) (p : Profile) (h : ℕ) : let z := y.sheaves p h
    ofKind z 0 = (2, 0) ∧ ofKind z 1 = (if 0 < y.released then p.t.val else 0, 0) ∧ ofKind z 2 = ofKind (y.sheaves p 0) 2 ∧
    (ofKind z 2).1 = 0 ∧ (ofKind z 2).2 ≤ y.steps.length * (p.f.val + 1) ∧ ofKind z 3 = (min y.released h * p.t.val, 0) ∧ ofKind z 4 = (0, y.masked) ∧
    z.length ≤ 1 + 2 * y.steps.length + y.released + y.masked ∧
    ∀ b ∈ z, b.kind < 5 ∧ (b.kind = 3 → b.position < min y.released h ∧ b.count = p.t.val) ∧ (b.kind = 0 → b.count = 2) ∧
      (b.kind = 1 → b.count = p.t.val ∧ 0 < y.released) := by
  refine tale_ind (I := fun y => let z := y.sheaves p h
    ofKind z 0 = (2, 0) ∧ ofKind z 1 = (if 0 < y.released then p.t.val else 0, 0) ∧ ofKind z 2 = ofKind (y.sheaves p 0) 2 ∧
    (ofKind z 2).1 = 0 ∧ (ofKind z 2).2 ≤ y.steps.length * (p.f.val + 1) ∧ ofKind z 3 = (min y.released h * p.t.val, 0) ∧ ofKind z 4 = (0, y.masked) ∧
    z.length ≤ 1 + 2 * y.steps.length + y.released + y.masked ∧
    ∀ b ∈ z, b.kind < 5 ∧ (b.kind = 3 → b.position < min y.released h ∧ b.count = p.t.val) ∧ (b.kind = 0 → b.count = 2) ∧
      (b.kind = 1 → b.count = p.t.val ∧ 0 < y.released)) y ?_ ?_
  · simp [sheaves_eq, ofKind, countsOf, OverP, Tale.released, Tale.releasedIn, Tale.masked, Tale.maskedIn]
  · intro l s _ ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
    have e : ({ y with steps := l ++ [s] } : Tale).steps = ({ y with steps := l } : Tale).steps ++ [s] := rfl
    generalize hy : ({ y with steps := l } : Tale) = u at *
    have len : ({ y with steps := l ++ [s] } : Tale).steps.length = u.steps.length + 1 := by rw [e, List.length_append]; rfl
    have f : ({ y with steps := l ++ [s] } : Tale).first = u.first := by rw [← hy]
    generalize ({ y with steps := l ++ [s] } : Tale) = v at *
    obtain ⟨b0, b1, b2, b3, b4⟩ := ofKind_step p h u.released u.masked s
    obtain ⟨-, -, c2, -, -⟩ := ofKind_step p 0 u.released u.masked s
    simp only [sheaves_snoc e f, ofKind_append, masked_snoc e, released_snoc e, len, a0, a1, a2, a5, a6, b0, b1, b2, b3, b4, c2] at a3 a4 ⊢
    refine ⟨trivial, ?_, trivial, by simpa using a3, by rw [Nat.succ_mul]; split <;> omega, ?_, trivial, ?_, fun b hb => ?_⟩
    · by_cases c : u.released = 0 <;> by_cases d : 0 < s.released <;> simp [c, d, Nat.pos_of_ne_zero]
    · rw [← Nat.add_mul]; congr 2; omega
    · simp only [ofStep, List.length_append, List.length_map, List.length_range']
      split <;> split <;> simp <;> omega
    · rcases List.mem_append.1 hb with hb | hb
      · have := a8 b hb; omega
      · simp only [ofStep, List.mem_append, List.mem_map, List.mem_range'_1, List.mem_ite_nil_right, List.mem_singleton] at hb
        rcases hb with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp <;> omega

end Refine.FrazilRobust.Proof.Lists
