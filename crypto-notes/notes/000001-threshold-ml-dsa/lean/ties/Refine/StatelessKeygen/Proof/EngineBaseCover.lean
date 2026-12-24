import Refine.StatelessKeygen.Proof.Extension
/-! # Claims of a prover, and covers -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii)
open Refine.Nunatak (Rule)

/-- The number of a prover's claims. -/
def claimCount (ws : List Window) (h : ℕ) : ℕ := ((products ws).filter (h ∈ ·.1.1.parties)).length
theorem claims_c (R γ ws h) : (claims R γ ws h).c = max 1 (Nat.clog 2 (claimCount ws h)) := rfl
theorem claimCount_eq (ws : List Window) (h : ℕ) :
    claimCount ws h = ((ws.filter (h ∈ ·.parties)).map fun w => w.hi - w.lo).sum := by
  have e : claimCount ws h = (ws.flatMap fun w => w.places.map (w, ·)).countP (h ∈ ·.1.parties) := by
    rw [claimCount, products, ← List.countP_eq_length_filter]
    conv_rhs => rw [← List.zipIdx_map_fst 1 (ws.flatMap _), List.countP_map]
    rfl
  rw [e]
  clear e
  induction ws with
  | nil => rfl
  | cons w l ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map]
    by_cases c : h ∈ w.parties
    · rw [List.filter_cons_of_pos (by simpa using c), List.map_cons, List.sum_cons, List.countP_eq_length.2 (by simp [c])]
      simp [Window.places]
    · rw [List.filter_cons_of_neg (by simpa using c), List.countP_eq_zero.2 (by simp [c]), Nat.zero_add]

/-! ## A cover, read window by window -/

/-- The products that the windows take, each with its round. -/
def swept (ws : List Window) : List (ℕ × ℕ) := ws.flatMap fun w => w.places.map (w.round, ·)
/-- The products from place a of round s on, in rounds of N. -/
def owed (N s a : ℕ) : List (ℕ × ℕ) :=
  if s = 0 then (List.range' a (N - a)).map (0, ·) ++ (List.range' 0 N).map (1, ·)
  else if s = 1 then (List.range' a (N - a)).map (1, ·) else []
/-- The test of the crate, from place a of round s on. -/
def Scans (N : ℕ) : ℕ → ℕ → List Window → Prop
  | s, _, [] => s = 2
  | s, a, w :: l => s < 2 ∧ w.round = s ∧ w.lo = a ∧ w.Sound ∧ if w.hi = N then Scans N (s + 1) 0 l else Scans N s w.hi l
theorem left_head {N s : ℕ} (a : ℕ) (hs : s < 2) : owed N s a = (List.range' a (N - a)).map (s, ·) ++ owed N (s + 1) 0 := by
  interval_cases s <;> simp [owed]
theorem mem_left {N s a : ℕ} {x : ℕ × ℕ} (h : x ∈ owed N s a) : x.1 < 2 ∧ x.2 < N := by
  unfold owed at h
  split_ifs at h
  · simp only [List.mem_append, List.mem_map, List.mem_range'_1] at h
    rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> constructor <;> dsimp only <;> omega
  · simp only [List.mem_map, List.mem_range'_1] at h
    obtain ⟨i, hi, rfl⟩ := h
    constructor <;> dsimp only <;> omega
  · simp at h
theorem not_scans {N s : ℕ} (hs : s < 2) : ∀ (l : List Window) (a : ℕ), N < a → ¬ Scans N s a l
  | [], _, _ => fun h => by simp only [Scans] at h; omega
  | w :: l, a, ha => fun ⟨_, _, e, so, h⟩ => by
    have := so.1
    rw [if_neg (by omega)] at h
    exact not_scans hs l _ (by omega) h
theorem last_swept {ws : List Window} {w : Window} (hw : w ∈ ws) (h : w.lo < w.hi) : (w.round, w.hi - 1) ∈ swept ws :=
  List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨w.hi - 1, by simp only [Window.places, List.mem_range'_1]; omega, rfl⟩⟩
theorem scans_iff {N : ℕ} : ∀ (l : List Window) (s a : ℕ), s ≤ 2 → a < N →
    (Scans N s a l ↔ (∀ w ∈ l, w.Sound) ∧ swept l = owed N s a)
  | [], s, a, hs, ha => by
    simp only [Scans, swept, List.flatMap_nil, List.not_mem_nil, false_imp_iff, implies_true, true_and]
    refine ⟨fun e => by simp [owed, e], fun e => ?_⟩
    by_contra c
    have := congrArg List.length e
    rw [left_head a (by omega)] at this
    simp at this; omega
  | w :: l, s, a, hs, ha => by
    have cons : swept (w :: l) = (List.range' w.lo (w.hi - w.lo)).map (w.round, ·) ++ swept l := rfl
    have split (h1 : a < w.hi) (h2 : w.hi ≤ N) (h : s < 2) : owed N s a = (List.range' a (w.hi - a)).map (s, ·) ++
        if w.hi = N then owed N (s + 1) 0 else owed N s w.hi := by
      split_ifs with c
      · rw [left_head a h, c]
      · rw [left_head a h, left_head w.hi h, ← List.append_assoc, ← List.map_append,
          show N - a = (w.hi - a) + (N - w.hi) by omega, ← List.range'_append_1, show a + (w.hi - a) = w.hi by omega]
    constructor
    · rintro ⟨h, e1, e2, so, rest⟩
      have lt := so.1
      have le : w.hi ≤ N := by
        by_contra c
        rw [if_neg (by omega)] at rest
        exact not_scans h l _ (by omega) rest
      rw [cons, split (by omega) le h, e1, e2]
      split_ifs at rest ⊢ with c
      · obtain ⟨r1, r2⟩ := (scans_iff l _ _ (by omega) (by omega)).1 rest
        exact ⟨List.forall_mem_cons.2 ⟨so, r1⟩, by rw [r2]⟩
      · obtain ⟨r1, r2⟩ := (scans_iff l _ _ hs (by omega)).1 rest
        exact ⟨List.forall_mem_cons.2 ⟨so, r1⟩, by rw [r2]⟩
    · rintro ⟨all, e⟩
      obtain ⟨so, r1⟩ := List.forall_mem_cons.1 all
      have lt := so.1
      have m := last_swept (ws := w :: l) (List.mem_cons_self ..) lt
      rw [e] at m
      have le : w.hi ≤ N := by have := (mem_left m).2; dsimp only at this; omega
      have h : s < 2 := by
        by_contra c
        rw [owed, if_neg (by omega), if_neg (by omega)] at m
        simp at m
      have hd := congrArg List.head? e
      rw [cons, left_head a h, show w.hi - w.lo = (w.hi - w.lo - 1) + 1 by omega, show N - a = (N - a - 1) + 1 by omega] at hd
      simp only [List.range'_succ, List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hd
      rw [cons, split (by omega) le h, hd.1, hd.2, List.append_cancel_left_eq] at e
      refine ⟨h, hd.1, hd.2, so, ?_⟩
      split_ifs at e ⊢ with c
      · exact (scans_iff l _ _ (by omega) (by omega)).2 ⟨r1, e⟩
      · exact (scans_iff l _ _ hs (by omega)).2 ⟨r1, e⟩
theorem left_start (N : ℕ) : owed N 0 0 = first N (0, ·) ++ first N (1, ·) := by
  rw [owed, if_pos rfl, first, first, List.range_eq_range', Nat.sub_zero]
theorem cover_iff (ws : List Window) : Cover ws ↔ Scans 5635 0 0 ws := by
  rw [scans_iff ws 0 0 (by omega) (by omega), left_start]; rfl
theorem Cover.window {ws : List Window} (c : Cover ws) {w : Window} (hw : w ∈ ws) : w.Sound ∧ w.round < 2 ∧ w.hi ≤ 5635 := by
  have so := c.1 w hw
  have m := last_swept hw so.1
  rw [show swept ws = _ from c.2, ← left_start] at m
  have := mem_left m
  exact ⟨so, this.1, by have := this.2; dsimp only at this; omega⟩
theorem Cover.products_length {ws : List Window} (c : Cover ws) : (products ws).length = 11270 := by
  have := congrArg List.length c.2
  simp only [List.length_append, first_length, List.length_flatMap, List.length_map] at this
  simp only [products, List.length_zipIdx, List.length_flatMap, List.length_map, this]
theorem Cover.claimCount_le {ws : List Window} (c : Cover ws) (h : ℕ) : claimCount ws h ≤ 11270 :=
  c.products_length ▸ List.length_filter_le _ _
theorem Cover.levels_le {ws : List Window} (c : Cover ws) (h : ℕ) : max 1 (Nat.clog 2 (claimCount ws h)) ≤ 14 :=
  max_le (by omega) (Nat.clog_le_of_le_pow ((c.claimCount_le h).trans (by norm_num)))
theorem mem_provers {ws : List Window} {h : ℕ} : h ∈ provers ws ↔ h < 4 ∧ ∃ w ∈ ws, h ∈ w.parties := by simp [provers]
theorem Cover.ne_nil {l : List engine.Window} (c : Cover (l.map toWindow)) : provers (l.map toWindow) ≠ [] := by
  match l, c with
  | [], c => have := c.products_length; simp [products] at this
  | w :: l, c =>
    obtain ⟨a, b, d, e⟩ := List.length_eq_three.1 (show w.parties.val.length = 3 from w.parties.property)
    have m : a.val ∈ (toWindow w).parties := by simp [toWindow, nats, e]
    exact List.ne_nil_of_mem (mem_provers.2 ⟨(c.1 _ (by simp)).2.2 _ m, _, by simp, m⟩)
theorem claimCount_pos {ws : List Window} (s : ∀ w ∈ ws, w.Sound) (h : ℕ) : 0 < claimCount ws h ↔ h ∈ provers ws := by
  rw [claimCount, List.length_pos_iff_exists_mem, mem_provers]
  constructor
  · rintro ⟨⟨⟨w, i⟩, n⟩, hx⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    have : (w, i) ∈ ws.flatMap fun w => w.places.map (w, ·) := List.fst_mem_of_mem_zipIdx h1
    obtain ⟨v, hv, m⟩ := List.mem_flatMap.1 this
    obtain ⟨_, _, e⟩ := List.mem_map.1 m
    obtain rfl : v = w := congrArg Prod.fst e
    have h3 : h ∈ v.parties := by simpa using h2
    exact ⟨(s v hv).2.2 h h3, v, hv, h3⟩
  · rintro ⟨_, w, hw, m⟩
    have : (w, w.lo) ∈ ws.flatMap fun w => w.places.map (w, ·) := List.mem_flatMap.2 ⟨w, hw, List.mem_map.2
      ⟨w.lo, by have := (s w hw).1; simp only [Window.places, List.mem_range'_1]; omega, rfl⟩⟩
    rw [← List.zipIdx_map_fst 1 (ws.flatMap _)] at this
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this
    exact ⟨x, List.mem_filter.2 ⟨hx, by rw [e]; simpa using m⟩⟩

end Refine.StatelessKeygen
