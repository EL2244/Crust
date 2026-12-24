import Refine.MoulinUnaided.Proof.Program.Stacks
/-! # The sets of rows of a session by number, and their places -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Pl
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Proof.Placing
open _root_.MoulinUnaided.Box (Trit Tn)
variable (k : Kind)

/-- The number of sets, and of those that come first and have fixed places. -/
def nsets : ℕ := match k with | .keygen => 5 | .reshare => 4 | .batch nb => 2 + 16 * nb
def nfixed : ℕ := match k with | .keygen => 4 | .reshare => 3 | .batch nb => 1 + 12 * nb
def tryRows (a j : ℕ) : ℕ × ℕ × (ℕ → RowId) :=
  if j = 0 then (1, 3201, fun _ => .gate (tn a)) else if j = 1 then (1, 120, fun _ => .cell (tn a))
  else (256, 3, fun r => .digit (tn a) (.ofNat _ r))
def setAt (s : ℕ) : ℕ × ℕ × (ℕ → RowId) :=
  if s = nfixed k then (1, 2946, fun _ => .tag) else if nfixed k < s then (429, 1, fun r => .cover (tn (s - nfixed k - 1)) (.ofNat _ r))
  else if k.blocks ≠ 0 then (if s = 0 then (982, 9, fun r => .key (.ofNat _ r)) else tryRows ((s - 1) / 3) ((s - 1) % 3))
  else if s = 0 then (7, 1283, fun r => .tie (.ofNat _ r)) else if s = 1 then (4, 3, fun r => .omega (.ofNat _ r))
  else if k = .reshare then (982, 9, fun r => .key (.ofNat _ r)) else if s = 2 then (1, 2, fun _ => .bits)
  else (512, 8, fun r => .tz (.ofNat _ (r / 2), .ofNat _ r))
def cnt (s : ℕ) : ℕ := (setAt k s).1 * span k (setAt k s).2.1
def gridAt (a : ℕ) : ℕ := 16384 * ((a + 3) / 12) + 1363 * ((a + 3) % 12)
def least (s : ℕ) : ℕ := if k.blocks = 0 ∨ s = 0 then 0 else gridAt ((s - 1) / 3)
/-- The first place of a set with fixed places, and the end of the sets before number s. -/
def start (s : ℕ) : ℕ := if s = 0 then 0 else if k.blocks = 0 then (if s = 1 then 4494 else if s = 2 then 4502 else 4503)
  else gridAt ((s - 1) / 3) + if (s - 1) % 3 = 0 then 0 else if (s - 1) % 3 = 1 then 1067 else 1107
def endOf (s : ℕ) : ℕ := if s = 0 then 0 else start k (min s (nfixed k) - 1) + cnt k (min s (nfixed k) - 1)
/-- The gaps that the other sets before number s take. -/
def gapsTo (s : ℕ) : ℕ := if s ≤ nfixed k then 0 else 2946 / k.c + 429 * (s - nfixed k - 1)

variable {k}
theorem no_tn {a : ℕ} (h : a < 32) : Tn.no (tn a) = a := by simp only [Tn.no, tn, Fin.val_ofNat]; omega
theorem tn_no (i : Tn) : tn (Tn.no i) = i := by
  obtain ⟨⟨b, hb⟩, ⟨j, hj⟩⟩ := i
  simp only [Tn.no, tn, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]; omega
theorem block_tn {nb a : ℕ} (h : a < 4 * nb) (h8 : nb ≤ 8) : (Kind.batch nb).Block (tn a).1 :=
  ⟨nb, rfl, by simp only [tn, Fin.val_ofNat]; omega⟩
theorem setsOf_eq (hk : k.Valid) : setsOf k = (List.range (nsets k)).map (setAt k) := by
  rcases k with _ | nb | _
  · simp [setsOf, setAt, nsets, nfixed, Kind.blocks, List.range_succ]
  · obtain ⟨h1, -⟩ := hk
    have e : ((List.range (4 * nb)).flatMap fun a => [(1, 3201, fun _ => RowId.gate (tn a)), (1, 120, fun _ => .cell (tn a)),
        (256, 3, fun r => .digit (tn a) (.ofNat _ r))]) = (List.range (4 * nb * 3)).map fun g => tryRows (g / 3) (g % 3) :=
      three_each tryRows _
    simp only [setsOf, e, nsets]
    rw [show 2 + 16 * nb = 1 + 4 * nb * 3 + 1 + 4 * nb by ring, List.range_add, List.range_succ, List.range_add]
    simp only [List.map_append, List.map_map, List.range_one, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_assoc]
    refine congrArg₂ _ ?_ (congrArg₂ _ (List.map_congr_left fun g hg => ?_) (congrArg₂ _ ?_ (List.map_congr_left fun g hg => ?_)))
    · rw [setAt, if_neg (by simp only [nfixed]; omega), if_neg (by simp only [nfixed]; omega), if_pos (by simp only [Kind.blocks]; omega),
        if_pos rfl]
    · have := List.mem_range.1 hg
      rw [Function.comp, setAt, if_neg (by simp only [nfixed]; omega), if_neg (by simp only [nfixed]; omega),
        if_pos (by simp only [Kind.blocks]; omega), if_neg (by omega), Nat.add_sub_cancel_left]
    · rw [setAt, if_pos (by simp only [nfixed]; omega)]
    · rw [Function.comp, setAt, if_neg (by simp only [nfixed]; omega), if_pos (by simp only [nfixed]; omega),
        show 1 + 4 * nb * 3 + 1 + g - nfixed (.batch nb) - 1 = g by simp only [nfixed]; omega]
  · simp [setsOf, setAt, nsets, nfixed, Kind.blocks, List.range_succ]
/-- The shapes that a set can have. -/
theorem set_cases (hk : k.Valid) {s : ℕ} (hs : s < nsets k) :
    s = nfixed k ∧ setAt k s = (1, 2946, fun _ => .tag) ∨
    (∃ nb a, k = .batch nb ∧ a < 4 * nb ∧ (s = 2 + 12 * nb + a ∧ setAt k s = (429, 1, fun r => .cover (tn a) (.ofNat _ r)) ∨
      s = 1 + 3 * a ∧ setAt k s = (1, 3201, fun _ => .gate (tn a)) ∨ s = 2 + 3 * a ∧ setAt k s = (1, 120, fun _ => .cell (tn a)) ∨
      s = 3 + 3 * a ∧ setAt k s = (256, 3, fun r => .digit (tn a) (.ofNat _ r)))) ∨
    ((∃ nb, k = .batch nb) ∧ s = 0 ∨ k = .reshare ∧ s = 2) ∧ setAt k s = (982, 9, fun r => .key (.ofNat _ r)) ∨
    k.Deals ∧ (s = 0 ∧ setAt k s = (7, 1283, fun r => .tie (.ofNat _ r)) ∨ s = 1 ∧ setAt k s = (4, 3, fun r => .omega (.ofNat _ r))) ∨
    k = .keygen ∧ (s = 2 ∧ setAt k s = (1, 2, fun _ => .bits) ∨
      s = 3 ∧ setAt k s = (512, 8, fun r => .tz (.ofNat _ (r / 2), .ofNat _ r))) := by
  rcases k with _ | nb | _ <;> simp only [nsets] at hs
  · interval_cases s <;> simp [setAt, nfixed, Kind.blocks, Kind.Deals]
  · obtain ⟨h1, -⟩ := hk
    have b : (Kind.batch nb).blocks ≠ 0 := by simp only [Kind.blocks]; omega
    have f : nfixed (.batch nb) = 1 + 12 * nb := rfl
    by_cases c1 : s = 1 + 12 * nb
    · exact .inl ⟨c1, by rw [setAt, if_pos (f ▸ c1)]⟩
    by_cases c2 : 1 + 12 * nb < s
    · exact .inr (.inl ⟨nb, s - (1 + 12 * nb) - 1, rfl, by omega, .inl ⟨by omega, by rw [setAt, f, if_neg c1, if_pos c2]⟩⟩)
    by_cases c3 : s = 0
    · exact .inr (.inr (.inl ⟨.inl ⟨⟨nb, rfl⟩, c3⟩, by rw [setAt, f, if_neg c1, if_neg c2, if_pos b, if_pos c3]⟩))
    have e : setAt (.batch nb) s = tryRows ((s - 1) / 3) ((s - 1) % 3) := by rw [setAt, f, if_neg c1, if_neg c2, if_pos b, if_neg c3]
    refine .inr (.inl ⟨nb, (s - 1) / 3, rfl, by omega, .inr ?_⟩)
    rw [e, tryRows]
    split_ifs with d1 d2
    exacts [.inl ⟨by omega, rfl⟩, .inr (.inl ⟨by omega, rfl⟩), .inr (.inr ⟨by omega, rfl⟩)]
  · interval_cases s <;> simp [setAt, nfixed, Kind.blocks, Kind.Deals]

theorem set_rows (hk : k.Valid) {s : ℕ} (hs : s < nsets k) : let x := setAt k s
    (∀ r < x.1, (x.2.2 r).Uses k ∧ (x.2.2 r).size = x.2.1) ∧ (∀ r < x.1, ∀ r' < x.1, x.2.2 r = x.2.2 r' → r = r') ∧
      0 < x.1 ∧ 0 < x.2.1 ∧ x.1 * x.2.1 < 2 ^ 20 := by
  intro x
  rcases set_cases hk hs with ⟨-, e⟩ | ⟨nb, a, rfl, ha, ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ | ⟨h, e⟩ | ⟨h, ⟨-, e⟩ | ⟨-, e⟩⟩ |
    ⟨h, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> rw [show x = _ from e] <;> dsimp only <;>
  refine ⟨fun r _ => ⟨?_, rfl⟩, fun r hr r' hr' q => ?_, by decide, by decide, by decide⟩ <;>
  first
    | omega | trivial | exact block_tn ha hk.2 | exact h
    | (rcases h with ⟨⟨_, rfl⟩, -⟩ | ⟨rfl, -⟩ <;> simp [RowId.Uses])
    | (simp only [RowId.cover.injEq, RowId.digit.injEq, RowId.key.injEq, RowId.tie.injEq, RowId.omega.injEq, RowId.tz.injEq,
        Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat, true_and] at q; omega)
/-- The number of the set that holds a row, and the row's number in it. -/
def setNo (k : Kind) : RowId → ℕ × ℕ
  | .tag => (nfixed k, 0) | .key b => (if k = .reshare then 2 else 0, b) | .tie g => (0, g) | .omega g => (1, g) | .bits => (2, 0)
  | .tz x => (3, 2 * x.1 + x.2) | .gate i => (1 + 3 * Tn.no i, 0) | .cell i => (2 + 3 * Tn.no i, 0)
  | .digit i g => (3 + 3 * Tn.no i, g) | .cover i g => (nfixed k + 1 + Tn.no i, g)
theorem setNo_at (hk : k.Valid) {s : ℕ} (hs : s < nsets k) (r : ℕ) : (setNo k ((setAt k s).2.2 r)).1 = s := by
  rcases set_cases hk hs with ⟨h, e⟩ | ⟨nb, a, rfl, ha, ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩⟩ | ⟨⟨⟨_, rfl⟩, h⟩ | ⟨rfl, h⟩, e⟩ |
    ⟨-, ⟨h, e⟩ | ⟨h, e⟩⟩ | ⟨-, ⟨h, e⟩ | ⟨h, e⟩⟩ <;> rw [e] <;> simp only [setNo, nfixed, reduceCtorEq, if_true, if_false] <;>
  first | omega | exact h.symm | (rw [no_tn (by have := hk.2; omega)]; omega)
theorem at_try {nb a j : ℕ} (ha : a < 4 * nb) (hj : j < 3) : setAt (.batch nb) (1 + j + 3 * a) = tryRows a j := by
  rw [setAt, if_neg (by simp only [nfixed]; omega), if_neg (by simp only [nfixed]; omega),
    if_pos (by simp only [Kind.blocks]; omega), if_neg (by omega), show (1 + j + 3 * a - 1) / 3 = a by omega,
    show (1 + j + 3 * a - 1) % 3 = j by omega]
theorem row_in_set (hk : k.Valid) {r : RowId} (hr : r.Uses k) :
    (setNo k r).1 < nsets k ∧ (setNo k r).2 < (setAt k (setNo k r).1).1 ∧ (setAt k (setNo k r).1).2.2 (setNo k r).2 = r := by
  rcases r with _ | b | g | g | _ | ⟨x, y⟩ | i | i | ⟨i, g⟩ | ⟨i, g⟩ <;> simp only [RowId.Uses] at hr
  · refine ⟨by cases k <;> simp only [setNo, nfixed, nsets] <;> omega, ?_⟩
    simp [setNo, setAt]
  · rcases k with _ | nb | _
    · exact absurd rfl hr
    · have := hk.1
      have e : setAt (.batch nb) 0 = (982, 9, fun r => .key (.ofNat _ r)) := by
        rw [setAt, if_neg (by simp only [nfixed]; omega), if_neg (by simp only [nfixed]; omega),
          if_pos (by simp only [Kind.blocks]; omega), if_pos rfl]
      simp only [setNo, reduceCtorEq, if_false, e, nsets]
      exact ⟨by omega, b.isLt, by simp⟩
    · simp [setNo, setAt, nsets, nfixed, Kind.blocks]
  iterate 2 rcases hr with rfl | rfl <;> simp [setNo, setAt, nsets, nfixed, Kind.blocks]
  · subst hr; simp [setNo, setAt, nsets, nfixed, Kind.blocks]
  · subst hr; simp [setNo, setAt, nsets, nfixed, Kind.blocks, Fin.ext_iff]; omega
  all_goals obtain ⟨nb, rfl, hb⟩ := id hr; have lt := tn_lt hr
  · have e := at_try lt (j := 0) (by decide)
    simp only [setNo, nsets, show setAt (.batch nb) (1 + 3 * Tn.no i) = _ from e, tryRows, tn_no]
    exact ⟨by omega, by simp⟩
  · have e := at_try lt (j := 1) (by decide)
    simp only [setNo, nsets, show setAt (.batch nb) (2 + 3 * Tn.no i) = _ from e, tryRows, tn_no]
    exact ⟨by omega, by simp⟩
  · have e := at_try lt (j := 2) (by decide)
    simp only [setNo, nsets, show setAt (.batch nb) (3 + 3 * Tn.no i) = _ from e, tryRows, tn_no]
    exact ⟨by omega, by simp⟩
  · have e : setAt (.batch nb) (nfixed (.batch nb) + 1 + Tn.no i) = (429, 1, fun r => .cover i (.ofNat _ r)) := by
      rw [setAt, if_neg (by omega), if_pos (by omega), show nfixed (.batch nb) + 1 + Tn.no i - nfixed (.batch nb) - 1 = Tn.no i by omega,
        tn_no]
    simp only [setNo, e]
    exact ⟨by simp only [nsets, nfixed]; omega, by simp⟩

/-! ## Places -/
theorem fixed_lt (hk : k.Valid) : 0 < nfixed k ∧ nfixed k < nsets k ∧ nsets k ≤ 130 ∧ nsets k = nfixed k + 1 + 4 * k.blocks := by
  rcases k with _ | nb | _ <;> simp only [nfixed, nsets, Kind.blocks, Kind.Valid] at hk ⊢ <;> first | omega | decide
theorem key_facts {nb : ℕ} (h : 1 ≤ nb) : start (.batch nb) 0 = 0 ∧ cnt (.batch nb) 0 = 2946 ∧ least (.batch nb) 0 = 0 := by
  refine ⟨rfl, ?_, by simp [least]⟩
  rw [cnt, setAt, if_neg (by simp only [nfixed]; omega), if_neg (by simp only [nfixed]; omega),
    if_pos (by simp only [Kind.blocks]; omega), if_pos rfl]; simp [span, Kind.c]
theorem try_facts {nb a j : ℕ} (ha : a < 4 * nb) (hj : j < 3) : let s := 1 + j + 3 * a
    start (.batch nb) s = gridAt a + (if j = 0 then 0 else if j = 1 then 1067 else 1107) ∧
      cnt (.batch nb) s = (if j = 0 then 1067 else if j = 1 then 40 else 256) ∧ least (.batch nb) s = gridAt a := by
  have b : ¬ (Kind.batch nb).blocks = 0 := by simp only [Kind.blocks]; omega
  have e1 : (1 + j + 3 * a - 1) / 3 = a := by omega
  have e2 : (1 + j + 3 * a - 1) % 3 = j := by omega
  refine ⟨by rw [start, if_neg (by omega), if_neg b, e1, e2], ?_, by rw [least, if_neg (by omega), e1]⟩
  rw [cnt, at_try ha hj]; interval_cases j <;> simp [tryRows, span, Kind.c]
theorem try_form {nb s : ℕ} (h0 : s ≠ 0) (hs : s < nfixed (.batch nb)) : ∃ a < 4 * nb, ∃ j < 3, s = 1 + j + 3 * a :=
  ⟨(s - 1) / 3, by simp only [nfixed] at hs; omega, (s - 1) % 3, by omega, by omega⟩
theorem make_sets : cnt .keygen 0 = 4494 ∧ cnt .keygen 1 = 8 ∧ cnt .keygen 2 = 1 ∧ cnt .keygen 3 = 2048 ∧
    cnt .reshare 0 = 4494 ∧ cnt .reshare 1 = 8 ∧ cnt .reshare 2 = 4910 := by simp [cnt, setAt, nfixed, span, Kind.c, Kind.blocks]
theorem make_starts : start .keygen 0 = 0 ∧ start .keygen 1 = 4494 ∧ start .keygen 2 = 4502 ∧ start .keygen 3 = 4503 ∧
    start .reshare 0 = 0 ∧ start .reshare 1 = 4494 ∧ start .reshare 2 = 4502 := by simp [start, Kind.blocks]
theorem cnt_spare {s : ℕ} (h : nfixed k ≤ s) : cnt k s = if s = nfixed k then 2946 / k.c else 429 := by
  unfold cnt setAt span
  by_cases e : s = nfixed k
  · rw [if_pos e, if_pos e]; rcases c_cases k with c | c <;> simp [c]
  · rw [if_neg e, if_neg e, if_pos (by omega)]; rcases c_cases k with c | c <;> simp [c]
theorem fixed_step (hk : k.Valid) {s : ℕ} (hs : s < nfixed k) : start k s = max (endOf k s) (least k s) ∧
    endOf k (s + 1) = start k s + cnt k s ∧ 0 < cnt k s ∧ endOf k (s + 1) < 2 ^ 20 := by
  have e : endOf k (s + 1) = start k s + cnt k s := by
    rw [endOf, if_neg (by omega), min_eq_left (by omega), Nat.add_sub_cancel]
  rw [e, endOf, min_eq_left hs.le]
  have m := make_sets
  rcases k with _ | nb | _
  · simp only [nfixed] at hs; interval_cases s <;> simp [start, least, Kind.blocks, m]
  · obtain ⟨h1, h8⟩ := hk
    have k0 := key_facts h1
    by_cases z : s = 0
    · subst z; simp [k0]
    obtain ⟨a, ha, j, hj, rfl⟩ := try_form z hs
    obtain ⟨f1, f2, f3⟩ := try_facts ha hj
    rw [if_neg z, f1, f2, f3]
    have g : gridAt a < 2 ^ 17 := by unfold gridAt; omega
    by_cases j0 : j = 0
    · subst j0
      by_cases a0 : a = 0
      · subst a0; simp [k0, gridAt]
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨p1, p2, -⟩ := try_facts (nb := nb) (a := a) (j := 2) (by omega) (by decide)
      rw [show 1 + 0 + 3 * (a + 1) - 1 = 1 + 2 + 3 * a by omega, p1, p2]
      simp only [gridAt] at g ⊢; simp; omega
    · obtain ⟨p1, p2, -⟩ := try_facts ha (j := j - 1) (by omega)
      rw [show 1 + j + 3 * a - 1 = 1 + (j - 1) + 3 * a by omega, p1, p2]
      interval_cases j <;> simp at j0 ⊢ <;> omega
  · simp only [nfixed] at hs; interval_cases s <;> simp [start, least, Kind.blocks, m]
theorem end_step {s : ℕ} (hk : k.Valid) (h : nfixed k ≤ s) : endOf k (s + 1) = endOf k s := by
  have := fixed_lt hk
  rw [endOf, endOf, if_neg (by omega), if_neg (by omega), min_eq_right (by omega), min_eq_right h]
theorem end_last (hk : k.Valid) : (endOf k (nsets k) + 16384 - 1) / 16384 = k.full + 1 := by
  have f := fixed_lt hk
  rw [endOf, if_neg (by omega), min_eq_right f.2.1.le]
  have m := make_sets; have m' := make_starts
  rcases k with _ | nb | _
  · rw [show nfixed .keygen - 1 = 3 from rfl, m'.2.2.2.1, m.2.2.2.1]; decide +kernel
  · obtain ⟨h1, h8⟩ := hk
    obtain ⟨p1, p2, -⟩ := try_facts (nb := nb) (a := 4 * nb - 1) (j := 2) (by omega) (by decide)
    rw [if_neg (by decide), if_neg (by decide)] at p1 p2
    rw [show nfixed (.batch nb) - 1 = 1 + 2 + 3 * (4 * nb - 1) by simp only [nfixed]; omega, p1, p2]
    simp only [gridAt, Kind.full, Kind.blocks]; omega
  · rw [show nfixed .reshare - 1 = 2 from rfl, m'.2.2.2.2.2.2, m.2.2.2.2.2.2]; decide +kernel
theorem main_iff_fixed (hk : k.Valid) (v : ℕ) : Main k v ↔ ∃ s < nfixed k, start k s ≤ v ∧ v < start k s + cnt k s := by
  have m := make_sets; have m' := make_starts
  rcases k with _ | nb | _
  · refine ⟨fun h => ?_, fun ⟨s, hs, h⟩ => ?_⟩
    · have h : v < 6551 := h
      exact if a : v < 4494 then ⟨0, by decide, by omega⟩ else if b : v < 4502 then ⟨1, by decide, by omega⟩
        else if c : v < 4503 then ⟨2, by decide, by omega⟩ else ⟨3, by decide, by omega⟩
    · have hs : s < 4 := hs
      show v < 6551
      interval_cases s <;> omega
  · obtain ⟨h1, h8⟩ := id hk
    have k0 := key_facts h1
    constructor
    · intro h
      by_cases a : v < 2946
      · exact ⟨0, by simp only [nfixed]; omega, by omega⟩
      obtain ⟨b1, b2, b3⟩ := h.resolve_left a
      have d := Nat.div_add_mod v 16384; have d' := Nat.div_add_mod (v % 16384) 1363
      have m := Nat.mod_lt (v % 16384) (show 0 < 1363 by norm_num)
      have σ : v % 16384 / 1363 < 12 := by omega
      generalize v / 16384 = s at *; generalize v % 16384 % 1363 = o at *; generalize v % 16384 / 1363 = z at *
      obtain ⟨j, hj, ej⟩ : ∃ j < 3, j = if o < 1067 then 0 else if o < 1107 then 1 else 2 := ⟨_, by split_ifs <;> decide, rfl⟩
      obtain ⟨p1, p2, -⟩ := try_facts (nb := nb) (a := 12 * s + z - 3) (by omega) hj
      refine ⟨1 + j + 3 * (12 * s + z - 3), by simp only [nfixed]; omega, ?_⟩
      rw [p1, p2, gridAt, show 12 * s + z - 3 + 3 = 12 * s + z by omega, show (12 * s + z) / 12 = s by omega,
        show (12 * s + z) % 12 = z by omega]
      split_ifs at ej ⊢ <;> omega
    · rintro ⟨s, hs, l1, l2⟩
      by_cases z : s = 0
      · subst z; exact .inl (by omega)
      obtain ⟨a, ha, j, hj, rfl⟩ := try_form z hs
      obtain ⟨f1, f2, -⟩ := try_facts ha hj
      rw [f1] at l1 l2; rw [f2] at l2
      have m := (main_try (nb := nb) (o := v - gridAt a) (tn a) (by split_ifs at l2 <;> omega)
        (by simp only [tn, Fin.val_ofNat]; omega)).1
      rwa [Tn.start, no_tn (by omega), ← gridAt, Nat.add_sub_cancel' (by omega)] at m
  · refine ⟨fun h => ?_, fun ⟨s, hs, h⟩ => ?_⟩
    · have h : v < 9412 := h
      exact if a : v < 4494 then ⟨0, by decide, by omega⟩ else if b : v < 4502 then ⟨1, by decide, by omega⟩
        else ⟨2, by decide, by omega⟩
    · have hs : s < 3 := hs
      show v < 9412
      interval_cases s <;> omega
theorem gaps_step {s : ℕ} (h : nfixed k ≤ s) : gapsTo k (s + 1) = gapsTo k s + cnt k s ∧ 0 < cnt k s := by
  rw [cnt_spare h]; unfold gapsTo
  rcases c_cases k with c | c <;> rw [c] <;> split_ifs <;> omega
theorem gaps_last (hk : k.Valid) : gapsTo k (nsets k) = k.rowed := by
  have := fixed_lt hk
  rw [gapsTo, if_neg (by omega), Kind.rowed]; omega
/-- The places of set number s. -/
def placeAt (k : Kind) (s i : ℕ) : ℕ := if s < nfixed k then start k s + i else k.gap (gapsTo k s + i)
theorem rowAt_place (hk : k.Valid) {s : ℕ} (hs : s < nsets k) {i : ℕ} (hi : i < cnt k s) :
    k.rowAt ((setAt k s).2.2 (i / span k (setAt k s).2.1)) (i % span k (setAt k s).2.1) = placeAt k s i := by
  have f := fixed_lt hk
  unfold cnt at hi
  unfold placeAt
  rcases set_cases hk hs with ⟨h, e⟩ | ⟨nb, a, rfl, ha, ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩⟩ | ⟨⟨⟨_, rfl⟩, h⟩ | ⟨rfl, h⟩, e⟩ |
    ⟨rfl | rfl, ⟨h, e⟩ | ⟨h, e⟩⟩ | ⟨rfl, ⟨h, e⟩ | ⟨h, e⟩⟩ <;> rw [e] at hi ⊢ <;> dsimp only at hi ⊢
  · rw [if_neg (by omega), gapsTo, if_pos h.le, Nat.mod_eq_of_lt (by omega), zero_add]; rfl
  · have := hk.2
    rw [if_neg (by simp only [nfixed]; omega), gapsTo, if_neg (by simp only [nfixed]; omega)]
    simp only [Kind.rowAt, nfixed, span, Kind.c, Fin.val_ofNat, no_tn (show a < 32 by omega)] at hi ⊢
    congr 1; omega
  all_goals subst h; rw [if_pos (by simp only [nfixed]; omega)]
  · rw [show start _ (1 + 3 * a) = _ from (try_facts ha (j := 0) (by decide)).1]
    simp only [Kind.rowAt, Tn.start, no_tn (show a < 32 by have := hk.2; omega), gridAt, span, Kind.c, if_true] at hi ⊢; omega
  · rw [show start _ (2 + 3 * a) = _ from (try_facts ha (j := 1) (by decide)).1, if_neg (by decide)]
    simp only [Kind.rowAt, Tn.start, no_tn (show a < 32 by have := hk.2; omega), gridAt, span, Kind.c, if_true] at hi ⊢; omega
  · rw [show start _ (3 + 3 * a) = _ from (try_facts ha (j := 2) (by decide)).1, if_neg (by decide), if_neg (by decide)]
    simp only [Kind.rowAt, Tn.start, no_tn (show a < 32 by have := hk.2; omega), gridAt, span, Kind.c, Fin.val_ofNat] at hi ⊢; omega
  · rw [(key_facts hk.1).1]
    simp only [Kind.rowAt, span, Kind.c, Fin.val_ofNat, reduceCtorEq, if_false] at hi ⊢; omega
  all_goals
    have m := make_starts
    simp only [Kind.rowAt, span, Kind.c, Fin.val_ofNat, if_true, m] at hi ⊢; omega
theorem gap_mono (hk : k.Valid) : StrictMono k.gap := by
  refine strictMono_nat_of_lt_succ fun w => ?_
  rcases k with _ | nb | _
  · simp only [Kind.gap]; omega
  · have a := gap_batch nb w; have b := gap_batch nb (w + 1)
    obtain ⟨h1, h2⟩ := hk
    revert a b
    generalize (Kind.batch nb).gap w = g; generalize (Kind.batch nb).gap (w + 1) = g'
    interval_cases nb <;> omega
  · simp only [Kind.gap]; omega
theorem gap_lt (hk : k.Valid) (w : ℕ) : k.gap w < 16384 * k.stacks ↔ w < k.gaps + 16384 * k.covers := by
  rcases k with _ | nb | _
  · simp only [Kind.gap, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.blocks, Kind.c]; omega
  · have a := gap_batch nb w
    obtain ⟨h1, h2⟩ := hk
    revert a
    generalize (Kind.batch nb).gap w = g
    simp only [Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.blocks, Kind.c]
    interval_cases nb <;> omega
  · simp only [Kind.gap, Kind.gaps, Kind.covers, Kind.rowed, Kind.stacks, Kind.full, Kind.blocks, Kind.c]; omega
theorem not_main_iff (hk : k.Valid) (v : ℕ) : ¬ Main k v ↔ ∃ w, k.gap w = v :=
  ⟨fun h => ⟨_, gap_ungap hk h⟩, by rintro ⟨w, rfl⟩; exact (gap_facts hk w).1⟩
/-- The places that rows take. -/
def Rowed (k : Kind) (v : ℕ) : Prop := Main k v ∨ ∃ w < k.rowed, k.gap w = v
theorem rowed_ends (hk : k.Valid) : (∀ v, Rowed k v → v < 16384 * k.stacks) ∧ ∃ v, Rowed k v ∧ 16384 * (k.stacks - 1) ≤ v := by
  have z := sizes hk
  refine ⟨?_, ?_⟩
  · rintro v (h | ⟨w, hw, rfl⟩)
    · obtain ⟨r, u, hr, hu, rfl, -⟩ := main_row hk h
      have := (row_lane hk hr hu (j := 0) ⟨by omega, fun _ => by omega⟩).1
      omega
    · exact (gap_lt hk w).2 (by omega)
  · by_cases c : k.covers = 0
    · refine ⟨16384 * k.full, .inl ?_, by rw [Kind.stacks, c]; rfl⟩
      rcases k with _ | nb | _ <;> simp only [Main, Kind.full, Kind.blocks, Kind.Valid] at hk ⊢ <;> omega
    · refine ⟨k.gap (k.rowed - 1), .inr ⟨_, ?_, rfl⟩, ?_⟩
      · unfold Kind.covers at c; omega
      · rcases ten hk with h | h | h | h | h | h | h | h | h | h <;> subst h <;> revert c <;> decide +kernel
end Refine.MoulinUnaided.Prog.Pl
