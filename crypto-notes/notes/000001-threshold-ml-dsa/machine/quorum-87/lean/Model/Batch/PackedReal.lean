import Model.Batch.PackedCommit
import Model.Batch.IndexLevels
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys MM.Index

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι]

namespace Real
open Lay Task
attribute [local instance] Semiring.natCast Ring.intCast
variable (T : Task)

/-- The round of masked relation i. -/
def rm (i : Nat) : Nat :=
  if T.R + i < T.st 5 then 4 else if T.R + i < T.st 6 then 5 else if T.R + i < T.st 7 then 6 else if T.R + i < T.st 8 then 7
  else if T.R + i < T.st 9 then 8 else if T.R + i < T.st 10 then 9 else 10

/-- A form of coin ι. -/
def fm (ι : Nat) (a : CF) : Form F := (a.1.map fun t => ((t.1 : F), .res (T.pmNo t.2.rnd (T.glob ι t.2))), (a.2 : F))
def fms (ι : Nat) (l : List Prd) : List (Form F × Form F) := l.map fun p => (fm T ι p.1, fm T ι p.2)
def one (a : Atom) : Form F := ([(1, a)], 0)
def part (p : Nat) : Lighter.Part := if T.first p then Lighter.row87p.p1 else Lighter.row87p.p2
/-- Nine signs with the weights w / 4; beyond w the weight is 0, on run 0. -/
def wsg (w : List Int) (p : Nat) : List (F × Nat) :=
  (List.range 9).map fun e => (((w.getD e 0 : Int) : F) * (4 : F)⁻¹, T.src (if e < w.length then e else 0) p)
def sms (t p : Nat) : List (F × Nat) :=
  if t = 0 then wsg T ((part T p).rows.getD 0 []) p
  else if t = 1 then (List.range 4).map fun e => (1, T.src (T.nrun p - 5 + e) p) else [(1, T.src (T.nrun p - 1) p)]

def spec (r : Task.Rel) : RelSpec F :=
  match r with
  | .sm t p => ⟨sms T t p, [], ([], 0)⟩
  | .bits n => ⟨[((2 : F)⁻¹, 5600 * T.c + n)], [], ([], (2 : F)⁻¹)⟩
  | .en p => ⟨wsg T (part T p).a p, [(one (.res (T.b * 0 + p)), one (.res (T.b * 1 + p)))], ([], 0)⟩
  | .nonce p => ⟨[], [(one (.res (T.b * 2 + p)), ((List.range (T.nu p)).map fun u =>
      ((((part T p).mix (256 * T.uOf p) (256 * u) : Int) : F), .mres (T.mate p u)), 0))], ([], 0)⟩
  | .coin n ι x => ⟨[], fms T ι (prog n x), ([], 0)⟩
  | .last ι c x => ⟨[], fms T ι (final c x).1, fm T ι (final c x).2⟩

open Classical in
/-- The relation that is value j of round n. -/
noncomputable def at' (n j : Nat) : RelSpec F :=
  if h : ∃ r : Task.Rel, r.ok T ∧ r.round = n ∧ r.num T = j then spec T (Classical.choose h) else Layout.none'
def jOf (i : Nat) : Nat := T.R + i - T.st (rm T i) + if rm T i = 5 ∨ rm T i = 6 then T.b else 0

variable {T}

theorem rm_pm {n j : Nat} (h : T.IsMasked n j) : T.pmNo n j < PM T ∧ rm T (T.pmNo n j) = n := by
  have a := T.pmNo_lt h
  have s := T.st_vals
  have h4 := h.1
  have h10 := h.2.1
  refine ⟨a.2.2, ?_⟩
  have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  unfold rm
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd] at a <;> repeat' split
  all_goals omega

variable {L : Layout F E ι T} (hrm : L.rm = rm T)
include hrm

theorem fm_ok {ι' n : Nat} (hι : ι' < T.G) {a : CF} (h : a.Ok n) : L.FormOk n (fm T ι' a) := by
  intro t ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
  have b := before_iff (h r hr)
  have := rm_pm (T.glob_masked hι b.2.1)
  exact ⟨this.1, by rw [hrm, this.2]; exact b.1⟩

theorem fms_ok {ι' n : Nat} (hι : ι' < T.G) {l : List Prd} (h : ∀ p ∈ l, p.1.Ok n ∧ p.2.Ok n) :
    ∀ t ∈ (fms T ι' l : List (Form F × Form F)), L.FormOk n t.1 ∧ L.FormOk n t.2 := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
  exact ⟨fm_ok hrm hι (h p hp).1, fm_ok hrm hι (h p hp).2⟩

omit hrm in
theorem pm_sm (j : Nat) : T.pmNo 4 j = j := by have := T.st_vals; simp [pmNo, zj]; omega

theorem sm_ok {t p n : Nat} (ht : t < 3) (hp : p < T.b) (hn : 4 < n) : L.FormOk n (one (.res (T.b * t + p))) := by
  have := rm_pm (T.sm_masked ht hp)
  rw [pm_sm] at this
  intro a ha
  obtain rfl := List.mem_singleton.1 ha
  exact ⟨this.1, by rw [hrm, this.2]; exact hn⟩

omit hrm in
theorem part_len (p : Nat) : (part T p).a.length + 5 = T.nrun p ∧ ((part T p).rows.getD 0 []).length + 5 = T.nrun p := by
  unfold part nrun; split <;> decide

omit hrm in
theorem wsg_lt {w : List Int} {p : Nat} (hp : p < T.b) (hw : w.length + 5 = T.nrun p) : ∀ t ∈ (wsg T w p : List (F × Nat)), t.2 < T.R := by
  intro t ht
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 ht
  have := T.src_lt (e := if e < w.length then e else 0) (by split <;> omega) hp
  simp only [Task.R]; omega

theorem spec_ok (r : Task.Rel) (h : r.ok T) : L.SpecOk r.round (spec T r) := by
  have nil : ∀ n (c : F), L.FormOk n ([], c) := fun n c _ h => nomatch h
  cases r with
  | sm t p =>
    refine ⟨fun x hx => ?_, fun _ h => (nomatch h), nil _ _⟩
    have l := part_len (T := T) p
    simp only [spec, sms] at hx
    split at hx
    · exact wsg_lt h.2 l.2 x hx
    split at hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range.1 he
      have := T.src_lt (e := T.nrun p - 5 + e) (by omega) h.2
      simp only [Task.R]; omega
    · obtain rfl := List.mem_singleton.1 hx
      have := T.src_lt (e := T.nrun p - 1) (by omega) h.2
      simp only [Task.R]; omega
  | bits n => exact ⟨fun t ht => by obtain rfl := List.mem_singleton.1 ht; have : n < 356 * T.G := h; simp only [Task.R]; omega,
      fun _ h => (nomatch h), nil _ _⟩
  | en p =>
    refine ⟨wsg_lt h (part_len p).1, fun t ht => ?_, nil _ _⟩
    obtain rfl := List.mem_singleton.1 ht
    exact ⟨sm_ok hrm (by omega) h (by simp only [Rel.round]; omega), sm_ok hrm (by omega) h (by simp only [Rel.round]; omega)⟩
  | nonce p =>
    refine ⟨fun _ h => (nomatch h), fun t ht => ?_, nil _ _⟩
    obtain rfl := List.mem_singleton.1 ht
    refine ⟨sm_ok hrm (by omega) h (by simp only [Rel.round]; omega), fun a ha => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact ⟨(T.mate_lt (List.mem_range.1 hx)).1, by simp only [Rel.round]; omega⟩
  | coin n ι' x => exact ⟨fun _ h => (nomatch h), fms_ok hrm h.2.2.1 (prog_ok h.1 h.2.1), nil _ _⟩
  | last ι' c x => exact ⟨fun _ h => (nomatch h), fms_ok hrm h.1 (final_ok h.2.1 x).1, fm_ok hrm h.1 (final_ok h.2.1 x).2⟩

theorem at_ok (n j : Nat) : L.SpecOk n (at' T n j) := by
  unfold at'
  split
  · rename_i h
    have s := Classical.choose_spec h
    have := spec_ok hrm _ s.1
    rwa [s.2.1] at this
  · exact Layout.none_ok _

omit hrm in
theorem rm_range (i : Nat) : 4 ≤ rm T i ∧ rm T i ≤ 10 := by
  unfold rm
  repeat' split
  all_goals omega

omit hrm in
theorem jOf_ok {i : Nat} (hi : i < PM T) : jOf T i < T.cnt (rm T i) ∧ T.IsZero (rm T i) (jOf T i) ∧ T.pmNo (rm T i) (jOf T i) = i := by
  have s := T.st_vals
  unfold PM at hi
  have c : T.cnt 4 = 3 * T.b + 356 * T.G ∧ T.cnt 5 = T.b + 159 * T.G ∧ T.cnt 6 = T.b + 187 * T.G ∧ T.cnt 7 = 830 * T.G ∧
      T.cnt 8 = 66 * T.G ∧ T.cnt 9 = 30 * T.G ∧ T.cnt 10 = 14 * T.G := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold jOf
  generalize e : rm T i = n
  unfold rm at e
  repeat' split at e
  all_goals subst e
  all_goals simp [IsZero, pmNo, zj]
  all_goals omega

def np (s : RelSpec F) : Nat := s.sg.length + s.pr.length
/-- The number of products of value j of round n. -/
def npAt (T : Task) (n j : Nat) : Nat :=
  if n = 4 then (if j < T.b then 9 else if j < 2 * T.b then 4 else 1) else if n = 5 ∧ j < T.b then 10
  else if n = 7 ∧ j < 64 * T.G then 8 else if n = 8 ∧ j < 28 * T.G then 64 else if n = 11 then (if j < 2 * T.G then 0 else 2) else 1

local macro "ifs" : tactic => `(tactic| repeat first | rw [if_neg (by omega)] | rw [if_pos (by omega)])
local macro "np_end" : tactic => `(tactic|
  (simp only [npAt, Nat.reduceEqDiff, true_and, false_and, or_self, or_false, false_or, true_or, or_true, if_true, if_false]; ifs))

omit hrm in
attribute [local irreducible] prog final in
theorem np_spec (r : Task.Rel) (ok : r.ok T) : np (spec T r : RelSpec F) = npAt T r.round (r.num T) := by
  cases r with
  | sm t p =>
    obtain ⟨a, b⟩ := ok
    show (sms T t p : List (F × Nat)).length + 0 = npAt T 4 (T.b * t + p)
    have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [show (sms T 0 p : List (F × Nat)).length = 9 by simp [sms, wsg]]; np_end
    · rw [show (sms T 1 p : List (F × Nat)).length = 4 by simp [sms]]; np_end
    · rw [show (sms T 2 p : List (F × Nat)).length = 1 by simp [sms]]; np_end
  | bits n => show 1 = npAt T 4 (3 * T.b + n); np_end
  | en p =>
    have : p < T.b := ok
    show (wsg T (part T p).a p : List (F × Nat)).length + 1 = npAt T 5 p
    rw [show (wsg T (part T p).a p : List (F × Nat)).length = 9 by simp [wsg]]; np_end
  | nonce p => show 1 = npAt T 6 p; np_end
  | coin n ι' x =>
    obtain ⟨a, b, c, d⟩ := ok
    show 0 + (fms T ι' (prog n x) : List (Form F × Form F)).length = npAt T n (T.glob ι' ⟨n, x⟩)
    rw [fms, List.length_map, prog_len, Nat.zero_add]
    have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show T.glob ι' ⟨5, x⟩ = T.b + 159 * ι' + x from rfl]; np_end
    · np_end
    · rw [show T.glob ι' ⟨7, x⟩ = if x < 64 then 64 * ι' + x else 64 * T.G + 766 * ι' + (x - 64) from rfl]
      by_cases e : x < 64
      · rw [if_pos e]; np_end
      · rw [if_neg e]; np_end
    · rw [show T.glob ι' ⟨8, x⟩ = if x < 28 then 28 * ι' + x else 28 * T.G + 38 * ι' + (x - 28) from rfl]
      by_cases e : x < 28
      · rw [if_pos e]; np_end
      · rw [if_neg e]; np_end
    · np_end
    · np_end
  | last ι' c x =>
    obtain ⟨a, b, d⟩ := ok
    show 0 + (fms T ι' (final c x).1 : List (Form F × Form F)).length
      = npAt T 11 (if x = 0 then 2 * ι' + c else 2 * T.G + 123 * (2 * ι' + c) + (x - 1))
    rw [fms, List.length_map, final_len, Nat.zero_add]
    by_cases e : x = 0
    · rw [if_pos e, if_pos e]; np_end
    · rw [if_neg e, if_neg e]; np_end

omit hrm in
theorem np_at {n j : Nat} (h4 : 4 ≤ n) (hj : j < T.cnt n) : np (at' T n j : RelSpec F) = npAt T n j := by
  have ex := T.rel_cover h4 hj
  have s := Classical.choose_spec ex
  unfold at'
  rw [dif_pos ex, np_spec _ s.1, s.2.1, s.2.2]

omit hrm in
theorem sum_split (n m : Nat) (f : Nat → Nat) :
    ((List.range (n + m)).map f).sum = ((List.range n).map f).sum + ((List.range m).map fun x => f (n + x)).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]; rfl

omit hrm in
theorem sum_const {n c : Nat} {f : Nat → Nat} (h : ∀ x, x < n → f x = c) : ((List.range n).map f).sum = c * n := by
  rw [List.map_congr_left fun x hx => h x (List.mem_range.1 hx), list_sum_const, List.length_range]

omit hrm in
theorem at_eq (r : Task.Rel) (h : r.ok T) : (at' T r.round (r.num T) : RelSpec F) = spec T r := by
  have ex : ∃ r' : Task.Rel, r'.ok T ∧ r'.round = r.round ∧ r'.num T = r.num T := ⟨r, h, rfl, rfl⟩
  have s := Classical.choose_spec ex
  unfold at'
  rw [dif_pos ex, T.rel_inj s.1 h s.2.1 s.2.2]

omit hrm in
theorem msk_eq {n j : Nat} (h : T.IsMasked n j) : (at' T (rm T (T.pmNo n j)) (jOf T (T.pmNo n j)) : RelSpec F) = at' T n j := by
  have a := rm_pm h
  have b := jOf_ok a.1
  have r := rm_range (T := T) (T.pmNo n j)
  have := T.pmNo_inj ⟨r.1, r.2, b.1, b.2.1⟩ h b.2.2
  rw [this.2, this.1]

omit hrm
theorem range_split {α : Type} (n m : Nat) (f : Nat → α) : (List.range (n + m)).map f = (List.range n).map f ++ (List.range m).map fun x => f (n + x) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl
theorem range_const {n c : Nat} {f : Nat → Nat} (h : ∀ x, x < n → f x = c) : (List.range n).map f = List.replicate n c := by
  rw [List.map_congr_left fun x hx => h x (List.mem_range.1 hx), List.map_const', List.length_range]
theorem nums' (T : Task) : T.n4 = 2 * T.R + 3 * T.b + 356 * T.G ∧ Layout.nA T = 2 * T.R + 4 * T.b + 515 * T.G ∧
    Layout.nB T = 2 * T.R + 5 * T.b + 1642 * T.G ∧ T.nrel = 2 * T.R + 5 * T.b + 1890 * T.G := by
  obtain ⟨n1, n2, n3, -⟩ := Layout.nums T
  have z4 : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  have pm : PM T = 3 * T.b + 1642 * T.G := rfl
  have nA : Layout.nA T = T.n4 + T.b + 159 * T.G := rfl
  omega
variable (L)
theorem len_plain (sp : RelSpec F) (ex) : (Layout.plain T sp ex).1.length = np sp := by
  simp [Layout.plain, Layout.prodsOf, np]
theorem rel_1 {k : Nat} (h1 : 2 * T.R ≤ k) (h2 : k < 2 * T.R + 3 * T.b + 356 * T.G) : L.relOf k = L.masked (k - 2 * T.R) := by
  obtain ⟨n1, n2, n3, -⟩ := nums' T
  rw [Layout.relOf, if_neg (by omega), if_pos (by omega)]
theorem rel_2 {k : Nat} (h1 : 2 * T.R + 3 * T.b + 356 * T.G ≤ k) (h2 : k < 2 * T.R + 4 * T.b + 356 * T.G) : L.relOf k = Layout.plain T (L.mxd (k - T.n4)) [] := by
  obtain ⟨n1, n2, n3, -⟩ := nums' T
  rw [Layout.relOf, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rel_3 {k : Nat} (h1 : 2 * T.R + 4 * T.b + 356 * T.G ≤ k) (h2 : k < 2 * T.R + 4 * T.b + 515 * T.G) : L.relOf k = L.masked (k - 2 * T.R - T.b) := by
  obtain ⟨n1, n2, n3, -⟩ := nums' T
  rw [Layout.relOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rel_4 {k : Nat} (h1 : 2 * T.R + 4 * T.b + 515 * T.G ≤ k) (h2 : k < 2 * T.R + 5 * T.b + 515 * T.G) : L.relOf k = Layout.plain T (L.non (k - Layout.nA T)) [] := by
  obtain ⟨n1, n2, n3, -⟩ := nums' T
  rw [Layout.relOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rel_5 {k : Nat} (h1 : 2 * T.R + 5 * T.b + 515 * T.G ≤ k) (h2 : k < 2 * T.R + 5 * T.b + 1642 * T.G) : L.relOf k = L.masked (k - 2 * T.R - 2 * T.b) := by
  obtain ⟨n1, n2, n3, -⟩ := nums' T
  rw [Layout.relOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rel_6 {k : Nat} (h1 : 2 * T.R + 5 * T.b + 1642 * T.G ≤ k) : L.relOf k = Layout.plain T (L.fin (k - Layout.nB T)) [] := by
  obtain ⟨n1, n2, n3, -⟩ := nums' T
  rw [Layout.relOf, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
variable (e1 : L.msk = fun i => at' T (rm T i) (jOf T i))
include e1
theorem len_masked (n : Nat) {i : Nat} (hi : i < PM T) (h : rm T i = n) :
    (L.masked i).1.length = npAt T n (T.R + i - T.st n + if n = 5 ∨ n = 6 then T.b else 0) := by
  rw [Layout.masked, len_plain, e1, np_at (rm_range i).1 (jOf_ok hi).1, jOf, h]
theorem len_m4 {i : Nat} (h2 : i < 3 * T.b + 356 * T.G) : (L.masked i).1.length = if i < T.b then 9 else if i < 2 * T.b then 4 else 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 4 (by unfold PM; omega) (by rw [rm, if_pos (by omega)]), if_neg (show ¬ (4 = 5 ∨ 4 = 6) by decide)]
  rw [npAt, if_pos rfl, show T.R + i - T.st 4 + 0 = i by omega]
theorem len_m5 {i : Nat} (h1 : 3 * T.b + 356 * T.G ≤ i) (h2 : i < 3 * T.b + 515 * T.G) : (L.masked i).1.length = 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 5 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_pos (by omega)]), if_pos (show 5 = 5 ∨ 5 = 6 by decide)]
  rw [npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m6 {i : Nat} (h1 : 3 * T.b + 515 * T.G ≤ i) (h2 : i < 3 * T.b + 702 * T.G) : (L.masked i).1.length = 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 6 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_pos (by omega)]), if_pos (show 6 = 5 ∨ 6 = 6 by decide)]
  rw [npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m7 {i : Nat} (h1 : 3 * T.b + 702 * T.G ≤ i) (h2 : i < 3 * T.b + 1532 * T.G) : (L.masked i).1.length = if i < 3 * T.b + 766 * T.G then 8 else 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 7 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]), if_neg (show ¬ (7 = 5 ∨ 7 = 6) by decide)]
  by_cases c : i < 3 * T.b + 766 * T.G
  · rw [if_pos c, npAt, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [if_neg c, npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m8 {i : Nat} (h1 : 3 * T.b + 1532 * T.G ≤ i) (h2 : i < 3 * T.b + 1598 * T.G) : (L.masked i).1.length = if i < 3 * T.b + 1560 * T.G then 64 else 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 8 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]), if_neg (show ¬ (8 = 5 ∨ 8 = 6) by decide)]
  by_cases c : i < 3 * T.b + 1560 * T.G
  · rw [if_pos c, npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · rw [if_neg c, npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m9 {i : Nat} (h1 : 3 * T.b + 1598 * T.G ≤ i) (h2 : i < 3 * T.b + 1628 * T.G) : (L.masked i).1.length = 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 9 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]), if_neg (show ¬ (9 = 5 ∨ 9 = 6) by decide)]
  rw [npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem len_m10 {i : Nat} (h1 : 3 * T.b + 1628 * T.G ≤ i) (h2 : i < 3 * T.b + 1642 * T.G) : (L.masked i).1.length = 1 := by
  obtain ⟨s4, s5, s6, s7, s8, s9, s10, -⟩ := T.st_vals
  rw [len_masked L e1 10 (by unfold PM; omega) (by rw [rm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]), if_neg (show ¬ (10 = 5 ∨ 10 = 6) by decide)]
  rw [npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem shape_of (e2 : L.mxd = at' T 5) (e3 : L.non = at' T 6) (e4 : L.fin = at' T 11) :
    (List.range T.nrel).map (fun k => (L.relOf k).1.length) = Grid.spread T.seg := by
  obtain ⟨n1, n2, n3, n4⟩ := nums' T
  have c5 : T.cnt 5 = T.b + 159 * T.G := rfl
  have c6 : T.cnt 6 = T.b + 187 * T.G := rfl
  have c11 : T.cnt 11 = 248 * T.G := rfl
  rw [show T.nrel = 2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + (T.b + 346 * T.G) + 64 * T.G + 766 * T.G + 28 * T.G +
      82 * T.G + 2 * T.G + 246 * T.G by omega, range_split, range_split, range_split, range_split, range_split, range_split, range_split, range_split, range_split, range_split, range_split,
    range_const (c := 1) fun x hx => by unfold Layout.relOf; rw [if_pos hx]; split <;> rfl,
    range_const (c := 9) fun x hx => by rw [rel_1 L (by omega) (by omega), len_m4 L e1 (by omega), if_pos (by omega)],
    range_const (c := 4) fun x hx => by rw [rel_1 L (by omega) (by omega), len_m4 L e1 (by omega), if_neg (by omega), if_pos (by omega)],
    range_const (c := 1) fun x hx => by rw [rel_1 L (by omega) (by omega), len_m4 L e1 (by omega), if_neg (by omega), if_neg (by omega)],
    range_const (c := 10) fun x hx => by rw [rel_2 L (by omega) (by omega), len_plain, e2, np_at (by omega) (by omega), npAt, if_neg (by omega), if_pos (by omega)],
    range_const (c := 1) fun x hx => by
      by_cases c1 : x < 159 * T.G
      · rw [rel_3 L (by omega) (by omega), len_m5 L e1 (by omega) (by omega)]
      by_cases c2 : x < 159 * T.G + T.b
      · rw [rel_4 L (by omega) (by omega), len_plain, e3, np_at (by omega) (by omega), npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [rel_5 L (by omega) (by omega), len_m6 L e1 (by omega) (by omega)],
    range_const (c := 8) fun x hx => by rw [rel_5 L (by omega) (by omega), len_m7 L e1 (by omega) (by omega), if_pos (by omega)],
    range_const (c := 1) fun x hx => by rw [rel_5 L (by omega) (by omega), len_m7 L e1 (by omega) (by omega), if_neg (by omega)],
    range_const (c := 64) fun x hx => by rw [rel_5 L (by omega) (by omega), len_m8 L e1 (by omega) (by omega), if_pos (by omega)],
    range_const (c := 1) fun x hx => by
      by_cases c1 : x < 38 * T.G
      · rw [rel_5 L (by omega) (by omega), len_m8 L e1 (by omega) (by omega), if_neg (by omega)]
      by_cases c2 : x < 68 * T.G
      · rw [rel_5 L (by omega) (by omega), len_m9 L e1 (by omega) (by omega)]
      · rw [rel_5 L (by omega) (by omega), len_m10 L e1 (by omega) (by omega)],
    range_const (c := 0) fun x hx => by rw [rel_6 L (by omega), len_plain, e4, np_at (by omega) (by omega), npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos (by omega)],
    range_const (c := 2) fun x hx => by rw [rel_6 L (by omega), len_plain, e4, np_at (by omega) (by omega), npAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)]]
  simp only [Task.seg, Grid.spread, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
omit e1 in
theorem seg_wide {w w' : Nat → Nat} : ∀ {l : List (Nat × Nat)} {b : Nat}, Grid.Wide w l b → (∀ r, r < b + (l.map (·.1)).sum → w' r ≤ w r) → Grid.Wide w' l b
  | [], _, _, _ => trivial
  | _ :: _, _, h, e => ⟨fun r hr => Nat.le_trans (e _ (by rw [List.map_cons, List.sum_cons]; omega)) (h.1 r hr),
    seg_wide h.2 fun r hr => e r (by rw [List.map_cons, List.sum_cons]; omega)⟩
variable {L}
theorem lengths (e2 : L.mxd = at' T 5) (e3 : L.non = at' T 6) (e4 : L.fin = at' T 11) (e5 : ∀ t, (L.usp t).length = 15) :
    L.P.Fit1 ∧ L.P.Fit2 := by
  have sh := shape_of L e1 e2 e3 e4
  have ln := congrArg List.length sh
  rw [List.length_map, List.length_range, Grid.spread_length] at ln
  have nu := nums' T
  have bq := T.b_eq
  have a : 99043 + 23200 * T.c + 5058 * T.G ≤ T.M := Nat.le_max_left _ _
  have a' : 320760 ≤ T.M := Nat.le_max_right _ _
  have b : T.M ≤ 972 * T.M2 := le_m1_m2 T.M
  have d := Grid.width_le 971 T.seg
  have hc : T.c ≤ 256 := cdiv_le_of_le_mul T.κ_pos (by have := T.κ_pos; omega)
  have r : T.R = 5600 * T.c + 356 * T.G := rfl
  refine ⟨⟨⟨m1_pos T.M, ?_, ?_, ?_⟩, show T.c < 972 by omega, show T.c ≤ T.n4 + 1 by omega⟩, m1_pos T.M, ?_, Nat.add_zero _,
    fun t _ => Nat.le_of_eq ((List.length_map _).trans ((List.length_map _).trans (e5 _))), trivial⟩
  · show Grid.width (971 + 1) T.seg ≤ T.M2 - 1
    generalize Grid.width (971 + 1) T.seg = x at d
    simp only [Task.seg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at d
    omega
  · exact ln.symm
  · refine seg_wide (Grid.wide_spread T.seg 0) fun k (hk : k < 0 + (T.seg.map (·.1)).sum) => Nat.le_of_eq ((List.length_map _).trans ?_)
    rw [← sh, Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  · show (648 * T.K + 972 - 1) / 972 * 15 + 0 ≤ T.M2
    rw [T.K_eq]; omega

end Real
end MM.Packed
