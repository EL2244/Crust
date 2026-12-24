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
def part (p : Nat) : Lighter.Part := if T.first p then Lighter.row65p.p1 else Lighter.row65p.p2
/-- Nine signs with the weights w / 4; beyond w the weight is 0, on run 0. -/
def wsg (w : List Int) (p : Nat) : List (F × Nat) :=
  (List.range 9).map fun e => (((w.getD e 0 : Int) : F) * (4 : F)⁻¹, T.src (if e < w.length then e else 0) p)
def sms (t p : Nat) : List (F × Nat) :=
  if t = 0 then wsg T ((part T p).rows.getD 0 []) p
  else if t = 1 then (List.range 4).map fun e => (1, T.src (T.nrun p - 5 + e) p) else [(1, T.src (T.nrun p - 1) p)]

def spec (r : Task.Rel) : RelSpec F :=
  match r with
  | .sm t p => ⟨sms T t p, [], ([], 0)⟩
  | .bits n => ⟨[((2 : F)⁻¹, 4128 * T.c + n)], [], ([], (2 : F)⁻¹)⟩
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
theorem rm_eq {i n : Nat} (h4 : 4 ≤ n) (h10 : n ≤ 10) (lo : T.st n ≤ T.R + i) (hi : T.R + i < T.st (n + 1)) : rm T i = n := by
  have s := T.st_vals
  have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  unfold rm
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd] at hi <;> ifs

omit hrm in
theorem sum_split (n m : Nat) (f : Nat → Nat) :
    ((List.range (n + m)).map f).sum = ((List.range n).map f).sum + ((List.range m).map fun x => f (n + x)).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]; rfl

omit hrm in
theorem sum_const {n c : Nat} {f : Nat → Nat} (h : ∀ x, x < n → f x = c) : ((List.range n).map f).sum = c * n := by
  rw [List.map_congr_left fun x hx => h x (List.mem_range.1 hx), list_sum_const, List.length_range]

omit hrm in
theorem sum_pad (n : Nat) : ((List.range n).map fun t => 11 + T.padN t).sum = 11 * n + n / 22 * (T.M2 - 242) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, padN]
    split
    · rw [show (n + 1) / 22 = n / 22 + 1 by omega, Nat.add_mul]; omega
    · rw [show (n + 1) / 22 = n / 22 by omega]; omega

set_option maxHeartbeats 800000 in
omit hrm in
theorem lengths (e1 : L.msk = fun i => at' T (rm T i) (jOf T i)) (e2 : L.mxd = at' T 5) (e3 : L.non = at' T 6)
    (e4 : L.fin = at' T 11) (e5 : ∀ t, (L.usp t).length = 11 + T.padN t) :
    L.P.len1 = 17056 * T.c + 5058 * T.G + T.c + 1 ∧ L.P.len1 ≤ T.M ∧ L.P.len2 ≤ T.M := by
  have nu := Layout.nums T
  have s := T.st_vals
  have bq := T.b_eq
  have pl : ∀ (sp : RelSpec F) ex, (Layout.plain T sp ex).1.length = np sp := fun sp ex => by
    simp [Layout.plain, Layout.prodsOf, np]
  have z4 : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  have pm : PM T = 3 * T.b + 1642 * T.G := rfl
  have mk : ∀ i n, 4 ≤ n → n ≤ 10 → i < PM T → T.st n ≤ T.R + i → T.R + i < T.st n + T.zr n →
      (L.masked i).1.length = npAt T n (T.R + i - T.st n + if n = 5 ∨ n = 6 then T.b else 0) := fun i n a b hi lo up => by
    have j := jOf_ok hi
    rw [Layout.masked, pl, e1]
    show np (at' T (rm T i) (jOf T i) : RelSpec F) = _
    rw [np_at (rm_range i).1 j.1, jOf, rm_eq a b lo up]
  have c : T.cnt 5 = T.b + 159 * T.G ∧ T.cnt 6 = T.b + 187 * T.G ∧ T.cnt 11 = 248 * T.G := ⟨rfl, rfl, rfl⟩
  have zs : T.zr 5 = 159 * T.G ∧ T.zr 6 = 187 * T.G ∧ T.zr 7 = 830 * T.G ∧ T.zr 8 = 66 * T.G ∧ T.zr 9 = 30 * T.G ∧ T.zr 10 = 14 * T.G :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have na : Layout.nA T = T.n4 + T.b + 159 * T.G := rfl
  have g0 : ((List.range (2 * T.R)).map fun k => (L.relOf k).1.length).sum = 1 * (2 * T.R) :=
    sum_const fun x hx => by unfold Layout.relOf; rw [if_pos hx]; split <;> rfl
  have g1 : ((List.range (T.b)).map fun x => (L.relOf (2 * T.R + x)).1.length).sum = 9 * (T.b) :=
    sum_const (c := 9) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g2 : ((List.range (T.b)).map fun x => (L.relOf (2 * T.R + T.b + x)).1.length).sum = 4 * (T.b) :=
    sum_const (c := 4) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g3 : ((List.range ((T.b + 356 * T.G))).map fun x => (L.relOf (2 * T.R + T.b + T.b + x)).1.length).sum = 1 * ((T.b + 356 * T.G)) :=
    sum_const (c := 1) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g4 : ((List.range (T.b)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + x)).1.length).sum = 10 * (T.b) :=
    sum_const (c := 10) fun x hx => by unfold Layout.relOf; ifs; rw [pl, e2, np_at (by omega) (by omega)]; np_end
  have g5 : ((List.range (159 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + x)).1.length).sum = 1 * (159 * T.G) :=
    sum_const (c := 1) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g6 : ((List.range (T.b)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + x)).1.length).sum = 1 * (T.b) :=
    sum_const (c := 1) fun x hx => by unfold Layout.relOf; ifs; rw [pl, e3, np_at (by omega) (by omega)]; np_end
  have g7 : ((List.range (187 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + x)).1.length).sum = 1 * (187 * T.G) :=
    sum_const (c := 1) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g8 : ((List.range (64 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + 187 * T.G + x)).1.length).sum = 8 * (64 * T.G) :=
    sum_const (c := 8) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g9 : ((List.range (766 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + 187 * T.G + 64 * T.G + x)).1.length).sum = 1 * (766 * T.G) :=
    sum_const (c := 1) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g10 : ((List.range (28 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + 187 * T.G + 64 * T.G + 766 * T.G + x)).1.length).sum = 64 * (28 * T.G) :=
    sum_const (c := 64) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 8 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g11 : ((List.range (38 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + 187 * T.G + 64 * T.G + 766 * T.G + 28 * T.G + x)).1.length).sum = 1 * (38 * T.G) :=
    sum_const (c := 1) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 8 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g12 : ((List.range (30 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + 187 * T.G + 64 * T.G + 766 * T.G + 28 * T.G + 38 * T.G + x)).1.length).sum = 1 * (30 * T.G) :=
    sum_const (c := 1) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 9 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g13 : ((List.range (14 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + 187 * T.G + 64 * T.G + 766 * T.G + 28 * T.G + 38 * T.G + 30 * T.G + x)).1.length).sum = 1 * (14 * T.G) :=
    sum_const (c := 1) fun x hx => by unfold Layout.relOf; ifs; rw [mk _ 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; np_end
  have g14 : ((List.range (2 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + 187 * T.G + 64 * T.G + 766 * T.G + 28 * T.G + 38 * T.G + 30 * T.G + 14 * T.G + x)).1.length).sum = 0 * (2 * T.G) :=
    sum_const (c := 0) fun x hx => by unfold Layout.relOf; ifs; rw [pl, e4, np_at (by omega) (by omega)]; np_end
  have g15 : ((List.range (246 * T.G)).map fun x => (L.relOf (2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + 187 * T.G + 64 * T.G + 766 * T.G + 28 * T.G + 38 * T.G + 30 * T.G + 14 * T.G + 2 * T.G + x)).1.length).sum = 2 * (246 * T.G) :=
    sum_const (c := 2) fun x hx => by unfold Layout.relOf; ifs; rw [pl, e4, np_at (by omega) (by omega)]; np_end
  have l1 : L.P.len1 = 17056 * T.c + 5058 * T.G + T.c + 1 := by
    have e : T.nrel = 2 * T.R + T.b + T.b + (T.b + 356 * T.G) + T.b + 159 * T.G + T.b + 187 * T.G + 64 * T.G + 766 * T.G + 28 * T.G + 38 * T.G + 30 * T.G + 14 * T.G + 2 * T.G + 246 * T.G := by omega
    simp only [Prog.len1, Layout.P, List.length_map]
    rw [e, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split, sum_split,
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
    simp only [Task.R]; omega
  refine ⟨l1, by rw [l1]; exact Nat.le_max_left _ _, ?_⟩
  simp only [Prog.len2, Layout.P, Layout.uprods, List.length_map, e5]
  have a : 235224 ≤ T.M := Nat.le_max_right _ _
  have b : T.M ≤ 972 * T.M2 := le_m1_m2 T.M
  have d : 972 * T.M2 ≤ T.M + 972 - 1 := mul_cdiv_le T.M 972
  rw [sum_pad, T.K_eq]
  omega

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

end Real
end MM.Packed
