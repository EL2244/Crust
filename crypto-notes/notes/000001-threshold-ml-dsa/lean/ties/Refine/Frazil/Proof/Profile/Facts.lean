import Refine.Frazil.Statement.Items
import Refine.SeedEngine.Proof.Keys.Members
/-! # Facts on listed rows, sets and arcs -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
open frazil.items (Order)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Large (P)
variable {p : Profile}

/-- The rows: three rounds or not, T, N, f, κ, T₁, T₂, r_w and the level. -/
def allRows : List (Bool × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (true, 3, 3, 1, 1, [2, 3, 11, 392717419247]), (false, 3, 3, 1, 1, [2, 3, 11, 362484245176]),
  (true, 3, 4, 1, 2, [2, 3, 11, 392718184876]), (false, 3, 4, 1, 2, [2, 3, 11, 362487260375]),
  (true, 5, 5, 2, 1, [3, 5, 12, 392721505934]), (false, 5, 5, 2, 1, [3, 5, 12, 362500339346]),
  (true, 5, 7, 2, 3, [3, 5, 11, 392725564251]), (false, 5, 7, 2, 3, [3, 5, 11, 362516321788]),
  (true, 7, 10, 3, 4, [5, 7, 11, 392743771059]), (false, 7, 10, 3, 4, [5, 7, 12, 362588023734]),
  (true, 9, 9, 4, 1, [6, 9, 12, 392744544038]), (false, 9, 9, 4, 1, [7, 9, 12, 362591067874]),
  (true, 9, 13, 4, 5, [6, 9, 12, 392788874764]), (false, 9, 13, 4, 5, [7, 9, 12, 362765650803]),
  (true, 13, 13, 6, 1, [9, 13, 12, 392830835710]), (false, 13, 13, 6, 1, [10, 13, 12, 362930900984]),
  (true, 13, 19, 6, 7, [9, 13, 12, 393183131647]), (false, 13, 19, 6, 7, [9, 13, 12, 197999901908]),
  (true, 17, 17, 8, 1, [12, 17, 13, 393157982937]), (false, 17, 17, 8, 1, [13, 17, 13, 364219265803]),
  (true, 17, 25, 8, 9, [12, 17, 12, 395684158919]), (false, 17, 25, 8, 9, [12, 17, 12, 201248897262])]
/-- The further rows. -/
def newRows : List (Bool × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (true, 5, 6, 2, 2, [3, 5, 11, 392723536683]), (false, 5, 6, 2, 2, [3, 5, 11, 362508336831]),
  (true, 17, 19, 8, 3, [12, 17, 12, 393498027456]), (false, 17, 19, 8, 3, [12, 18, 12, 197492799590]),
  (true, 17, 21, 8, 5, [12, 17, 12, 394001436783]), (false, 17, 21, 8, 5, [12, 19, 12, 198357741062]),
  (true, 17, 23, 8, 7, [12, 17, 12, 394713296251]), (false, 17, 23, 8, 7, [12, 17, 12, 199580824875]),
  (true, 7, 9, 3, 3, [4, 6, 11, 392722368356]), (false, 7, 9, 3, 3, [4, 6, 12, 362503735734]),
  (true, 21, 25, 10, 5, [12, 17, 12, 393280133178]), (false, 21, 25, 10, 5, [12, 19, 13, 197118418959]),
  (true, 5, 9, 3, 3, [6, 7, 11, 392721505934]), (false, 5, 9, 3, 3, [6, 7, 12, 362500339346]),
  (true, 17, 25, 10, 5, [15, 17, 12, 393158092882]), (false, 17, 25, 10, 5, [16, 17, 13, 197901294963])]
/-- The rows of the robust form. -/
def firmRows : List (Bool × ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (true, 3, 4, 1, 2, [2, 3, 11, 392718184876]), (true, 5, 7, 2, 3, [3, 5, 12, 392725564251]),
  (true, 7, 10, 3, 4, [5, 7, 12, 392743771059]), (true, 9, 13, 4, 5, [6, 9, 12, 392788874764]),
  (true, 11, 16, 5, 6, [7, 11, 12, 392901316350]), (true, 13, 19, 6, 7, [9, 13, 12, 393183131647]),
  (true, 15, 22, 7, 8, [10, 15, 12, 393892486559]), (true, 17, 25, 8, 9, [12, 17, 12, 395684158919])]
/-- The rows of all three lists. -/
abbrev everyRow := allRows ++ newRows ++ firmRows
instance : Coe (Listed p) (Loose p) := ⟨Listed.toLoose⟩
instance : Coe (Loose p) (Tabled p) := ⟨Loose.toTabled⟩
deriving instance DecidableEq for profile.Seeds
/-- The panels, r_w and the level of a profile. -/
def constants (p : Profile) : List ℕ := nats p.panels.val ++ [p.digits.val, p.level.val]
theorem not_three : ¬ Three p ↔ p.form = .Two := by unfold Three; cases p.form <;> simp
theorem table_mem {t n f : ℕ} {x : ℕ × List ℕ × List ℕ} (h : table t n f = some x) (b : Bool) :
    (b, t, n, f, x.1, if b then x.2.1 else x.2.2) ∈ allRows ++ newRows := by
  unfold table at h
  split at h <;> first | (cases h; cases b <;> decide) | cases h
theorem panels_eq (p : Profile) : nats p.panels.val = [panelSize p 0, panelSize p 1] := by
  have := p.panels.property
  unfold panelSize
  rcases e : p.panels.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [nats]
theorem firmTable_mem {t n f : ℕ} {x : ℕ × List ℕ × List ℕ} (h : firmTable t n f = some x) : (true, t, n, f, x.1, x.2.1) ∈ firmRows ∧ x.2.2 = [] := by
  unfold firmTable at h
  split at h <;> first | (cases h; decide) | cases h
/-- A row off the robust form, and one of it. -/
theorem _root_.Refine.Frazil.Tabled.mem_loose (h : Tabled p) (e' : p.firm = false) :
    (decide (Three p), p.t.val, p.n.val, p.f.val, p.slots.val, constants p) ∈ allRows ++ newRows := by
  obtain ⟨x, hx, hs, hc⟩ := h.row
  simp only [e', Bool.false_eq_true, if_false] at hx
  have := table_mem hx (decide (Three p))
  rw [hs, constants, hc]
  by_cases e : Three p <;> simpa [e] using this
theorem _root_.Refine.Frazil.Tabled.mem_firm (h : Tabled p) (e' : p.firm = true) :
    Three p ∧ (decide (Three p), p.t.val, p.n.val, p.f.val, p.slots.val, constants p) ∈ firmRows := by
  obtain ⟨x, hx, hs, hc⟩ := h.row
  simp only [e', if_true] at hx
  obtain ⟨a, b⟩ := firmTable_mem hx
  have e : Three p := by_contra fun e => by rw [if_neg e, b] at hc; simp at hc
  rw [hs, constants, hc]
  simpa [e] using a
theorem _root_.Refine.Frazil.Tabled.two_loose (h : Tabled p) (e : ¬ Three p) : p.firm = false := Bool.eq_false_iff.2 fun c => e (h.mem_firm c).1
theorem _root_.Refine.Frazil.Tabled.mem (h : Tabled p) :
    (decide (Three p), p.t.val, p.n.val, p.f.val, p.slots.val, constants p) ∈ everyRow := by
  cases e : p.firm
  · exact List.mem_append_left _ (h.mem_loose e)
  · exact List.mem_append_right _ (h.mem_firm e).2
theorem _root_.Refine.Frazil.Tabled.seeds_eq (h : Tabled p) : p.seeds = (seedsOf p.t.val p.n.val p.f.val).1 := congrArg Prod.fst h.seeds
theorem _root_.Refine.Frazil.Tabled.cheaters_eq (h : Tabled p) : p.cheaters.val = (seedsOf p.t.val p.n.val p.f.val).2 := congrArg Prod.snd h.seeds
theorem _root_.Refine.Frazil.Listed.mem (h : Listed p) :
    (decide (Three p), p.t.val, p.n.val, p.f.val, p.slots.val, constants p) ∈ allRows := by
  refine (List.mem_append.1 (h.toTabled.mem_loose h.bare.1)).resolve_right fun m => h.flat ?_
  exact (by decide : ∀ x ∈ newRows, x.2.2.1 ≤ 3 * x.2.2.2.1 ∧ 1 < x.2.2.2.2.1) _ m
theorem const_eq (p : Profile) : constants p = [panelSize p 0, panelSize p 1, p.digits.val, p.level.val] := by
  rw [constants, panels_eq]; rfl

/-! ## All rows -/
/-- Bounds on N, T, f, κ and the cheaters. -/
theorem _root_.Refine.Frazil.Tabled.sizes (h : Tabled p) : 1 ≤ p.f.val ∧ p.f.val ≤ 10 ∧ p.t.val ≤ 2 * p.f.val + 1 ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 25 ∧
    p.n.val ≤ 3 * p.f.val + 1 ∧ 1 ≤ p.slots.val ∧ p.slots.val ≤ p.f.val + 1 ∧ 2 * p.f.val + p.slots.val ≤ p.n.val ∧ p.slots.val ≤ 9 :=
  (by decide : ∀ x ∈ everyRow, 1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ 10 ∧ x.2.1 ≤ 2 * x.2.2.2.1 + 1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 25 ∧
    x.2.2.1 ≤ 3 * x.2.2.2.1 + 1 ∧ 1 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ x.2.2.2.1 + 1 ∧ 2 * x.2.2.2.1 + x.2.2.2.2.1 ≤ x.2.2.1 ∧ x.2.2.2.2.1 ≤ 9) _ h.mem
theorem _root_.Refine.Frazil.Tabled.late_eq (h : Tabled p) : p.t.val = 2 * late p + 1 ∧ 1 ≤ p.cheaters.val ∧ p.cheaters.val ≤ late p ∧ late p ≤ p.f.val ∧
    p.cheaters.val ≤ 8 := by
  have := (by decide : ∀ x ∈ everyRow, let s := seedsOf x.2.1 x.2.2.1 x.2.2.2.1
    x.2.1 = 2 * (if s.1 = .Signers then s.2 else x.2.2.2.1) + 1 ∧ 1 ≤ s.2 ∧ s.2 ≤ x.2.2.2.1 ∧ s.2 ≤ 8) _ h.mem
  simp only [← h.seeds_eq, ← h.cheaters_eq] at this
  unfold late Fixed
  split_ifs at * <;> omega
theorem _root_.Refine.Frazil.Tabled.lanes_eq (h : Tabled p) : lanes p = late p + 1 := by have := h.late_eq; unfold lanes; omega
theorem _root_.Refine.Frazil.Tabled.lanes_le (h : Tabled p) : 2 ≤ lanes p ∧ lanes p ≤ 11 := by have := h.late_eq; have := h.sizes; rw [h.lanes_eq]; omega
theorem _root_.Refine.Frazil.Tabled.bundles_le (h : Tabled p) : 117 ≤ bundles p ∧ bundles p ≤ 640 ∧ 1280 ≤ lanes p * bundles p ∧ lanes p * bundles p < 1280 + lanes p := by
  obtain ⟨a, b⟩ := h.lanes_le
  unfold bundles
  generalize lanes p = l at *
  interval_cases l <;> decide
theorem _root_.Refine.Frazil.Tabled.panels_le (h : Tabled p) (a : ℕ) (ha : a < 2) : p.f.val + 1 ≤ panelSize p a ∧ panelSize p a ≤ p.n.val ∧ panelSize p a ≤ 19 := by
  have := (by decide : ∀ x ∈ everyRow, (x.2.2.2.1 + 1 ≤ x.2.2.2.2.2[0]! ∧ x.2.2.2.2.2[0]! ≤ x.2.2.1 ∧ x.2.2.2.2.2[0]! ≤ 19) ∧
    x.2.2.2.1 + 1 ≤ x.2.2.2.2.2[1]! ∧ x.2.2.2.2.2[1]! ≤ x.2.2.1 ∧ x.2.2.2.2.2[1]! ≤ 19) _ h.mem
  rw [const_eq] at this
  interval_cases a
  · exact this.1
  · exact this.2
theorem _root_.Refine.Frazil.Tabled.digits_le (h : Tabled p) : 11 ≤ p.digits.val ∧ p.digits.val ≤ 13 ∧ p.level.val < 2 ^ 39 := by
  have := (by decide : ∀ x ∈ everyRow, 11 ≤ x.2.2.2.2.2[2]! ∧ x.2.2.2.2.2[2]! ≤ 13 ∧ x.2.2.2.2.2[3]! < 2 ^ 39) _ h.mem
  rwa [const_eq] at this
theorem _root_.Refine.Frazil.Tabled.degree (h : Tabled p) : Degree (deg p) ∧ p.n.val + p.slots.val - 1 < 2 ^ deg p := by
  have := h.sizes
  unfold deg SeedEngine.degree Degree
  split_ifs <;> omega
theorem _root_.Refine.Frazil.Tabled.deg_le (h : Tabled p) : 2 ≤ deg p ∧ deg p ≤ 8 ∧ p.n.val < 2 ^ deg p := by
  have := h.degree; have := h.sizes; unfold Degree at *; omega
theorem _root_.Refine.Frazil.Tabled.sets_le (h : Tabled p) : (p.n.val - 1).choose p.f.val ≤ 1961256 ∧ p.n.val.choose p.f.val ≤ 3268760 ∧ 3 ≤ p.n.val.choose p.f.val :=
  (by decide +kernel : ∀ x ∈ everyRow, (x.2.2.1 - 1).choose x.2.2.2.1 ≤ 1961256 ∧ x.2.2.1.choose x.2.2.2.1 ≤ 3268760 ∧ 3 ≤ x.2.2.1.choose x.2.2.2.1) _ h.mem
/-- The row of Table 1 and p'. -/
theorem _root_.Refine.Frazil.Tabled.three (h : Tabled p) (e : Three p) : p.row = .Three ∧ p.last.val = 0 := by simpa [e] using h.kind
theorem _root_.Refine.Frazil.Tabled.two (h : Tabled p) (e : ¬ Three p) : (17 < p.n.val ∧ p.row = .Two ∧ (p.last.val = 101 ∨ p.last.val = 151)) ∨ (p.n.val ≤ 17 ∧ p.row = .Small ∧ p.last.val = 151) := by
  have := h.kind
  rw [if_neg e] at this
  by_cases c : 17 < p.n.val
  · rw [if_pos c] at this
    obtain ⟨x, y⟩ := Prod.mk.inj this
    exact .inl ⟨c, x, by split_ifs at y <;> omega⟩
  · right; simpa [c, Nat.le_of_not_lt c] using this
theorem _root_.Refine.Frazil.Tabled.row_three (h : Tabled p) : p.row = .Three ↔ Three p :=
  ⟨fun e => by_contra fun c => by rcases h.two c with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> simp [a] at e, fun e => (h.three e).1⟩
theorem _root_.Refine.Frazil.Tabled.cells_three (h : Tabled p) (e : Three p) : cells p = 128 ∧ (rowOf p).k₀ = 4 ∧ ringBits p 0 = 17 + half p := by
  simp [cells, ringBits, rowOf, (h.three e).1, MoulinTables.Row.cells, MoulinTables.Row.k₀, MoulinTables.Row.n]
theorem _root_.Refine.Frazil.Tabled.cells_two (h : Tabled p) (e : ¬ Three p) : (cells p = 16 ∨ cells p = 32) ∧ (rowOf p).k₀ = 1 := by
  rcases h.two e with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> simp [cells, rowOf, a, MoulinTables.Row.cells, MoulinTables.Row.k₀]

/-! ## Rows on which any T holders sign -/
theorem _root_.Refine.Frazil.Loose.late (h : Loose p) : late p = p.f.val := if_neg h.loose
theorem _root_.Refine.Frazil.Loose.stored (h : Loose p) : storedLanes p = lanes p := if_neg h.loose
theorem _root_.Refine.Frazil.Loose.unsigned (h : Loose p) : p.signers.val = 0 := h.signers.resolve_right fun c => h.loose c.1
theorem _root_.Refine.Frazil.Loose.sizes (h : Loose p) : 1 ≤ p.f.val ∧ p.f.val ≤ 10 ∧ p.t.val = 2 * p.f.val + 1 ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 25 ∧
    p.n.val ≤ 3 * p.f.val + 1 ∧ 1 ≤ p.slots.val ∧ p.slots.val ≤ p.f.val + 1 ∧ p.slots.val ≤ 9 := by
  have := h.toTabled.sizes; have := h.late_eq; have := h.late; omega
theorem _root_.Refine.Frazil.Loose.lanes_eq (h : Loose p) : lanes p = p.f.val + 1 := by rw [h.toTabled.lanes_eq, h.late]
theorem _root_.Refine.Frazil.Loose.panels_le (h : Loose p) (a : ℕ) (ha : a < 2) : p.f.val + 1 ≤ panelSize p a ∧ panelSize p a ≤ p.n.val :=
  ⟨(h.toTabled.panels_le a ha).1, (h.toTabled.panels_le a ha).2.1⟩

/-! ## The eleven rows -/
theorem _root_.Refine.Frazil.Listed.cheaters (h : Listed p) : p.cheaters.val = p.f.val := by
  have := (by decide : ∀ x ∈ allRows, (seedsOf x.2.1 x.2.2.1 x.2.2.2.1).2 = x.2.2.2.1) _ h.mem
  rw [h.cheaters_eq]; exact this
theorem _root_.Refine.Frazil.Listed.count (h : Listed p) : setCount p = p.n.val.choose p.f.val := by unfold setCount; rw [h.all]
/-- Bounds on N, T, f and κ. -/
theorem _root_.Refine.Frazil.Listed.sizes (h : Listed p) : 1 ≤ p.f.val ∧ p.f.val ≤ 8 ∧ p.t.val = 2 * p.f.val + 1 ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 25 ∧
    p.n.val ≤ 3 * p.f.val + 1 ∧ 1 ≤ p.slots.val ∧ p.slots.val ≤ p.f.val + 1 :=
  (by decide : ∀ x ∈ allRows, 1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ 8 ∧ x.2.1 = 2 * x.2.2.2.1 + 1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 25 ∧
    x.2.2.1 ≤ 3 * x.2.2.2.1 + 1 ∧ 1 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ x.2.2.2.1 + 1) _ h.mem
/-- A profile that folds has 2f + 1 holders and one slot, and another one has 3f + 1 holders and f + 1 slots. -/
theorem _root_.Refine.Frazil.Listed.shape (h : Listed p) : (p.n.val = 2 * p.f.val + 1 ∧ p.slots.val = 1) ∨ (p.n.val = 3 * p.f.val + 1 ∧ p.slots.val = p.f.val + 1) :=
  (by decide : ∀ x ∈ allRows, (x.2.2.1 = 2 * x.2.2.2.1 + 1 ∧ x.2.2.2.2.1 = 1) ∨ (x.2.2.1 = 3 * x.2.2.2.1 + 1 ∧ x.2.2.2.2.1 = x.2.2.2.1 + 1)) _ h.mem
theorem _root_.Refine.Frazil.Listed.folds (h : Listed p) : Folds p ↔ p.slots.val = 1 := by
  have := h.shape; have := h.sizes; unfold Folds; omega
theorem _root_.Refine.Frazil.Listed.lanes_le (h : Listed p) : 2 ≤ lanes p ∧ lanes p ≤ 9 := by have := h.sizes; rw [h.lanes_eq]; omega
theorem _root_.Refine.Frazil.Listed.bundles_le (h : Listed p) : 143 ≤ bundles p ∧ bundles p ≤ 640 ∧ 1280 ≤ lanes p * bundles p ∧ lanes p * bundles p < 1280 + lanes p := by
  obtain ⟨a, b⟩ := h.lanes_le
  unfold bundles
  generalize lanes p = l at *
  interval_cases l <;> decide
theorem _root_.Refine.Frazil.Listed.panels_le (h : Listed p) (a : ℕ) (ha : a < 2) : p.f.val + 1 ≤ panelSize p a ∧ panelSize p a ≤ p.t.val := by
  have := (by decide : ∀ x ∈ allRows, (x.2.2.2.1 + 1 ≤ x.2.2.2.2.2[0]! ∧ x.2.2.2.2.2[0]! ≤ x.2.1) ∧
    x.2.2.2.1 + 1 ≤ x.2.2.2.2.2[1]! ∧ x.2.2.2.2.2[1]! ≤ x.2.1) _ h.mem
  rw [const_eq] at this
  interval_cases a
  · exact this.1
  · exact this.2
theorem _root_.Refine.Frazil.Listed.sets_le (h : Listed p) : (p.n.val - 1).choose p.f.val ≤ 735471 ∧ p.n.val.choose p.f.val ≤ 1081575 ∧ 3 ≤ p.n.val.choose p.f.val :=
  (by decide +kernel : ∀ x ∈ allRows, (x.2.2.1 - 1).choose x.2.2.2.1 ≤ 735471 ∧ x.2.2.1.choose x.2.2.2.1 ≤ 1081575 ∧ 3 ≤ x.2.2.1.choose x.2.2.2.1) _ h.mem
theorem _root_.Refine.Frazil.Listed.two (h : Listed p) (e : ¬ Three p) : (17 < p.n.val ∧ p.row = .Two ∧ p.last.val = 101) ∨ (p.n.val ≤ 17 ∧ p.row = .Small ∧ p.last.val = 151) := by
  have := h.kind
  have no : (p.t.val, p.n.val) ∉ [(17, 19), (17, 21), (21, 25)] :=
    (by decide : ∀ x ∈ allRows, (x.2.1, x.2.2.1) ∉ [(17, 19), (17, 21), (21, 25)]) _ h.mem
  rw [if_neg e, if_neg no] at this
  by_cases c : 17 < p.n.val
  · left; simpa [c] using this
  · right; simpa [c, Nat.le_of_not_lt c] using this
/-- On these rows three rounds have the turn 0. -/
theorem _root_.Refine.Frazil.Listed.admits (h : Listed p) (o : Order) : Admits p o ↔ o.attempts.val ≤ 128 ∧ o.kits.val ≤ 512 ∧ o.coins.val ≤ 128 ∧
    0 < o.attempts.val + o.kits.val ∧ if Three p then o.turn.val = 0 else o.kits.val = 0 ∧ o.turn.val < p.n.val := by
  unfold Admits; rw [if_neg h.flat]
theorem _root_.Refine.Frazil.Admits.turn {o : Order} (h : Admits p o) (hp : Tabled p) : o.turn.val < p.n.val := by
  have := h.2.2.2.2; have := hp.sizes; split_ifs at * <;> omega
theorem _root_.Refine.Frazil.Admits.two {o : Order} (h : Admits p o) (e : ¬ Three p) : o.kits.val = 0 := by
  have := h.2.2.2.2; rw [if_neg e] at this; exact this.1

/-! ## The bare form -/
theorem _root_.Refine.Frazil.Bare.pulls (h : Bare p) (i : ℕ) : ¬ Pulls p i := by unfold Pulls; rw [h.2.2]; simp
theorem _root_.Refine.Frazil.Bare.half (h : Bare p) : half p = 0 := if_neg (h.pulls 1)
theorem _root_.Refine.Frazil.Bare.redraws (h : Bare p) : ¬ Redraws p := fun c => c.elim (h.pulls 0) (h.pulls 2)
theorem _root_.Refine.Frazil.Bare.guarded (h : Bare p) : ¬ Guarded p := fun c => c h.2.1
theorem _root_.Refine.Frazil.Naming.guarded (h : Naming p) : Guarded p := by obtain ⟨S, e⟩ := h; simp [Guarded, e]
theorem _root_.Refine.Frazil.Bare.naming (h : Bare p) : ¬ Naming p := fun c => h.guarded c.guarded
theorem namedSet_zero (h : ¬ Naming p) : namedSet p = 0 := by
  unfold namedSet; split
  · exact absurd ⟨_, ‹_›⟩ h
  · rfl
theorem widened_plain (h : ¬ Guarded p) (U : ℕ) : widened p U = U := if_neg h
theorem guardsOf_plain (h : ¬ Guarded p) (U : ℕ) : guardsOf p U = U := by
  rw [guardsOf, if_neg fun c : Naming p => h c.guarded, widened_plain h]
theorem asked_plain (h : ¬ Naming p) (b : Common.Bytes) : asked p b = .ok (p, b) ∧ bodyOf p b = .ok b := ⟨if_pos h, if_pos h⟩
theorem _root_.Refine.Frazil.Tabled.half_zero (h : Tabled p) (c : ¬ Redraws p) : half p = 0 := by
  refine if_neg fun e : Pulls p 1 => c (.inl ((h.levers fun z => ?_).2.2.2.2.2.1 e))
  unfold Pulls at e; rw [z] at e; simp at e
theorem _root_.Refine.Frazil.Bare.ringBits (h : Bare p) (a : ℕ) : ringBits p a = (rowOf p).n - a := by
  rw [Frazil.ringBits, h.half, Nat.add_zero]

/-! ## Numbers that each profile has -/
theorem cells_mem (p : Profile) : cells p = 128 ∨ cells p = 16 ∨ cells p = 32 := by
  unfold cells rowOf; cases p.row <;> simp [MoulinTables.Row.cells]
theorem half_le (p : Profile) : half p ≤ 1 := by unfold half; split_ifs <;> omega
theorem ringBits_le (p : Profile) : 17 ≤ ringBits p 0 ∧ ringBits p 0 ≤ 19 ∧ ringBits p 1 = ringBits p 0 - 1 := by
  have := half_le p
  unfold ringBits rowOf; cases p.row <;> simp [MoulinTables.Row.n] <;> omega
theorem heldBits_le (p : Profile) : ringBits p 0 ≤ heldBits p ∧ heldBits p ≤ 22 := by
  have := ringBits_le p; unfold heldBits; split_ifs <;> omega
theorem scale_le (p : Profile) : 43 ≤ scaleOf p 1 ∧ scaleOf p 1 ≤ 86 ∧ scaleOf p 0 = 12 * scaleOf p 1 := by
  unfold scaleOf rowOf MoulinTables.Row.k₁; cases p.row <;> simp [MoulinTables.Row.k₂]
theorem gain_eq (p : Profile) : (rowOf p).gain = 60392640 / (2 * scaleOf p 0) ∧ (rowOf p).gain ≤ 58520 := by
  unfold scaleOf rowOf; cases p.row <;> decide
theorem P_eq : P = 506115506930881 := by decide
theorem primes_mem (p : Profile) : (setCount p < 2 ^ 15 ∧ primes p = [31, 37, 41, 43, 47] ∧ M₀ p = 95041567) ∨
    (2 ^ 15 ≤ setCount p ∧ primes p = [41, 43, 47, 53, 59] ∧ M₀ p = 259106347) := by
  unfold M₀ primes; split_ifs with c
  · exact .inl ⟨c, rfl, by decide⟩
  · exact .inr ⟨by omega, rfl, by decide⟩
theorem M₀_le (p : Profile) : 2 ^ 26 < M₀ p ∧ M₀ p < 2 ^ 28 := by rcases primes_mem p with h | h <;> rw [h.2.2] <;> decide
theorem m₀_le (p : Profile) : 2 ^ 26 < m₀ p ∧ m₀ p ≤ P := by
  have := M₀_le p; have := P_eq; unfold m₀; split_ifs <;> omega
theorem everyone_lt (p : Profile) : everyone p < 2 ^ p.n.val := Nat.sub_lt (Nat.two_pow_pos _) one_pos
theorem _root_.Refine.Frazil.Serves.deg {t : seed_engine.keys.Terms} (h : Serves t p) : degreeOf t = deg p := by
  unfold degreeOf Frazil.deg; rw [h.1, h.2.2]
theorem _root_.Refine.Frazil.Serves.slot {t : seed_engine.keys.Terms} (h : Serves t p) (s : ℕ) : slotE t s = slotK p s := by
  unfold slotE slotK slotAt; rw [h.deg, h.1]
  split_ifs
  · exact (digits_zero _).symm
  · rfl
theorem cut_le (h : Tabled p) (n : ℕ) : cut p n 0 = 0 ∧ cut p n p.n.val = n ∧ ∀ a b, a ≤ b → cut p n a ≤ cut p n b := by
  have := h.sizes
  refine ⟨by simp [cut], Nat.mul_div_cancel _ (by omega), fun a b e => Nat.div_le_div_right (Nat.mul_le_mul_left _ e)⟩
theorem inSlot_le (h : Tabled p) (count s : ℕ) : inSlot p count s ≤ count := by
  have := h.sizes
  unfold inSlot
  refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
  have : count ≤ p.slots.val * count := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_succ]; omega
/-- Place i of slot s holds item i κ + s. -/
theorem lt_inSlot {count s i : ℕ} (hs : s < p.slots.val) : i < inSlot p count s ↔ i * p.slots.val + s < count := by
  unfold inSlot
  rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.add_mul]
  omega

/-! ## Sets -/
theorem mem_rising {U j : ℕ} : j ∈ rising U ↔ j < 32 ∧ U.testBit j := by simp [rising]
theorem rising_sorted (U : ℕ) : (rising U).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem rising_nodup (U : ℕ) : (rising U).Nodup := List.nodup_range.filter _
theorem rising_toFinset (U : ℕ) : (rising U).toFinset = members U := by ext j; simp [mem_rising, members]
theorem rising_length (U : ℕ) : (rising U).length = (members U).card := by
  rw [← rising_toFinset, List.toFinset_card_of_nodup (rising_nodup U)]
theorem rising_le (U : ℕ) : (rising U).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
theorem rising_lt {U n j : ℕ} (hU : U < 2 ^ n) (h : j ∈ rising U) : j < n := by
  by_contra c
  have := (mem_rising.1 h).2
  rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at this
  cases this
theorem rising_everyone (h : p.n.val ≤ 32) : rising (everyone p) = List.range p.n.val := by
  have e : List.range 32 = List.range p.n.val ++ List.range' p.n.val (32 - p.n.val) := by
    rw [List.range_eq_range', List.range_eq_range', show List.range' p.n.val (32 - p.n.val) = List.range' (0 + p.n.val) (32 - p.n.val) by simp,
      List.range'_append_1]
    congr 1; omega
  rw [rising, e, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
  · intro j hj; have := List.mem_range'_1.1 hj; simp [everyone]; omega
  · intro j hj; simpa [everyone] using hj

/-! ## Arcs -/
theorem testBit_sum (s : Finset ℕ) (j : ℕ) : (∑ i ∈ s, 2 ^ i).testBit j = decide (j ∈ s) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
theorem testBit_arc (a c j : ℕ) : (arc p a c).testBit j = decide (j < p.n.val ∧ ∃ i < c, (a + i) % p.n.val = j) := by
  rw [arc, testBit_sum]; simp
theorem arc_lt (a c : ℕ) : arc p a c < 2 ^ p.n.val := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  rw [testBit_arc]; simp; omega
theorem arc_zero (a : ℕ) : arc p a 0 = 0 := by simp [arc]
theorem arc_succ (hn : 0 < p.n.val) (a c : ℕ) : arc p a (c + 1) = arc p a c ||| 2 ^ ((a + c) % p.n.val) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_or, testBit_arc, testBit_arc, Nat.testBit_two_pow, ← Bool.decide_or, decide_eq_decide]
  constructor
  · rintro ⟨a1, i, hi, e⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with x | rfl
    · exact .inl ⟨a1, i, x, e⟩
    · exact .inr e
  · rintro (⟨a1, i, hi, e⟩ | e)
    · exact ⟨a1, i, by omega, e⟩
    · exact ⟨e ▸ Nat.mod_lt _ hn, c, by omega, e⟩
theorem members_arc (hn : p.n.val ≤ 32) (h0 : 0 < p.n.val) (a c : ℕ) : members (arc p a c) = (Finset.range c).image fun i => (a + i) % p.n.val := by
  ext j
  simp only [members, Finset.mem_filter, Finset.mem_range, testBit_arc, decide_eq_true_eq, Finset.mem_image]
  constructor
  · rintro ⟨-, -, i, hi, e⟩; exact ⟨i, hi, e⟩
  · rintro ⟨i, hi, e⟩
    have := Nat.mod_lt (a + i) h0
    exact ⟨by omega, by omega, i, hi, e⟩
theorem card_arc (hn : p.n.val ≤ 32) {c : ℕ} (hc : c ≤ p.n.val) (a : ℕ) : (members (arc p a c)).card = c := by
  rcases Nat.eq_zero_or_pos c with rfl | pos
  · simp [arc_zero, members]
  rw [members_arc hn (by omega), Finset.card_image_of_injOn, Finset.card_range]
  intro i hi k hk e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hk
  exact (Nat.ModEq.add_left_cancel' a e).eq_of_lt_of_lt (by omega) (by omega)
theorem length_arc (hn : p.n.val ≤ 32) {c : ℕ} (hc : c ≤ p.n.val) (a : ℕ) : (rising (arc p a c)).length = c := by
  rw [rising_length, card_arc hn hc]
theorem panel_loose (h : Loose p) (a x k : ℕ) : panel p a x k = arc p (x + k) (panelSize p a) := if_neg h.loose
theorem garblers_loose (h : Loose p) (τ a : ℕ) : garblers p τ a = arc p (τ + a * (p.f.val + 1)) (p.f.val + 1) := if_neg h.loose
theorem rowPanel_loose (h : Loose p) (τ a : ℕ) : rowPanel p τ a = arc p (τ + a * (p.f.val + 1)) (2 * p.f.val + 1) := if_neg h.loose
theorem panel_lt (h : Loose p) (a x k : ℕ) : panel p a x k < 2 ^ p.n.val := panel_loose h a x k ▸ arc_lt ..
theorem garblers_lt (h : Loose p) (τ a : ℕ) : garblers p τ a < 2 ^ p.n.val := garblers_loose h τ a ▸ arc_lt ..
theorem rowPanel_lt (h : Loose p) (τ a : ℕ) : rowPanel p τ a < 2 ^ p.n.val := rowPanel_loose h τ a ▸ arc_lt ..
theorem length_garblers (h : Loose p) (τ a : ℕ) : (rising (garblers p τ a)).length = p.f.val + 1 ∧
    (rising (rowPanel p τ a)).length = 2 * p.f.val + 1 := by
  have := h.sizes
  rw [garblers_loose h, rowPanel_loose h]
  exact ⟨length_arc (by omega) (by omega) _, length_arc (by omega) (by omega) _⟩
theorem length_panel (h : Loose p) {a : ℕ} (ha : a < 2) (x k : ℕ) : (rising (panel p a x k)).length = panelSize p a := by
  have := h.sizes; have := h.panels_le a ha
  rw [panel_loose h]
  exact length_arc (by omega) (by omega) _
theorem _root_.Refine.Frazil.Loose.served (h : Loose p) : Served p := ⟨h.toTabled, fun c => absurd c h.loose⟩
instance : Coe (Loose p) (Served p) := ⟨Loose.served⟩
instance : Coe (Served p) (Tabled p) := ⟨Served.toTabled⟩

end Refine.Frazil.Proof
