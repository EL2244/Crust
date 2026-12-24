import GyreHelped.Engine.Proof.Carry.Middle
import GyreHelped.Engine.Proof.Carry.Law.Couple
import Gyre.Engine.Proof.Oracle
/-! # Two tables of the private oracles, merged into one

Against the bare layer, the values of the pads and of `G` lie in two places: the simulator's own table (with its table of `G` in
place of its own oracle `G`) and the bare layer's tables. In the middle game they lie in one table. `Merge` says that the one table
holds the simulator's value where there is one and the bare layer's otherwise, and keeps two facts that make each read agree: a
value that only the bare layer holds is under a name that was handed off, and a value of the simulator's under a name is the bare
layer's too, or the name is the simulator's own, one that was taken and never handed off. -/
noncomputable section
namespace GyreHelped.Engine.MidLaw
open Classical Function Common

variable {p : Setup} {L : Layer.LockField}

/-- A table of the private oracles. -/
abbrev OTab (p : Setup) (L : Layer.LockField) := (o : Oracle p L) → Option o.Reply
/-- The private oracles, drawn as they are read. -/
abbrev tab (p : Setup) (L : Layer.LockField) := Gyre.Engine.tableHost (Oracle.law (p := p) (L := L))
theorem tab_some {T : OTab p L} {o : Oracle p L} {v : o.Reply} (h : T o = some v) : tab p L (.inr o) T = .pure (v, T) := by
  simp only [Gyre.Engine.tableHost, h]
theorem tab_none {T : OTab p L} {o : Oracle p L} (h : T o = none) :
    tab p L (.inr o) T = (Oracle.law o).map fun v => (v, update T o (some v)) := by
  simp only [Gyre.Engine.tableHost, h]
/-- After a read the table holds the value that was read. -/
theorem tab_holds {T : OTab p L} {o : Oracle p L} {r : o.Reply × OTab p L} (hr : r ∈ (tab p L (.inr o) T).support) :
    r.2 o = some r.1 := by
  cases h : T o with
  | some v => rw [tab_some h] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | none =>
    rw [tab_none h] at hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact update_self (f := T) ..
theorem law_ask (T : OTab p L) (o : Oracle p L) :
    lawWith (tab p L) (ask o : Act p L Empty (fun _ => Unit) o.Reply) T = tab p L (.inr o) T := lawWith_call _ _ _

/-- The attempt that a pad or a point of `G` names. -/
def nameOf : Oracle p L → Option (Name p)
  | .g y => some y.1.1
  | .pad1 d => some d.1
  | .pad2 d => some d.1
  | .pad3 d => some d.1
  | _ => none

/-- The one table `T` merges the simulator's values `U` and the bare layer's `B`. -/
structure Merge (Lent Own : Name p → Prop) (U B T : OTab p L) : Prop where
  merged : ∀ o, T o = (U o).or (B o)
  lent : ∀ o, U o = none → B o ≠ none → ∃ a, nameOf o = some a ∧ Lent a
  own : ∀ o v a, U o = some v → nameOf o = some a → B o = some v ∨ Own a

namespace Merge
variable {Lent Own Lent' Own' : Name p → Prop} {U B T : OTab p L} {o : Oracle p L}
theorem mono (m : Merge Lent Own U B T) (h1 : ∀ a, Lent a → Lent' a) (h2 : ∀ a, Own a → Own' a) : Merge Lent' Own' U B T :=
  ⟨m.merged, fun o h h' => (m.lent o h h').imp fun a ha => ⟨ha.1, h1 a ha.2⟩,
    fun o v a h h' => (m.own o v a h h').imp_right (h2 a)⟩
/-- Under a name that is not the simulator's own, the one table holds the bare layer's value. -/
theorem read_bare (m : Merge Lent Own U B T) {a : Name p} (ha : nameOf o = some a) (hn : ¬ Own a) : T o = B o := by
  rw [m.merged]
  cases h : U o with
  | none => rfl
  | some v => exact ((m.own o v a h ha).resolve_right hn).symm
/-- Under no name, or a name that was not handed off, the one table holds the simulator's value. -/
theorem read_sim (m : Merge Lent Own U B T) (hn : ∀ a, nameOf o = some a → ¬ Lent a) : T o = U o := by
  rw [m.merged]
  cases h : U o with
  | some v => rfl
  | none =>
    by_contra hb
    obtain ⟨a, ha, hl⟩ := m.lent o h hb
    exact hn a ha hl
/-- A fresh value of the bare layer, under a name that was handed off. -/
theorem put_bare (m : Merge Lent Own U B T) {a : Name p} (ha : nameOf o = some a) (hl : Lent a) (hT : T o = none)
    (v : o.Reply) : Merge Lent Own U (update B o (some v)) (update T o (some v)) := by
  have hU : U o = none := by have := m.merged o; rw [hT] at this; exact (Option.or_eq_none_iff.1 this.symm).1
  refine ⟨fun o' => ?_, fun o' h h' => ?_, fun o' w a' h h' => ?_⟩
  · by_cases e : o' = o
    · subst e; simp [hU]
    · simp only [update_of_ne e, m.merged]
  · by_cases e : o' = o
    · subst e; exact ⟨a, ha, hl⟩
    · rw [update_of_ne e] at h'; exact m.lent o' h h'
  · by_cases e : o' = o
    · subst e; rw [hU] at h; cases h
    · rw [update_of_ne e]; exact m.own o' w a' h h'
/-- A fresh value of the simulator, under no name or a name of its own. -/
theorem put_sim (m : Merge Lent Own U B T) (ho : ∀ a, nameOf o = some a → Own a) (v : o.Reply) :
    Merge Lent Own (update U o (some v)) B (update T o (some v)) := by
  refine ⟨fun o' => ?_, fun o' h h' => ?_, fun o' w a' h h' => ?_⟩
  · by_cases e : o' = o
    · subst e; simp
    · simp only [update_of_ne e, m.merged]
  · by_cases e : o' = o
    · subst e; simp at h
    · rw [update_of_ne e] at h; exact m.lent o' h h'
  · by_cases e : o' = o
    · subst e; exact .inr (ho a' h')
    · rw [update_of_ne e] at h; exact m.own o' w a' h h'
/-- The simulator copies a value that the bare layer holds. -/
theorem copy (m : Merge Lent Own U B T) (hU : U o = none) {v : o.Reply} (hB : B o = some v) :
    Merge Lent Own (update U o (some v)) B T := by
  refine ⟨fun o' => ?_, fun o' h h' => ?_, fun o' w a' h h' => ?_⟩
  · by_cases e : o' = o
    · subst e; simp [m.merged, hU, hB]
    · simp only [update_of_ne e, m.merged]
  · by_cases e : o' = o
    · subst e; simp at h
    · rw [update_of_ne e] at h; exact m.lent o' h h'
  · by_cases e : o' = o
    · subst e; rw [update_self] at h; exact .inl (hB.trans h)
    · rw [update_of_ne e] at h; exact m.own o' w a' h h'
/-- A fresh value that both the simulator and the bare layer store. -/
theorem put_both (m : Merge Lent Own U B T) (v : o.Reply) :
    Merge Lent Own (update U o (some v)) (update B o (some v)) (update T o (some v)) := by
  refine ⟨fun o' => ?_, fun o' h h' => ?_, fun o' w a' h h' => ?_⟩
  · by_cases e : o' = o
    · subst e; simp
    · simp only [update_of_ne e, m.merged]
  · by_cases e : o' = o
    · subst e; simp at h
    · rw [update_of_ne e] at h h'; exact m.lent o' h h'
  · by_cases e : o' = o
    · subst e; rw [update_self] at h ⊢; exact .inl h
    · rw [update_of_ne e] at h ⊢; exact m.own o' w a' h h'
end Merge

/-! ## The two tables -/

/-- The bare layer's pads and values of `G`, as a table of the private oracles. -/
def bareTab (b : Bare.State (Name p) L p.N) : OTab p L
  | .g y => b.table y
  | .pad1 d => b.pads1 d
  | .pad2 d => b.pads2 d
  | .pad3 d => b.pads3 d
  | _ => none
/-- The simulator's values: its table of `G` in place of its own oracle `G`. -/
def simTab (c : GCache p L) (T : OTab p L) : OTab p L
  | .g y => c y
  | o => T o

section Updates
variable (b : Bare.State (Name p) L p.N)
theorem bareTab_table {i : DecidableEq (GIn p L)} (y : GIn p L) (v : Fin 640 → Fq) :
    bareTab { b with table := @update _ _ i b.table y (some v) } = update (bareTab b) (.g y) (some v) := by
  funext o
  by_cases e : o = .g y
  · subst e; simp [bareTab]
  · rw [update_of_ne e]
    cases o <;> try rfl
    exact update_of_ne (fun h => e (congrArg _ h)) ..
theorem bareTab_pads1 {i : DecidableEq (Bare.D1 (Name p))} (d : Bare.D1 (Name p)) (v : Fin p.N → Fin 308 → Fq) :
    bareTab { b with pads1 := @update _ _ i b.pads1 d (some v) } = update (bareTab b) (.pad1 d) (some v) := by
  funext o
  by_cases e : o = .pad1 d
  · subst e; simp [bareTab]
  · rw [update_of_ne e]
    cases o <;> try rfl
    exact update_of_ne (fun h => e (congrArg _ h)) ..
theorem bareTab_pads2 {i : DecidableEq (Bare.D2 (Name p))} (d : Bare.D2 (Name p)) (v : Fin p.N → Vec 5 Fq × Vec 6 Fq) :
    bareTab { b with pads2 := @update _ _ i b.pads2 d (some v) } = update (bareTab b) (.pad2 d) (some v) := by
  funext o
  by_cases e : o = .pad2 d
  · subst e; simp [bareTab]
  · rw [update_of_ne e]
    cases o <;> try rfl
    exact update_of_ne (fun h => e (congrArg _ h)) ..
theorem bareTab_pads3 {i : DecidableEq (Bare.D3 (Name p))} (d : Bare.D3 (Name p)) (v : Fin p.N → Layer.Third L p.N) :
    bareTab { b with pads3 := @update _ _ i b.pads3 d (some v) } = update (bareTab b) (.pad3 d) (some v) := by
  funext o
  by_cases e : o = .pad3 d
  · subst e; simp [bareTab]
  · rw [update_of_ne e]
    cases o <;> try rfl
    exact update_of_ne (fun h => e (congrArg _ h)) ..
variable (c : GCache p L) (T : OTab p L)
/-- A value of `G` in the simulator's table, whatever its own oracle `G` holds. -/
theorem simTab_cache {i : DecidableEq (GIn p L)} (y : GIn p L) (v : Fin 640 → Fq) (T' : OTab p L)
    (hT : ∀ o, (∀ y, o ≠ .g y) → T' o = T o) :
    simTab (@update _ _ i c y (some v)) T' = update (simTab c T) (.g y) (some v) := by
  funext o
  by_cases e : o = .g y
  · subst e; simp [simTab]
  · rw [update_of_ne e]
    cases o with
    | g y' => exact update_of_ne (fun h => e (congrArg _ h)) ..
    | _ => exact hT _ fun _ h => by cases h
theorem simTab_other {o : Oracle p L} (ho : ∀ y, o ≠ .g y) : simTab c T o = T o := by
  cases o with
  | g y => exact (ho y rfl).elim
  | _ => rfl
theorem simTab_update {o : Oracle p L} (ho : ∀ y, o ≠ .g y) (v : o.Reply) :
    simTab c (update T o (some v)) = update (simTab c T) o (some v) := by
  funext o'
  by_cases e : o' = o
  · subst e; rw [update_self, simTab_other _ _ ho, update_self]
  · rw [update_of_ne e]
    cases o' with
    | g y => rfl
    | _ => exact update_of_ne e ..
end Updates
end GyreHelped.Engine.MidLaw
