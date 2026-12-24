import Mathlib
import Gyre.Async.Proof.Model.BasicAct
set_option linter.unusedSectionVars false
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {x : Proc P A} {fs : List (Fact P A)} {s : Sid P A}

def Mark (s : Sid P A) (l : ℕ) (nm : Name) : Fact P A → Prop
  | .dealt s' _ H => nm.1 = 1 ∧ s' = s ∧ H.b = nm.2.2.1
  | .said st => nm.1 = 4 ∧ st.sid = s ∧ st.b = nm.2.2.1 ∧ st.count = nm.2.2.2
  | .echoed e => nm.1 = 7 ∧ e.dec = some (s, .deal nm.2.2.1) ∨ nm.1 = 8 ∧ e.dec = some (s, .msg nm.2.2.2) ∨
      nm.1 = 9 ∧ e.dec = some (s, .fix)
  | .used s' st run _ => (nm.1 = 10 ∨ nm.1 = 16 ∨ nm.1 = 19) ∧ s' = s ∧ nm.2.1 = some st ∧ run = 1
  | .king s' st run => (nm.1 = 11 ∧ run = nm.2.2.1 ∨ nm.1 = 20 ∧ run = 1) ∧ s' = s ∧ nm.2.1 = some st
  | .digestEchoed dg => nm.1 = 21 ∧ dg.sid = s ∧ nm.2.1 = some dg.st
  | .proved s' st run _ _ => (nm.1 = 22 ∧ run = 1 ∨ (nm.1 = 12 ∨ nm.1 = 13) ∧ run = 2) ∧ s' = s ∧ nm.2.1 = some st
  | .proofEchoed s' st run j _ => nm.1 = 14 ∧ s' = s ∧ nm.2.1 = some st ∧ run = nm.2.2.1 ∧ j = nm.2.2.2
  | .endsOn s' st run j _ => nm.1 = 15 ∧ s' = s ∧ nm.2.1 = some st ∧ run = nm.2.2.1 ∧ j = nm.2.2.2
  | .made s' l' y => (nm.1 = 3 ∨ nm.1 = 5 ∨ nm.1 = 6 ∨ nm.1 = 17 ∨ nm.1 = 18 ∨ nm.1 = 23) ∧ s' = s ∧ l' = l ∧ y.name = nm
  | _ => False

def Fresh (x : Proc P A) (fs : List (Fact P A)) : Prop := ∀ s l y, .made s l y ∈ fs →
  (∃ z ∈ fs, Mark s l y.name z) ∧ (∀ z ∈ x.mem, ¬ Mark s l y.name z) ∧ ∀ y', .made s l y' ∈ fs → y'.name = y.name → y' = y

theorem fresh_none (h : ∀ s l y, Fact.made s l y ∉ fs) : Fresh x fs := fun s l y hy => (h s l y hy).elim

theorem fresh_of {z₀ : Fact P A} (pay : ℕ → Pay P A) (hz : z₀ ∈ fs)
    (only : ∀ s' l y, .made s' l y ∈ fs → s' = s ∧ y = pay l) (mark : ∀ l, Mark s l (pay l).name z₀)
    (old : ∀ l, ∀ z ∈ x.mem, ¬ Mark s l (pay l).name z) : Fresh x fs := fun s' l y hy => by
  obtain ⟨rfl, rfl⟩ := only _ _ _ hy
  exact ⟨⟨z₀, hz, mark l⟩, old l, fun y' hy' _ => (only _ _ _ hy').2⟩

theorem fresh_each {j : ℕ} (pay : ℕ → Pay P A) (nm : Name) (hn : ∀ l, (pay l).name = nm)
    (kind : nm.1 = 3 ∨ nm.1 = 5 ∨ nm.1 = 6 ∨ nm.1 = 17 ∨ nm.1 = 18 ∨ nm.1 = 23)
    (only : ∀ s' l y, .made s' l y ∈ fs → s' = s ∧ y = pay l ∧ l ≠ j ∧ x.madeTo s j l nm = false) : Fresh x fs :=
  fun s' l y hy => by
  obtain ⟨rfl, rfl, hl, ht⟩ := only _ _ _ hy
  refine ⟨⟨_, hy, hn l ▸ kind, rfl, rfl, rfl⟩, fun z hz hm => ?_, fun y' hy' _ => (only _ _ _ hy').2.1⟩
  rw [hn] at hm
  simp only [Proc.madeTo, if_neg hl, List.any_eq_false] at ht
  have := ht z hz
  cases z <;> simp only [Mark] at hm <;> first | omega | (apply this; simpa using hm.2)
theorem fresh_self {j : ℕ} (pay : Pay P A) (nm : Name) (hn : pay.name = nm)
    (kind : nm.1 = 3 ∨ nm.1 = 5 ∨ nm.1 = 6 ∨ nm.1 = 17 ∨ nm.1 = 18 ∨ nm.1 = 23)
    (only : ∀ s' l y, .made s' l y ∈ fs → s' = s ∧ y = pay ∧ l ≠ j ∧ x.madeTo s j l nm = false) : Fresh x fs :=
  fresh_each (fun _ => pay) nm (fun _ => hn) kind only

theorem made_toAll {s' : Sid P A} {j l : ℕ} {pay : ℕ → Pay P A} {y} (h : Fact.made s' l y ∈ toAll s j pay) :
    s' = s ∧ y = pay l := by
  obtain ⟨l', -, ⟨-, e⟩ | ⟨-, e⟩⟩ := mem_toAll h <;> cases e
  exact ⟨rfl, rfl⟩
theorem made_toPosition {s' : Sid P A} {j l l' : ℕ} {pay y : Pay P A} (h : Fact.made s' l' y ∈ [toPosition s j l pay]) :
    s' = s ∧ y = pay ∧ l' ≠ j ∧ l' = l := by
  rw [List.mem_singleton, toPosition] at h
  split at h <;> cases h
  exact ⟨rfl, rfl, ‹_›, rfl⟩

theorem old_used {st l nm} (h : x.usedStep s st 1 = false) (hn : nm.2.1 = some st)
    (k : nm.1 = 10 ∨ nm.1 = 16 ∨ nm.1 = 19) : ∀ z ∈ x.mem, ¬ Mark s l nm z := fun z hz hm => by
  have := List.any_eq_false.1 h z hz
  cases z <;> simp only [Mark] at hm <;> first | omega | (apply this; simp_all)
theorem old_king {st l nm run} (h : x.has (.king s st run) = false) (hn : nm.2.1 = some st)
    (k : nm.1 = 11 ∧ run = nm.2.2.1 ∨ nm.1 = 20 ∧ run = 1) : ∀ z ∈ x.mem, ¬ Mark s l nm z := fun z hz hm => by
  simp only [Proc.has, decide_eq_false_iff_not] at h
  cases z <;> simp only [Mark] at hm <;> first | omega | skip
  obtain ⟨h1, rfl, h2⟩ := hm
  obtain rfl := Option.some.inj (hn.symm.trans h2)
  rename_i run'
  obtain rfl : run = run' := by omega
  exact h hz
theorem old_proved {st l nm run} (h : x.provedIn s st run = false) (hn : nm.2.1 = some st)
    (k : nm.1 = 22 ∧ run = 1 ∨ (nm.1 = 12 ∨ nm.1 = 13) ∧ run = 2) : ∀ z ∈ x.mem, ¬ Mark s l nm z := fun z hz hm => by
  have := List.any_eq_false.1 h z hz
  cases z <;> simp only [Mark] at hm <;> first | omega | skip
  obtain ⟨h1, rfl, h2⟩ := hm
  obtain rfl := Option.some.inj (hn.symm.trans h2)
  exact this (by simp only [true_and, decide_eq_true_eq]; omega)
end Gyre.Async.Digests.Witness
