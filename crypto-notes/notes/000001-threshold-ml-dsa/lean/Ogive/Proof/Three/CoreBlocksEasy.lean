import Ogive.Proof.Three.CoreRel
/-! # The last game and the core: calls that draw nothing -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {α : Type}

section
variable {γ δ γ' δ' : Type} {g : Table Γ} {A : Mat} {x : Pair} {w w' : Written Γ} {T T' : Lazy Γ} {σ σ' : CoreState Γ}
/-- Sure first steps on both sides. -/
theorem le_then {p : C Γ γ} {f : γ → C Γ δ} {q : Front.Code Γ γ'} {f' : γ' → Front.Code Γ δ'} {a a'} {r} (hl : lsem g A p w T = .pure ((a, w'), T'))
    (hr : rsem g A x q σ = .pure (a', σ')) (h : Le (lsem g A (f a) w' T') (rsem g A x (f' a') σ') r) : Le (lsem g A (p >>= f) w T) (rsem g A x (q >>= f') σ) r := by
  rw [lsem_bind, hl, PMF.pure_bind, rsem_bind, hr, PMF.pure_bind]; exact h
end
theorem tie_ora (z : Ora .three Γ) : Tie (.ora z) := by
  intro g a x β e w T σ _ rel _
  simp only [step, Front.answer]
  rw [lsem_map, lsem_open _ _ _ _ (noDraw_answer z), rsem_map, rsem_pub _ _ _ _ _ (noDraw_answer z), PMF.pure_map, PMF.pure_map]
  exact Le.pure (.inr ⟨rfl, rel.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
theorem tie_name (r : Ask .three Γ) (places) : Tie (.name r places) := by
  intro g a x β e w T σ _ rel _
  simp only [step, Front.answer]
  rw [lsem_map, rsem_map]
  cases β.key with
  | none => exact Le.map (Le.pure (.inr ⟨rfl, rel⟩))
  | some k =>
    have o : Only Overt (naming (.of a k.2) r places) := only_naming (fun _ => trivial) fun _ _ => trivial
    simp only [Option.elim]
    rw [lsem_overt _ _ _ _ o, rsem_run _ _ _ _ _ o.noDraw]
    exact Le.map (Le.pure (.inr ⟨rfl, rel⟩))
theorem no_lists {v : Way} {β : Books Γ} {e : Extra Γ} (t : Tidy v β e) (k : β.key = none) (i d l) : β.lists (i, d) ≠ some l := fun h => by
  obtain ⟨P, hP, -⟩ := t.lists.lists i d l h
  have := (t.blocks.pools _ _ hP).2.1
  rw [k] at this; cases this
theorem tie_deal (rest : Γ.Party → Pair) : Tie (.deal rest) := by
  intro g a x β e w T σ td rel al
  have k : β.key = none := al.1 (by decide)
  have k' : σ.key = none := by rw [rel.key.1, k]; rfl
  simp only [step, Front.answer]
  rw [rsem_map, rsem_core]
  simp only [Core.answer, k', Option.isSome_none, Bool.false_eq_true, if_false]
  refine Le.mapRight (Le.pure (.inr ⟨rfl, ⟨rfl, fun _ h => by cases h; rfl⟩, rel.2, rel.3, fun z n => ?_, rel.5, rel.6, rel.7, rel.8,
    fun i d l _ h => (no_lists td k i d l h).elim, fun i d l _ _ _ h => (no_lists td k i d l h).elim⟩))
  have := rel.4 z n; cases z <;> exact this
theorem tie_take (i : Γ.Party) (pid b K sd) : Tie (.take i pid b K sd) := by
  intro g a x β e w T σ _ rel _
  simp only [step, Front.answer]
  cases β.seat i pid with
  | none => exact Le.pure (.inr ⟨rfl, rel⟩)
  | some P => cases β.opens (i, pid, b) with
    | none => exact Le.pure (.inr ⟨rfl, rel⟩)
    | some o =>
      simp only [take, Front.take]
      refine le_then (a := fun l => view g w (pt (.commit pid b K (P.S l) (sd l)))) (a' := fun l => view g w (pt (.commit pid b K (P.S l) (sd l))))
        (lsem_each_pure g a.2 w T fun l => lsem_overt g a.2 w T (only_H (x := .commit pid b K (P.S l) (sd l)) trivial))
        (rsem_each_pure g a.2 x σ fun l => rsem_run g a.2 w x σ (noDraw_H (.commit pid b K (P.S l) (sd l)))) ?_
      generalize (fun l => view g w (pt (Point.commit pid b K (P.S l) (sd l)))) = y
      rw [rsem_pure]
      cases sums K o.cm o.sum y with
      | none => exact Le.pure (.inr ⟨rfl, rel.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
      | some v =>
        simp only [Option.elim]
        split_ifs
        exacts [Le.pure (.inr ⟨rfl, rel.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩), le_odd]
theorem lsem_coin (g : Table Γ) (A w T pid S p d c) : lsem g A (sec (.coin pid S p d c)) w T = .pure ((false, w), T) := by rw [lsem_sec]; rfl
theorem lsem_guess (g : Table Γ) (A w T S p lb c) : lsem g A (sec (.guess S p lb c)) w T = .pure ((false, w), T) := by rw [lsem_sec]; rfl
theorem tie_coin (i : Γ.Party) (d c) : Tie (.coin i d c) := by
  intro g a x β e w T σ _ rel _
  simp only [step, Front.answer]
  cases ha : β.at i d with
  | none => exact Le.pure (.inr ⟨rfl, rel⟩)
  | some y =>
    obtain ⟨l, P⟩ := y
    have o {U : Ora .three Γ → Prop} (h : ∀ c i, Streams U l.pid P.S c (.half d i)) : Only U (own P.p (halves l.pid P.S d)) := only_own fun c _ => only_halves (h c)
    have q : Only Quiet (own P.p (halves l.pid P.S d)) := o fun _ _ => ⟨trivial, fun _ => trivial⟩
    simp only [Option.elim, coin]
    rw [rsem_map, rsem_run _ _ _ _ _ q.noDraw, PMF.pure_map]
    split_ifs with lv
    · rw [lsem_map, lsem_run _ _ _ _ q, PMF.pure_map]
      split_ifs with h
      · refine Le.pure (.inr ⟨by simp [lv, h], rel.1, rel.2, rel.3, fun z n => ?_, rel.5, rel.6, rel.7, fun i' d' c' l' P' hc ha' => ?_, rel.9, rel.10⟩)
        · have := rel.4 z n; cases z <;> exact this
        · by_cases k : (i', d') = (i, d)
          · cases k; rw [show β.at i d = _ from ha] at ha'; cases ha'
            cases (update_self ..).symm.trans hc; exact h
          · exact rel.8 i' d' c' l' P' ((update_of_ne k ..).symm.trans hc) ha'
      · exact Le.pure (.inr ⟨by simp [h], rel⟩)
    · rw [lsem_bind, lsem_coin, PMF.pure_bind]
      exact Le.pure (.inr ⟨by simp [lv], rel⟩)
theorem at_of_lists {v : Way} {β : Books Γ} {e : Extra Γ} (t : Tidy v β e) {i d l} (h : β.lists (i, d) = some l) : ∃ P, β.at i d = some (l, P) := by
  obtain ⟨P, hP, -⟩ := t.lists.lists i d l h
  exact ⟨_, by simp only [Books.at, h, Books.seat, Option.bind_eq_bind, Option.bind_some, show β.pools l.pid = some P from hP]; rfl⟩
theorem tie_shows (i : Γ.Party) (d value) : Tie (.shows i d value) := by
  intro g a x β e w T σ td rel al
  have gv : (β.gave (i, d)).isSome := (al.1 (by decide)).1
  simp only [step, Front.answer]
  cases hl : β.lists (i, d) with
  | none => rw [(td.lists.empty _ hl).2.1] at gv; cases gv
  | some l =>
    obtain ⟨P, ha⟩ := at_of_lists td hl
    simp only [ha, Option.elim, shows]
    rw [rsem_pure]
    split_ifs with s h
    · exact Le.pure (.inr ⟨by simp [h], rel.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
    · exact Le.pure (.inr ⟨by simp [h], rel.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
    · rw [lsem_bind, lsem_guess, PMF.pure_bind]
      have : β.sealed (i, d) ≠ some value := fun h => s (by rw [h]; rfl)
      exact Le.pure (.inr ⟨by simp [this], rel.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
end Ogive.Three.Proof.CoreTie
