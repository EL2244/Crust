import GyreHelped.Links.Proof.Places.Cut
import GyreHelped.Engine.Proof.Lazy.Keeps
/-! # The parties' code deals small counts -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common Common.Channels GyreHelped.Engine GyreHelped.Engine.Lazy
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (sees : Role p → Prop)

theorem prepare_counts {k : ℕ} (x : Links.Proc p L k) (d : Bool) :
    Leaves (fun y => y.core.counts = x.core.counts) (prepare (κ := κ) sees x d) := by
  unfold prepare
  dsimp only
  repeat' (first
    | exact rfl
    | refine leaves_pure _ ?_
    | refine leaves_bind_all _ fun _ => ?_
    | split)
theorem step_few {k : ℕ} {α : Type} (n j node echo sent last) (c : Plan k Fq α) (st : Step p) (x : Links.Proc p L k)
    (hc : ∀ a b d, c = .deal a b d → a ≤ 2 ^ 24 ∧ b ≤ 2 ^ 24) (few : Few x.core) :
    Leaves (fun y => Few y.2.core) (stepProc (κ := κ) sees n j node echo sent last c st x) := by
  unfold stepProc
  dsimp only
  split
  · exact few
  split
  case h_1 a b d =>
    refine leaves_bind (leaves_mono (prepare_counts sees x true) fun y hy => leaves_bind_all _ fun _ => ?_)
    have : Few ({ y.core with counts := y.core.counts ++ [⟨a, b⟩] } : Engine.Proc p k) := fun c hc' => by
      rcases List.mem_append.1 hc' with h | h
      · exact few c (hy ▸ h)
      · rw [List.mem_singleton.1 h]; exact hc a b d rfl
    exact leaves_bind_all (call _) fun _ => this
  case h_2 =>
    refine leaves_bind (leaves_mono (prepare_counts sees x false) fun y hy => ?_)
    have : Few y.core := fun c h => few c (hy ▸ h)
    exact leaves_bind_all (call _) fun _ => leaves_map _ (leaves_all _ fun _ => this)
  all_goals
    repeat' (first
      | exact few
      | refine leaves_map _ (leaves_all _ fun _ => few)
      | refine leaves_bind_all (call _) fun _ => ?_
      | refine leaves_bind_all (tested ..) fun _ => ?_
      | refine leaves_bind_all (eachOf _) fun _ => ?_
      | split)
theorem neat_set {k : ℕ} {l : List (Links.Proc p L k)} (h : ∀ x ∈ l, Few x.core) (n : ℕ) {y : Links.Proc p L k} (hy : Few y.core) :
    ∀ x ∈ l.set n y, Few x.core := fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ hy
theorem neat_add {k : ℕ} {l : List (Links.Proc p L k)} (h : ∀ x ∈ l, Few x.core) {y : Links.Proc p L k} (hy : y.core.counts = []) :
    ∀ x ∈ l ++ [y], Few x.core := fun x hx => by
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]; intro c hc; rw [hy] at hc; cases hc

variable (E : Rho → Mat) (sl : Key.Slots L)
attribute [local irreducible] Fit batch in
theorem fit_sign (x : Links.Proc p L p.κ) (V) : ∃ P, Fit P (2 ^ 26) ∧ x.signAt E V = P.run V := by
  unfold Links.Proc.signAt
  split
  · exact ⟨_, fit_groups p.toGeometry _ _ _ _ _, rfl⟩
  · exact ⟨.stop, fit_stop _, (Shape.run_stop V).symm⟩
theorem sign_deals (x : Links.Proc p L p.κ) (V) {a b d} (e : x.signAt E V = .deal a b d) : a ≤ 2 ^ 24 ∧ b ≤ 2 ^ 24 := by
  obtain ⟨P, f, h⟩ := fit_sign E x V
  exact f.deals (h.symm.trans e)
theorem sign_shows (x : Links.Proc p L p.κ) (V) {v d} (e : x.signAt E V = .show v d) : coversUsed V + v.length ≤ 2 ^ 26 := by
  obtain ⟨P, f, h⟩ := fit_sign E x V
  exact f.shows (h.symm.trans e)
theorem key_deals (x : Links.Proc p L 1) (V) {a b d} (e : x.keyAt E sl V = .deal a b d) : a ≤ 2 ^ 24 ∧ b ≤ 2 ^ 24 :=
  (fit_keyPlan E sl x.table x.core V).deals e
theorem key_shows (x : Links.Proc p L 1) (V) {v d} (e : x.keyAt E sl V = .show v d) : coversUsed V + v.length ≤ 2 ^ 26 :=
  (fit_keyPlan E sl x.table x.core V).shows e

theorem proc_neat (n : PId) (st : Step p) {s : State p L} (h : Neat s) :
    Leaves (fun y => Neat y.2) (Links.procStep (κ := κ) sees E sl n st s) := by
  unfold Links.procStep
  split
  · split
    · rename_i x hx
      split
      · exact leaves_map _ (leaves_mono (step_few sees _ _ _ _ _ _ _ _ x (fun _ _ _ => sign_deals E x _)
          (h.batches x (List.mem_of_getElem? hx))) fun y hy => ⟨neat_set h.batches _ hy, h.keys⟩)
      · exact h
    · exact h
  · split
    · rename_i x hx
      have few := h.keys x (List.mem_of_getElem? hx)
      split
      · have deals := fun a b d => key_deals E sl x x.core.view (a := a) (b := b) (d := d)
        dsimp only
        generalize x.keyAt E sl x.core.view = c at deals
        split
        · split
          · exact h
          · refine leaves_bind_all _ fun kid => leaves_bind_all _ fun _ => leaves_bind (leaves_mono
              (step_few sees _ _ _ _ _ _ _ _ { x with kid := some kid } deals few) fun y hy => leaves_bind_all _ fun _ => ?_)
            exact ⟨h.batches, neat_set h.keys _ hy⟩
        · refine leaves_map _ (leaves_mono (step_few sees _ _ _ _ _ _ _ _ x deals few) fun y hy => ?_)
          split
          · split_ifs <;> exact ⟨h.batches, neat_set h.keys _ hy⟩
          · exact ⟨h.batches, neat_set h.keys _ hy⟩
      · split
        · split
          · exact leaves_bind (leaves_mono (prepare_counts sees x true) fun y hy => leaves_bind_all _ fun _ =>
              ⟨h.batches, neat_set h.keys _ fun c hc => few c (hy ▸ hc)⟩)
          · exact h
        · exact h
    · exact h

theorem partiesNeat : PartiesNeat := by
  intro p L sl κ sees cap H E mv s _ _ h
  cases mv with
  | step n st => exact proc_neat sees E sl n st h
  | join n ns =>
    simp only [Links.answerWith]
    split
    · rename_i x hx
      split
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
          ⟨neat_set h.batches _ (h.batches x (List.mem_of_getElem? hx)), h.keys⟩
      · exact h
    · exact h
  | _ =>
    simp only [Links.answerWith]
    repeat' (first
      | exact h
      | exact Neat.mk h.batches h.keys
      | exact Neat.mk (neat_add h.batches rfl) h.keys
      | exact Neat.mk h.batches (neat_add h.keys rfl)
      | refine leaves_pure _ ?_
      | refine leaves_map _ (leaves_all _ fun _ => ?_)
      | refine leaves_bind_all _ fun _ => ?_
      | split)
end GyreHelped.Links.Places
