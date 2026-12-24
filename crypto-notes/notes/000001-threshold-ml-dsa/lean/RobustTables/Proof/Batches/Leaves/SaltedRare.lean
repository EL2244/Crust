import RobustTables.Proof.Batches.Leaves.Salted
import MoulinTables.Proof.Wire.Locks.Rare.Tools

/-! # Salted leaves: the chance that a logged salt is true

The salt of an index that was not sent has not been drawn, so each logged salt is true with the chance of one guess. -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Function Classical
open MoulinCores.Wire.Locks (Reads lazy_or)
open MoulinTables.Wire.Locks (reads_off test_stays)
open scoped ENNReal
namespace Guessing
variable {I S M A D Z α β : Type} {V : Z → Type}

theorem leaves_map {Q : Type} {R : Q → Type} {P : β → Prop} (f : α → β) (q : Prog Q R α) (h : ∀ a, P (f a)) : Leaves P (f <$> q) := by
  induction q with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
/-- Code for the further oracles reads no salt. -/
theorem reads_lift {P : Z ⊕ I → Prop} (h : ∀ z, P (.inl z)) (q : Prog Z V α) : Reads P (lift (V := fun _ : I => S) q) := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨h x, ih⟩

variable [Fintype S] [Nonempty S] [Fintype D] [Nonempty D] (ν : (z : Z) → PMF (V z)) (code : I → A → Prog Z V M)
/-- The host that hides salts, on cells. -/
abbrev veiled := hidden (D := D) (fun z => lift (V := fun _ : I => S) (call (R := V) z)) (fun i a => lift (code i a)) fun i => own (V := fun _ => S) i
/-- What an act does to the set of sent indices and to the log. -/
theorem side_after (x : Op I S M A ⊕ Z) (u : Store I S M D × Set I × List (I × S)) :
    Leaves (fun r => u.2.1 ⊆ r.2.2.1 ∧ (∀ i, x = .inl (.send i) → i ∈ r.2.2.1) ∧
      (r.2.2.2 = u.2.2 ∨ asks x = true ∧ ∃ γ : I × S, γ.1 ∉ r.2.2.1 ∧ r.2.2.2 = γ :: u.2.2)) (veiled code x u) := by
  obtain ⟨e, K, l⟩ := u
  rcases x with (z | ⟨i, a⟩ | i | ⟨i, a⟩ | i) | z
  · simp only [veiled, hidden]
    cases e.set z with
    | some d => exact ⟨subset_rfl, nofun, .inl rfl⟩
    | none =>
      refine leaves_map _ _ fun r => ⟨subset_rfl, nofun, ?_⟩
      by_cases c : z.1 ∈ K
      · exact .inl (if_pos c)
      · exact .inr ⟨rfl, (z.1, z.2.1), c, if_neg c⟩
  · exact ⟨subset_rfl, nofun, .inl rfl⟩
  · exact leaves_map _ _ fun _ => ⟨subset_rfl, nofun, .inl rfl⟩
  · exact leaves_map _ _ fun _ => ⟨subset_rfl, nofun, .inl rfl⟩
  · exact leaves_map _ _ fun _ => ⟨Set.subset_insert _ _, fun j c => by cases c; exact .inl rfl, .inl rfl⟩
  · exact leaves_map _ _ fun _ => ⟨subset_rfl, nofun, .inl rfl⟩
/-- A salt is read only when it is sent. -/
theorem reads_sent (x : Op I S M A ⊕ Z) (u : Store I S M D × Set I × List (I × S)) :
    Reads (fun c => ∀ i, c = .inr i → x = .inl (.send i)) (veiled code x u) := by
  obtain ⟨e, K, l⟩ := u
  rcases x with (z | ⟨i, a⟩ | i | ⟨i, a⟩ | i) | z
  · simp only [veiled, hidden]
    cases e.set z with
    | some d => trivial
    | none => exact fun _ => trivial
  · trivial
  · exact fun _ => trivial
  · exact (reads_lift (fun _ => nofun) _).map _
  · exact ⟨fun j c => by cases c; rfl, fun _ => trivial⟩
  · exact (reads_lift (fun _ => nofun) _).map _

/-- Salts that were not sent have not been drawn. -/
def Shut (t : (Store I S M D × Set I × List (I × S)) × Tab (Two V fun _ : I => S)) : Prop := ∀ i, i ∉ t.1.2.1 → t.2 (.inr i) = none
/-- The chance that a logged salt is true. -/
def risk (t : (Store I S M D × Set I × List (I × S)) × Tab (Two V fun _ : I => S)) : ℝ≥0∞ := lazy (both ν) (anyTrue t.1.2.2) t.2 True
theorem guess_le (γ : I × S) {T : Tab (Two V fun _ : I => S)} (n : T (.inr γ.1) = none) :
    lazy (both ν) ((· = γ.2) <$> own (V := fun _ => S) γ.1) T True ≤ (Fintype.card S : ℝ≥0∞)⁻¹ := by
  rw [MoulinCores.Blur.lazy_ro, lawWith_map, own, lawWith_call, ro_none _ n, ← mean_ind_true, mean_map, mean_map, mean_map]
  exact ((mean_ind_eq (unif S) γ.2).trans (unif_apply _)).le

theorem step_le (x : Op I S M A ⊕ Z) (t : (Store I S M D × Set I × List (I × S)) × Tab (Two V fun _ : I => S)) (h : Shut t) :
    (∀ r ∈ (under (ro (both ν)) (veiled code) x t).support, Shut r.2) ∧
    mean (under (ro (both ν)) (veiled code) x t) (fun r => risk ν r.2) ≤ risk ν t + (asks x).toNat * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  obtain ⟨u, T⟩ := t
  have key : ∀ r ∈ (lawWith (ro (both ν)) (veiled code x u) T).support, Shut (r.1.2, r.2) := fun r hr i hi => by
    have e := lawWith_leaves (side_after code x u) _ r hr
    exact (reads_off (reads_sent code x u) hr fun a => hi (e.2.1 i (a i rfl))).trans (h i fun c => hi (e.1 c))
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact key y hy
  rw [under, mean_map, show risk ν (u, T) = _ from (test_stays (veiled code x u) (anyTrue u.2.2) T).symm, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  rcases (lawWith_leaves (side_after code x u) _ r hr).2.2 with l | ⟨c, γ, n, l⟩
  · simp only [risk, l]; exact le_self_add
  · simp only [risk, l, c, Bool.toNat_true, Nat.cast_one, one_mul]
    exact (lazy_or _ _ _).trans ((add_le_add (guess_le ν γ (key r hr γ.1 n)) le_rfl).trans_eq (add_comm _ _))
end Guessing

open Guessing in
theorem rare : Rare := by
  intro I S M A D Z V _ _ _ _ _ ν code e q _ _ _ _ n calls
  have h : mean (lazy (both ν) (second code e q) fun _ => none) (fun r => ind r.2) =
      mean (lawWith (under (ro (both ν)) (veiled code)) q ((e, ∅, []), fun _ => none)) fun r => risk ν r.2 := by
    rw [second, MoulinCores.Blur.lazy_seq, mean_bind, mean_lawWith_serve]
    refine congrArg _ (funext fun r => ?_)
    rw [risk, ← mean_ind_true, MoulinCores.Blur.lazy_seq, MoulinCores.Blur.lazy_ro, mean_bind, mean_map]
    refine congrArg _ (funext fun y => ?_)
    rw [lazy_pure, mean_pure]
  rw [h]
  have := mean_lawWith_le_calls (h := under (ro (both ν)) (veiled code)) (Ψ := risk ν) (Inv := fun _ => Shut)
    (c := fun _ => false) (fun x t _ _ i => (step_le ν code x t i).1) (fun x t _ _ i => (step_le ν code x t i).2) calls (Prog.Calls.none q 0).law
    (s := ((e, ∅, []), fun _ => none)) fun _ _ => rfl
  refine this.trans_eq ?_
  rw [show risk ν (((e, ∅, []) : Store I S M D × Set I × List (I × S)), fun _ => none) = 0 by simp [risk, anyTrue, lazy_pure], zero_add]

end RobustTables.Batch.Leaves
