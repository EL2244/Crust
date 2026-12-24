import Graupel.Proof.Top.OutCoins
import Graupel.Statement.Resharing.Reductions
open Common.Hop
/-! # Graupel across resharing: honest machines draw under hidden keys -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono play_le avg_serve serve_onto)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z : Type} {V : Z → Type} (C : Finset (Seat L))
/-- Both coin keys of each honest machine are hidden. -/
def Hid (v : Vault L CT) : Prop := ∀ s ∉ C, (v.ring s).hk.isRight ∧ ((v.ring s).held s.2).isRight
variable {C} {level : ℕ} {v : Vault L kem.CT}
theorem hid_start (h : 1 ≤ level) (g : Seat L → Ring kem) : Hid C (Vault.start C level g) := fun s hs => by
  have z : level ≠ 0 := by omega
  refine ⟨by simp [Vault.start, z, hs], ?_⟩
  simp only [Vault.start]
  rw [if_neg]; · rfl
  rintro (e | e | ⟨e, e'⟩)
  exacts [z e, hs e, hs (by rwa [← e] at e')]
/-- The key under which machine s draws as the number me. -/
theorem Hid.coin (h : Hid C v) {s} (hs : s ∉ C) (me : Number) :
    ∃ n, (if me.val < 128 then (v.ring s).held s.2 else (v.ring s).hk) = .inr n := by
  split_ifs
  exacts [Sum.isRight_iff.1 (h s hs).2, Sum.isRight_iff.1 (h s hs).1]
theorem Hid.set (h : Hid C v) {s} {g : Named L kem.CT} {v' : Vault L kem.CT} (e : v'.ring = update v.ring s g)
    (hk : g.hk = (v.ring s).hk) (held : s ∉ C → (g.held s.2).isRight) : Hid C v' := fun i hi => by
  rw [e]
  by_cases c : i = s
  · subst c; rw [update_self, hk]; exact ⟨(h i hi).1, held hi⟩
  · rw [update_of_ne c]; exact h i hi
theorem leaves_each {α : Type} {n : ℕ} {f : Fin n → Prog Z V α} {P : Fin n → α → Prop} (h : ∀ i, Leaves (P i) (f i)) :
    Leaves (fun y => ∀ i, P i (y i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact leaves_bind (h 0) fun a u => leaves_bind (ih fun i => h i.succ) fun y w => Fin.cases u w
theorem hid_vault (F : Prims E L kem.CT) (two : 2 ≤ level) (strict : Bool) (m : Means L kem V) (x) (h : Hid C v) :
    Leaves (Hid C ·.2) (vault F C level strict m x v) := by
  obtain ⟨s, x⟩ := x
  cases x <;> simp only [vault]
  case send => exact leaves_map _ fun _ => h.set rfl rfl fun hs => (h s hs).2
  case link r me k tid got =>
    cases ((v.ring s).sent r k).filter fun _ => s ∉ C
    · exact h
    · exact leaves_map _ fun _ => h.set rfl rfl fun hs => (h s hs).2
  case test => split_ifs; exacts [h, leaves_map _ fun _ => h]
  case keep =>
    refine leaves_then (leaves_each (P := fun j y => j = s.2 → s ∉ C → y.isRight) fun j => ?_) fun y u =>
      h.set rfl rfl (u _ rfl)
    split_ifs with e c
    · exact fun _ _ => rfl
    · exact leaves_map _ fun _ _ hs => (c ⟨two, hs⟩).elim
    · exact leaves_mono (leaves_true _) fun _ _ e' => (e e').elim
  all_goals exact leaves_map _ fun _ => h
end Graupel.Reshare.Out
