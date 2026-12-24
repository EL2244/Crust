import Glaze.Finer.Game.Proof.Generated.WireSealsPlan
import Glaze.Finer.Game.Proof.Pool.CountsTools
-- A copy of `Glaze.Game.Proof.Generated.WireSealsCostsStep` for cells of 11 bits and more signers.
/-! # What the desk and the simulator of the channels cost -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
namespace Costing
open Hybrid Hybrid.Count
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ}

section Rules
variable {Q α β : Type} {R : Q → Type} {c : Q → ℕ} {a b n : ℕ}
theorem zero (p : Prog Q R α) : Paid (fun _ => 0) p 0 := by
  induction p with
  | ret x => trivial
  | draw l k ih => exact fun y _ => ih y
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem shut (p : Prog Empty Nil α) : Paid c (closed p : Prog Q R α) 0 := via (c := fun _ => 0) (fun x => x.elim) (zero p)
theorem cond {P : Prop} {_ : Decidable P} {p p' : Prog Q R α} (h : Paid c p n) (h' : Paid c p' n) : Paid c (if P then p else p') n := by
  split <;> assumption
theorem spread {ι : Type} [Fintype ι] {f : ι → Prog Q R α} (hf : ∀ i, Paid c (f i) a) : Paid c (across f) (Fintype.card ι * a) :=
  map (loop fun _ => hf _)
theorem spread_free {ι : Type} [Fintype ι] {f : ι → Prog Q R α} (hf : ∀ i, Paid c (f i) 0) : Paid c (across f) 0 := spread hf
/-- Two counts give a price for two classes of calls. Other calls are free. -/
theorem both {o o' : Q → Bool} {p : Prog Q R α} (k k' : ℕ) (h : Law.Calls o p a) (h' : Law.Calls o' p b) :
    Paid (fun x => k * (o x).toNat + k' * (o' x).toNat) p (k * a + k' * b) := by
  induction p generalizing a b with
  | ret x => trivial
  | draw l f ih => exact fun y hy => ih y (h y hy) (h' y hy)
  | ask x f ih =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h'.1
    refine ⟨by simp only [mul_add]; omega, fun r => (ih r (h.2 r) (h'.2 r)).mono ?_⟩
    simp only [mul_add, Nat.add_sub_cancel_left]; omega
theorem board_free (bad l) (x : Ask₅ Γ) (z) : Paid c (board bad l x z : Prog Q R _) 0 := by
  cases x with
  | mask => exact elim trivial fun _ => map (elim (map (draw _)) fun _ => trivial)
  | coins => exact cond (map (draw _)) (map (draw _))
  | _ => trivial
theorem listing_free (bad l) (x : Ask₆ π) (z) : Paid c (register bad l x z : Prog Q R _) 0 := by
  cases x with
  | coins => exact cond (map (draw _)) (map (draw _))
  | _ => trivial
end Rules

/-! ## A step of a party reads at most 25 masks -/
def masks : Hash₅ Γ ⊕ Ask₅ Γ → ℕ | .inr (.mask ..) => 2 | _ => 0
def commits : Op₅ Γ → ℕ | .commit .. => 50 | _ => 0
variable {test : Pair → Prop} (hN : Γ.ρ.N ≤ 25)
include hN in
theorem operate_paid (i run x s) : Paid masks (operate₅ (Γ := Γ) test i run x s) (commits x) := by
  have ora (z : Ora₅ Γ.ρ) : Paid masks (ora₅ z) 0 := one _ le_rfl
  cases x with
  | ora | sign | check => exact map (one _ le_rfl)
  | toss => exact free (draw _) fun _ => map (ora _)
  | deal => exact free (draw _) fun _ => free (spread_free fun _ => cond (one _ le_rfl) trivial) fun _ => trivial
  | digests => exact free (spread_free fun _ => cond trivial (one _ le_rfl)) fun _ => cond (map (spread_free fun _ => elim trivial fun _ => ora _)) trivial
  | commit =>
    exact free (spread_free fun _ => elim trivial fun _ => ora _) fun _ => free (spread_free fun _ => cond trivial (free (ora _) fun _ => map (ora _))) fun _ =>
      free (loop_free fun _ => ora _) fun _ => free (draw _) fun _ => rest (members hN 2 le_rfl fun _ => one _ le_rfl) fun _ =>
      free (draw _) fun _ => map (ora _)
  | session => exact elim trivial fun _ => map (via (c := fun _ => 0) (fun | .inl _ => one _ le_rfl | .inr _ => one _ le_rfl) (zero _))
  | _ => trivial
theorem post_free (t b) : Paid commits (post (Γ := Γ) t b) 0 := free (one _ le_rfl) fun _ => trivial
theorem expand_free (t) : Paid commits (expand (Γ := Γ) t) 0 := free (one _ le_rfl) fun _ => free (one _ le_rfl) fun _ => trivial
theorem advance_paid (i r es) : Paid commits (advance (Γ := Γ) True i r es) 50 := by
  have z {α} {p : Code₅ Γ α} (h : Paid commits p 0) : Paid commits p 50 := h.mono (Nat.zero_le _)
  refine free (loop_free fun _ => one _ le_rfl) fun ok => cond trivial ?_
  dsimp only
  split
  · exact z (free (one _ le_rfl) fun _ => trivial)
  · exact z (free (one _ le_rfl) fun _ => elim trivial fun _ => post_free ..)
  · exact z (cond (free (one _ le_rfl) fun _ => post_free ..) trivial)
  · exact free (loop_free fun _ => one _ le_rfl) fun _ => cond (free (expand_free _) fun _ => rest (one _ le_rfl) fun _ => post_free ..) trivial
  · exact z (post_free ..)
  · exact z (free (one _ le_rfl) fun _ => post_free ..)
  · exact z (free (loop_free fun _ => one _ le_rfl) fun _ => cond (free (expand_free _) fun _ => free (one _ le_rfl) fun _ =>
      cond (free (one _ le_rfl) fun _ => trivial) trivial) trivial)
  · trivial
theorem control_paid (i x r) : Paid commits (control₅ (Γ := Γ) True i x r) 50 := by
  have z {α} {p : Code₅ Γ α} (h : Paid commits p 0) : Paid commits p 50 := h.mono (Nat.zero_le _)
  rcases x with x | x
  · cases x with
    | keygen => exact z (free (one _ le_rfl) fun _ => post_free ..)
    | sign => exact z (map (one _ le_rfl))
    | _ => trivial
  cases x with
  | next => exact elim trivial fun _ => advance_paid ..
  | «seal» => exact z (elim trivial fun _ => post_free ..)
  | last => exact z (elim trivial fun _ => free (loop_free fun _ => one _ le_rfl) fun _ => cond (free (one _ le_rfl) fun _ => trivial) trivial)
  | session => exact z (map (one _ le_rfl))
include hN in
theorem step_paid (i run x s) : Paid masks ((scheme₅ Γ test).step i run x () s) 50 := map (serve (operate_paid hN i run) (control_paid ..) _)

end Costing
end Glaze.Game.Generated.Seal
