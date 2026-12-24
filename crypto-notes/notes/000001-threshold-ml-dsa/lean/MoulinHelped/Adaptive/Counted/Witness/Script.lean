import MoulinHelped.Adaptive.Counted.Witness.Base
/-! # A short script of tidy calls is brief -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open MoulinHelped.Counted (Caps)
variable {G : Setup}

theorem script_calls (c : Call G → Bool) (o : Win) : ∀ (xs : List (Call G)) (n : ℕ), xs.countP c ≤ n → Law.Calls c (script o xs) n
  | [], _, _ => trivial
  | x :: xs, n, h => by
    rw [List.countP_cons] at h
    exact ⟨by cases e : c x <;> simp [e] at h ⊢; omega, fun _ => script_calls c o xs _ (by cases e : c x <;> simp [e] at h ⊢ <;> omega)⟩
theorem script_spends {P : Win → ℕ → Prop} {o : Win} (h : P o 0) : ∀ xs : List (Call G), Law.Spends (fun _ => false) (script o xs) 0 P
  | [] => h
  | _ :: xs => ⟨le_rfl, fun _ => script_spends h xs⟩
theorem brief_script {x : Caps} {o : Win} {xs : List (Call G)} (hM : xs.length ≤ x.M) (ht : ∀ z ∈ xs, z.Tidy x.B) (ho : (code o).size ≤ x.B) :
    Brief x fun _ => script o xs :=
  ⟨fun _ => script_calls _ _ _ _ (List.countP_le_length.trans hM),
    fun _ => ⟨script_calls _ _ _ _ (List.countP_eq_zero.2 fun z hz => by simpa using ht z hz).le, script_spends ho xs⟩⟩
end MoulinHelped.Adaptive.Counted.Witness
