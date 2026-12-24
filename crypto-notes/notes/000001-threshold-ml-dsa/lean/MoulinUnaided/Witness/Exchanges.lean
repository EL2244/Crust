import MoulinUnaided.Statement.Exchanges
import MoulinUnaided.Witness.WireKeys
import Common.Threshold.Proof.Simulate
/-! # An exchange can be started, and a missing key loses the run -/
noncomputable section
namespace MoulinUnaided.Witness
open Classical Common Common.Channels Common.Threshold Exchanges
open Moulin.IdealSigner (Oracle)

variable (f : Functions) [AddCommGroup (Octets 32)] {K₀ : Type} (κ : Capsule K₀)
abbrev Game := Prog (Calls (τ := τ) Oracle κ twoSlots Unit (suite f)) (Calls.Ans (τ := τ) Oracle.Answer κ twoSlots Unit (suite f)) Prop
/-- It starts the exchanges in `l`, each on both slots, and then reads a stream under the key of parties 0 and 1 in session `n`. -/
def reads (x : (suite f).Input) (n : ℕ) : List ℕ → Game f κ
  | [] => .ask (.inr (((n, false), 0, 1), x)) fun _ => .ret True
  | m :: l => .ask (.inl (.inr (.inr (((m, false), 0, 1), (0 : Fin 2), (1 : Fin 2))))) fun _ => reads x n l
/-- **A key that was exchanged can be used.** -/
def Opens : Prop := ∀ f [AddCommGroup (Octets 32)] (K₀ : Type) (κ : Capsule K₀) x n ek,
  Leaves id (started (τ := τ) (Γ := suite f) Fin.val (reads f κ x n [n]) ek)
/-- **A key that was not exchanged loses the run**, also if its slots already serve another key. -/
def Missing : Prop := ∀ f [AddCommGroup (Octets 32)] (K₀ : Type) (κ : Capsule K₀) x ek,
  Leaves Not (started (τ := τ) (Γ := suite f) Fin.val (reads f κ x 1 []) ek) ∧
  Leaves Not (started (τ := τ) (Γ := suite f) Fin.val (reads f κ x 1 [0, 1]) ek)

theorem free (n) : Free (τ := τ) (Γ := suite f) (σ := twoSlots) Fin.val (fun _ => none) ((n, false), 0, 1) (0 : Fin 2) (1 : Fin 2) :=
  ⟨rfl, by decide, rfl, rfl, fun _ _ h => nomatch h⟩
theorem opens : Opens := fun f _ _ κ x n ek => by
  simp only [started, reads, Prog.serve, onStarts, if_pos (free f n), Prog.pure_eq, Prog.bind_ret_left, Function.update_self]
  exact fun _ _ _ _ => ⟨trivial, id⟩
theorem missing : Missing := fun f _ _ κ x ek => by
  refine ⟨fun h => h.2 trivial, ?_⟩
  have taken (T : Taken (τ := τ) twoSlots (suite f)) (e : T ((0, false), 0, 1) = some ((0 : Fin 2), (1 : Fin 2))) :
      ¬ Free (τ := τ) (Γ := suite f) (σ := twoSlots) Fin.val T ((1, false), 0, 1) (0 : Fin 2) (1 : Fin 2) := fun h => (h.2.2.2.2 _ _ e).1 rfl
  simp only [started, reads, Prog.serve, onStarts, if_pos (free f 0), Prog.pure_eq, Prog.bind_ret_left]
  rw [if_neg (taken _ (@Function.update_self _ _ (_) ..)), @Function.update_of_ne _ _ (_) _ _ (by simp)]
  exact fun h => h.2 trivial
end MoulinUnaided.Witness
