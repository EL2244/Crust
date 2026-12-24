import Common.Hops.Proof.Eval
import Graupel.LockHides.Proof.Lead
import Graupel.Proof.UpCountBase
import Graupel.Proof.UpPadSpec
import Graupel.Proof.WholeCountCost
import Graupel.Proof.WholeCountDownSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Whole
open Classical Finset Function Common Graupel.Proof.Up
open Common (Gains Layer Sends onBelow onSide)
open Common.Hop (Weigh)
open Graupel.Proof.Sign (Engine Caps)
variable {I Q α I' Q' α' β Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
  {o : Q → Bool} {o' : Q' → Bool} {d d' e g k m n s w : ℕ}

theorem calls_unmarked {c : Q → Bool} (h : ∀ x, ¬ c x) (p : Prog Q R α) : Law.Calls c p 0 := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨unmarked (h x), fun r => (Nat.zero_sub _).symm ▸ ih r⟩
theorem Costs.plus {u u' : Q → ℕ} {p : Prog Q R α} (h : Costs u p n) (h' : Costs u' p m) : Costs (fun x => u x + u' x) p (n + m) := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x f ih => exact ⟨add_le_add h.1 h'.1, fun r => (ih r (h.2 r) (h'.2 r)).mono (by have := h.1; have := h'.1; dsimp only; omega)⟩
def byMark (o : Q → Bool) (d g : ℕ) (x : Q) : ℕ := if o x then d else g
theorem costs_weigh {p : Prog (Q' ⊕ Z) (Two R' V) α} (h : Weigh o' d p n) (le : e ≤ 1) : Costs (sided (byMark o' d g) e) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact h.elim
  | ask x f ih =>
    rcases x with x | z
    · have u : sided (Z := Z) (byMark o' d g) e (.inl x) = d := if_pos h.1
      exact ⟨u.trans_le h.2.1, fun r => (ih r (h.2.2 r)).mono (by rw [u])⟩
    · exact ⟨le.trans h.1, fun r => (ih r (h.2 r)).mono (Nat.sub_le_sub_left le _)⟩
theorem Tallied.pays {L : Layer I R α I' R' α'} {c : ℕ → ℕ} (h : Tallied L o o' c w m s) (le : e ≤ 1) (ld : c d ≤ d')
    (lk : d * w + g * m + e * s ≤ k) : Pays L (byMark o' d g) e (byMark o d' k) k k := by
  have three {γ : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ} (a : Law.Calls (onBelow o') p w) (b : Law.Calls (onBelow (!o' ·)) p m)
      (c : Law.Calls (onSide fun _ => true) p s) : Costs (sided (byMark o' d g) e) p k :=
    (((costs_of_calls a fun _ => le_rfl).plus (costs_of_calls (d := g) b fun _ => le_rfl)).plus
      (costs_of_calls (d := e) c fun _ => le_rfl)).weaken (by
        rintro (x | z)
        · by_cases u : o' x <;> simp [byMark, u]
        · simp) lk
  have free {γ : Type} {c} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ} {j P} (u : Law.Spends c p j P) : Law.Calls c p j :=
    Law.calls_iff.2 (u.imp fun _ _ _ => trivial)
  obtain ⟨shape, a, b, c⟩ := h
  refine ⟨fun i => three (free (a.first i)) (free (b.first i)) (free (c.first i)), fun x t => ?_,
    fun y t => three (a.last y t trivial) (b.last y t trivial) (c.last y t trivial)⟩
  unfold byMark
  split_ifs with u
  · obtain ⟨f, eq, wf⟩ := shape x t u
    exact eq ▸ costs_then (costs_weigh (wf d) le) ld
  · exact three (free (a.host x t u trivial)) (free (b.host x t u trivial)) (free (c.host x t u trivial))
theorem steps_empty (L : Layer I R α I' R' α') [IsEmpty L.Z] : L.Steps o (onSide fun _ => true) (fun _ => True) 0 :=
  have none {γ : Type} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ) : Law.Calls (onSide fun _ => true) p 0 :=
    calls_unmarked (by rintro (_ | z); exacts [Bool.false_ne_true, isEmptyElim z]) p
  steps_of (fun _ => none _) (fun _ _ _ => none _) fun _ _ => none _

end Graupel.Proof.Whole
