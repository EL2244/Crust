import Rime.Counted.Proof.Library.Comp
import Rime.Counted.Proof.Library.Port
import Rime.Counted.Proof.Library.Programs.AlgTab
import Rime.Counted.Proof.Library.Programs.Port
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.Library.Programs
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open Cost.Chain (onto)
open scoped ENNReal
variable {I Q α I' Q' α' I'' Q'' α'' Z Z' : Type} {R : Q → Type} {R' : Q' → Type}
  {V : Z → Type} {V' : Z' → Type} {E : Library}

def joint (n : (z : Z) → Val → V z) (n' : (z : Z') → Val → V' z) : (z : Z ⊕ Z') → Val → Two V V' z | .inl z => n z | .inr z => n' z
theorem join_onto {U : Port Q R} {U' : Port Q' R'} {m : ℕ} {e : Z → ℕ × Val} {n : (z : Z) → Val → V z} {e' : Z' → ℕ × Val}
    {n' : (z : Z') → Val → V' z} : (onto E U 64 e n).join (onto E U' m e' n') = onto E U' m (Sum.elim e e') (joint n n') := by
  unfold Port.join onto; congr 1 <;> funext x <;> rcases x with _ | _ | _ <;> rfl
def Tagged (U : Port Q R) (o : Q → Bool) : Prop := ∀ x u, U.call x u → ∃ v, u = .inl v ∧ (v.fst = num 0 ↔ o x)
theorem port_tagged {call : _root_.Cost.Rep Q} {reply : (x : Q) → _root_.Cost.Rep (R x)} {o fee} : Tagged (port call reply o fee) o :=
  fun _ _ ⟨v, a, _, b⟩ => ⟨v, a, b⟩
abbrev marker : Code := .ite .fst (.num 0) (.num 1)
theorem fits_marker {U : Port Q R} {o} (h : Tagged U o) {e : Z → ℕ × Val} {n : (z : Z) → Val → V z} :
    Fits E (onto E U 64 e n) U o marker 64 where
  below x u hc := by
    obtain ⟨v, rfl, t⟩ := h x u hc
    refine ⟨v, rfl, hc, le_rfl, fun _ _ => id, ?_⟩
    by_cases e : v.fst = num 0
    · refine ⟨4, by omega, ?_⟩
      change Prog.bind (if v.fst = num 0 then _ else _) _ = _
      rw [if_pos e, t.1 e]; rfl
    · refine ⟨3, by omega, ?_⟩
      change Prog.bind (if v.fst = num 0 then _ else _) _ = _
      rw [if_neg e, show o x = false from Bool.eq_false_iff.2 fun g => e (t.2 g)]; rfl
  own z u hc := ⟨_, hc⟩
variable {M M' : Reduction}

def below (M M' : Reduction) : Reduction := M.comp M' marker (.num 0)
theorem size_below (M M' : Reduction) : (below M M').size ≤ M.size + 3 * M'.size + 100 := by
  simp only [below, Reduction.comp, handler, Reduction.size, Code.size, Nat.size_zero, Nat.size_one]; omega
end Rime.Counted.Library.Programs
