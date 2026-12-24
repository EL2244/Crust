import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Box
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.Programs.Spec
import Rime.Counted.Proof.Library.ShapeRecMore
open Cost
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Library.Lending
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common Rime.Counted.Library.Programs
open Cost.Data (code)

theorem ev_lent {A C : Type} [Data A] [Inj A] [Data C] {E : Library} {f : A → C} {j n : ℕ} {a : A} {r : _root_.Cost.Rep C} (hb : E.box j = lent f)
    (hf : E.fee j (code a) + 1 ≤ n) (hr : r (f a) (code (f a))) : Ev E (code a) (f a) r (.box j) n := by
  refine ⟨code (f a), _, ?_, hr, hf⟩
  change Prog.bind ((E.box j (code a)).via _) _ = _
  rw [hb, lent, boxed_code]; rfl
theorem size_num {n b : ℕ} (h : n < 2 ^ b) : (code n).size ≤ b + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
theorem size_two {A C : Type} [Data A] [Data C] (a : A) (c : C) : (code (a, c)).size = (code a).size + (code c).size + 1 := rfl
theorem size_both {A C : Type} [Data A] [Data C] (p : A × C) : (code p).size = (code p.1).size + (code p.2).size + 1 := rfl
end Rime.Counted.Library.Lending
