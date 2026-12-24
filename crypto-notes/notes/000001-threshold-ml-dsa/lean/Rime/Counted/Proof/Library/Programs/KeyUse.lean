import Cost.Proof.Sim
import Rime.Counted.Proof.Library.Programs.BoxLeast
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Library.Programs.Key
open Classical Finset Shared.Games Shared.GamesRime Cost.Val Common Rime.Counted.Library.Programs.Box
open Cost.Data (code)
variable {Q α β : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v : Val} {c c' c'' : Code} {a b j m m' n n' n'' : ℕ}

theorem Ex.when {P : Prop} {_ : Decidable P} {p p' : Prog Q R β} {r : _root_.Cost.Rep β} (h : Ev E v P (sized b) c n)
    (h' : P → _root_.Cost.Ex E δ J v p r c' n') (h'' : _root_.Cost.Ex E δ J v p' r c'' n'') :
    _root_.Cost.Ex E δ J v (if P then p else p') r (.ite c c' c'') (n + max n' n'' + 1) :=
  Ex.dite (p := fun _ => p) (p' := fun _ => p') (f := fun _ => r) (f' := fun _ => r) (h := h) (h' := fun e => h' e.down)
    (h'' := fun _ => h'')
theorem Ex.into {p : Prog Q R β} {r r' : _root_.Cost.Rep β} (h : _root_.Cost.Ex E δ J v p r c n) [s : _root_.Cost.Sub r r'] : _root_.Cost.Ex E δ J v p r' c n := h.mono s.out le_rfl

end Rime.Counted.Library.Programs.Key
