import Common.Hops.Proof.Eval
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Cost.Proof.Circuit.Table
import Cost.Proof.Table
import Cost.Statement.KeptBlocks
import Rime.Counted.Proof.Library.Field.Base
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Cost Cost.Kept
noncomputable section
set_option exponentiation.threshold 1100
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace Rime.Counted.Kept.Library.Control
open Classical Shared.Games Shared.GamesRime Common Cost.Val Cost.Circuit
open Cost.Data (code)

variable {Q' β : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ a g : ℕ} {f : Val ⊕ ℕ × Val → Val} {L : Lent}
def coded (Q' : Type) [Data Q'] (f : Val ⊕ ℕ × Val → Val) : Table
  | .inl v => if Codes Q' v then some (f (.inl v)) else none | u => some (f u)
theorem true_tables (T : Circuit.Truly R' E ρ f) : Kept.Truly E R' ρ (coded Q' f) :=
  ⟨fun j v => ⟨_, rfl, T.2 j v⟩, fun v r e => by
    obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨x, y, p, q, l⟩ := T.1 v c
    obtain rfl := Option.some.inj e
    exact ⟨x, y, p, q.symm, q ▸ l⟩⟩
theorem fixed_coded (T : Circuit.Truly R' E ρ f) {P : β → ℕ → Prop} : ∀ {p : Run β} {m}, Ends R' E ρ P p m → Kept.fixed (coded Q' f) p = fixedBy f p
  | .ret _, _, _ | .draw .., _, _ => rfl
  | .ask (.inl v) _, _, h => by
    obtain ⟨x, y, c, q, l⟩ := T.1 v h.1
    rw [Kept.fixed, coded, if_pos h.1, Option.bind_some, fixedBy, q]
    exact fixed_coded T (h.2 x c y l)
  | .ask (.inr z) k, _, h => fixed_coded (p := k (f (.inr z))) T (h _ (T.2 z.1 z.2))
theorem true_value (F : L.Fits R' E ρ) (U : L.Full) (T : Circuit.Truly R' E ρ f) {c t z v} (h : lay L a g c t = some z) (s : t.Holds v)
    (G : Gives R' E ρ c v fun _ => True) : ∃ x, value E (coded Q' f) c v = some x := by
  obtain ⟨m, e⟩ := (run_seen F U f T).2 a g c t z v h s G
  exact ⟨_, by rw [value, fixed_coded T G, e]; rfl⟩
end Rime.Counted.Kept.Library.Control
