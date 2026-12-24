import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games Shared.GamesMoulin
variable {α β : Type} {b k m m' n i : ℕ} {f : α → β} {l : List α} {x : β} {y : α}

def firstAt' (f : α → β) (l : List α) (x : β) : Option ℕ := l.findIdx? fun y => f y = x
def ledgerParts' (f : α → β) (l : List α) := (l.length, fun i : ℕ => l[i]?, firstAt' f l)
theorem ledger_append' : ledgerParts' f (l ++ [y]) = (l.length + 1, Function.update (ledgerParts' f l).2.1 l.length (some y),
    Function.update (ledgerParts' f l).2.2 (f y) (some (((ledgerParts' f l).2.2 (f y)).getD l.length))) := by
  refine Prod.ext (by simp [ledgerParts']) (Prod.ext (funext fun i => ?_) (funext fun x => ?_))
  · simp only [ledgerParts', Function.update_apply, List.getElem?_append]
    split_ifs with h h' h'
    · omega
    · rfl
    · simp [h']
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · simp only [ledgerParts', firstAt', Function.update_apply, List.findIdx?_append]
    split_ifs with h
    · subst h; cases l.findIdx? fun z => f z = f y <;> simp
    · simp [Ne.symm h]
end Cost
