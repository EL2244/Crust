import Cost.Proof.ShapeDep
import Rime.Counted.Proof.Library.ShapeRec
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games Shared.GamesRime Cost.Val
variable {α β : Type} {E : Library} {v : Val} {c c' : Code} {b k m m' n i : ℕ} {f : α → β} {l : List α} {x : β} {y : α}

def firstAt (f : α → β) (l : List α) (x : β) : Option ℕ := l.findIdx? fun y => f y = x
def ledgerParts (f : α → β) (l : List α) := (l.length, fun i : ℕ => l[i]?, firstAt f l)
theorem ledger_append : ledgerParts f (l ++ [y]) = (l.length + 1, Function.update (ledgerParts f l).2.1 l.length (some y),
    Function.update (ledgerParts f l).2.2 (f y) (some (((ledgerParts f l).2.2 (f y)).getD l.length))) := by
  refine Prod.ext (by simp [ledgerParts]) (Prod.ext (funext fun i => ?_) (funext fun x => ?_))
  · simp only [ledgerParts, Function.update_apply, List.getElem?_append]
    split_ifs with h h' h'
    · omega
    · rfl
    · simp [h']
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · simp only [ledgerParts, firstAt, Function.update_apply, List.findIdx?_append]
    split_ifs with h
    · subst h; cases l.findIdx? fun z => f z = f y <;> simp
    · simp [Ne.symm h]
instance {ρ} [h : Ev E v l (via (ledgerParts f) ρ) c m] : Ev E v (ledgerParts f l) ρ c m := h.as fun _ => id
section
instance (priority := 850) {r} [h : Ev E v (ledgerParts f l).1 r c m] : Ev E v l.length r c m := h
instance (priority := 850) {r} [h : Ev E v ((ledgerParts f l).2.1 i) r c m] : Ev E v l[i]? r c m := h
instance (priority := 850) {r} [h : Ev E v (((ledgerParts f l).2.1 i).getD y) r c m] : Ev E v (l.getD i y) r c m :=
  List.getD_eq_getElem?_getD ▸ h
instance (priority := 850) {ρ} [h : Ev E v ((ledgerParts f l).1 + 1, Function.update (ledgerParts f l).2.1 (ledgerParts f l).1 (some y),
    Function.update (ledgerParts f l).2.2 (f y) (some (((ledgerParts f l).2.2 (f y)).getD (ledgerParts f l).1))) ρ c m] :
    Ev E v (l ++ [y]) (via (ledgerParts f) ρ) c m := h.as fun _ g => by unfold via; rw [ledger_append]; exact g
end
instance {ρ} [h : Blank ρ (0, fun _ : ℕ => (none : Option α), fun _ : β => (none : Option ℕ))] : Blank (via (ledgerParts f) ρ) [] :=
  ⟨h.out⟩
end Cost
