import Sylvanite.Spec.Passwords.Common
/-! The client's bound on refused answers (SPEC 10): a token bucket for each server. -/
namespace Sylvanite.Pw.Limit
open Final

/-- For each server, the time at which its bucket is full again. -/
abbrev Ledger := ℕ → ℕ

variable {K St SK α : Type} (r : Rate) (now : ℕ)

def reserve (L : Ledger) (i : ℕ) : Except Err Ledger :=
  (fun n => Function.update L i n.1) <$> charge (r, r) (L i, L i) 1 now

/-- The unit comes back unless the answer was refused. -/
def settle (L : Ledger) (i : ℕ) (refused : Bool) : Ledger :=
  if refused then L else Function.update L i (L i - r.every)

def bad : Except Err α → Bool | .error .badServer => true | _ => false

/-- Runs the step `p` if server `i` has a unit left. The outer error says that it did not run. -/
def guarded (L : Ledger) (i : ℕ) (p : Party K St SK α) : Hon K St SK (Except Err (Except Err α) × Ledger) :=
  match reserve r now L i with
  | .error e => pure (.error e, L)
  | .ok L => (fun o => (.ok o, settle r L i (bad o))) <$> p.run

end Sylvanite.Pw.Limit
