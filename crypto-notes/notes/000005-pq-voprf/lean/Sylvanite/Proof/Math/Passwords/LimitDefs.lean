import Sylvanite.Spec.Math.Passwords.LimitDefs
import Sylvanite.Spec.Passwords.Front
import Sylvanite.Spec.Passwords.Limit
import Sylvanite.Proof.Math.Passwords.InstCore
/-! Games behind a layer, and the units that the ledgers can still lose. -/
namespace Sylvanite
open Final

/-- On every path the answers cost at most `n`, and `Φ` holds of the result and of what is left. -/
def Comp.Spends {Q α} {R : Q → Type} (w : ∀ q, R q → ℕ) (Φ : α → ℕ → Prop) : Comp Q R α → ℕ → Prop
  | .pure a, n => Φ a n
  | .query q k, n => ∀ r, w q r ≤ n ∧ (k r).Spends w Φ (n - w q r)
  | .sample _ k, n => ∀ b, (k b).Spends w Φ n

namespace Final.Uc
variable {Q Leak α : Type} {R : Q → Type} {M : Model Q R} {free : Q → Prop}
def refused : ∀ q : (M.E ⊕ Q) ⊕ Call free, SumR (SumR M.RE R) (Call.Ans R Leak) q → ℕ
  | .inr (.cli (.finish ..)), r => if r.2.isNone then 1 else 0
  | _, _ => 0
/-- The environment stops delivering responses once `n` have been refused. -/
def Stops (Z : Env M free Leak α) (n : ℕ) : Prop := Z.Spends refused (fun _ _ => True) n
end Final.Uc

end Sylvanite

namespace Sylvanite.Pw
open Final Sylvanite.Comp
variable {K St SK Leak G G' α : Type} {RG : G → Type} {RG' : G' → Type}

def missed : ∀ q : Call K St SK, q.Ans → ℕ
  | .oprf (.finalize ..), r => if Option.isNone r then 1 else 0
  | _, _ => 0

/-- `J m` holds when at most `m` more responses can be refused. -/
structure Game.Sparing (g : Game G RG α) (n : ℕ) where
  J : ℕ → g.σ ℕ ℕ ℕ → Prop
  init : g.init.Spends missed (fun s m => J m s) n
  step : ∀ q m s, J m s → (g.step q s).Spends missed (fun o m' => J m' o.2) m
  tick : ∀ k m s, J m s → J m (g.tick k s)

/-- The layer's calls weigh no more than the call that it answers. -/
def Front.Light (F : Front G RG G' RG') (w : Weights G) (w' : Weights G') : Prop :=
  w.evals = w'.evals ∧ w.loads = w'.loads ∧ w.sessions = w'.sessions ∧ w.blocks = w'.blocks ∧ w.all = w'.all ∧ ∀ q s,
    (F.step q s).Cost w.key (w'.key q) ∧ (F.step q s).Cost w.theft (w'.theft q) ∧
      (F.step q s).Cost w.own (w'.own q) ∧ (F.step q s).Cost w.call (w'.call q)

namespace Limit
variable (r : Rate) (t₀ t₁ : ℕ)
/-- The units that a bucket with the entry `e` can still lose in the window. -/
def room (e : ℕ) : ℕ := allowance (r, r) t₀ t₁ - (e - t₀) / r.every
/-- The same for the first `k` buckets of each ledger. -/
def rooms (k : ℕ) {u} (L : Fin u → Ledger) : ℕ := ∑ j, ∑ i ∈ Finset.range k, room r t₀ t₁ (L j i)

/-- At most one response is refused, and then the result says so. -/
def Once (p : Party K St SK α) : Prop := ∀ m, p.run.Spends missed (fun o m' => m + 1 ≤ m' + (bad o).toNat) (m + 1)
end Limit
end Sylvanite.Pw
