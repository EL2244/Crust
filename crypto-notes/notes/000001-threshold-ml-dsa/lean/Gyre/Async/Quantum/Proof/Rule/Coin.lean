import Gyre.Async.Proof.Signing.EagerDist
import Gyre.Async.Proof.Signing.Run
import Common.OracleGames.Statement.HidePlain
/-! # The rule Hide on plain hosts, for programs with uniform coins

This module restates the rule Hide for programs that draw uniform coins, with values computed by `worth`. It states
that this form agrees with the form for programs with distributions, obtained by `ofCoins`. It also states that the
rule passes through a host that flips no coin, both for single calls and for whole stems. -/
open Common Common.Ahead Common.Coin
noncomputable section
namespace Gyre.Async.Ahead
open Classical Gyre.Async.Arith Gyre.Async.Base
open Common (mean ind)
variable {Q α σ : Type} {R : Q → Type}

/-- The rule `Rule` for a program with coins, with values computed by `worth`. Assume `Pair o h hit` holds. Assume also
that every plain program that does not abort before its first call hits a marked query with mean probability at most
`μ`. Then the output probabilities of `a` under `h true` and `h false` are `Near` with parameters `x` and `e`. -/
def RuleC (o : Q → Bool) (a : Coin.Prog Q R α) (μ x e : ℝ) : Prop :=
  ∀ (σ : Type) (ν : PMF σ) (h : Bool → (x : Q) → σ → R x × σ) hit (out : α → σ → Prop), Ahead.Pair o h hit →
    (∀ P : Coin.Prog Q R (Option Q), Base.Plain P →
      mean ν (worth (h false) (fun r s => ind (∃ y ∈ r, o y ∧ hit s y)) P) ≤ .ofReal μ) →
    Near (mean ν (worth (h true) (fun r s => ind (out r s)) a)).toReal
      (mean ν (worth (h false) (fun r s => ind (out r s)) a)).toReal x e
/-- The rule `RuleOn` for a program with coins, with values computed by `worth`. It is `RuleC` with one added premise:
`hit` does not distinguish a query `y` from its stem `β y`. -/
def RuleCOn (β : Q → Q) (o : Q → Bool) (a : Coin.Prog Q R α) (μ x e : ℝ) : Prop :=
  ∀ (σ : Type) (ν : PMF σ) (h : Bool → (x : Q) → σ → R x × σ) hit (out : α → σ → Prop), Ahead.Pair o h hit →
    (∀ s y, hit s (β y) ↔ hit s y) → (∀ P : Coin.Prog Q R (Option Q), Base.Plain P →
      mean ν (worth (h false) (fun r s => ind (∃ y ∈ r, o y ∧ hit s y)) P) ≤ .ofReal μ) →
    Near (mean ν (worth (h true) (fun r s => ind (out r s)) a)).toReal
      (mean ν (worth (h false) (fun r s => ind (out r s)) a)).toReal x e
/-- The two forms of the rule agree: `RuleC` on `a` holds exactly when `Rule` holds on `ofCoins a`. The two values agree,
since `val` on `ofCoins a` equals `worth` on `a`. Each bound on the calls of `a` passes to `ofCoins a`. -/
def Coined : Prop := ∀ (Q α : Type) (R : Q → Type) (a : Coin.Prog Q R α),
  (∀ o μ x e, RuleC o a μ x e ↔ Rule o (ofCoins a) μ x e) ∧
  (∀ (σ : Type) (h : (x : Q) → σ → R x × σ) g s, val h g (ofCoins a) s = worth h g a s) ∧
  ∀ c n, a.Calls c n → Law.Calls c (ofCoins a) n
/-- The rule passes through a host that flips no coin. The host `an` answers a marked call by at most one marked call and
keeps its state there. It answers an unmarked call by unmarked calls alone. Under these premises, `RuleC` for `a`
gives `RuleC` for the served program. -/
def Served : Prop := ∀ (Q Q' α τ : Type) (R : Q → Type) (R' : Q' → Type) o o' (a : Coin.Prog Q R α)
  (an : (x : Q) → τ → Coin.Prog Q' R' (R x × τ)) m μ x e, Pointwise o o' 1 an →
  (∀ y t, ¬ o y → ∃ k, Common.Plain (fun z => !o' z) (an y t) k) → RuleC o a μ x e →
  RuleC o' (Prod.fst <$> a.serve an m) μ x e
/-- The two forms of the rule for whole stems agree: `RuleCOn` on `a` holds exactly when `RuleOn` holds on `ofCoins a`. -/
def CoinedOn : Prop := ∀ (Q α : Type) (R : Q → Type) (a : Coin.Prog Q R α) β o μ x e,
  RuleCOn β o a μ x e ↔ RuleOn β o (ofCoins a) μ x e
/-- The statement `Served` for whole stems. It adds three premises: the stems `β` and `β'` keep the marks, and calls with
one stem lead to first calls of the host with one stem. Under these premises, `RuleCOn` for `a` gives `RuleCOn` for
the served program. -/
def ServedOn : Prop := ∀ (Q Q' α τ : Type) (R : Q → Type) (R' : Q' → Type) (β : Q → Q) (β' : Q' → Q') (o : Q → Bool)
  (o' : Q' → Bool) (a : Coin.Prog Q R α) (an : (x : Q) → τ → Coin.Prog Q' R' (R x × τ)) m μ x e, (∀ y, o (β y) = o y) →
  (∀ w, o' (β' w) = o' w) → (∀ y t, (Cfg.head ⟨an (β y) t, ()⟩).map β' = (Cfg.head ⟨an y t, ()⟩).map β') →
  Pointwise o o' 1 an → (∀ y t, ¬ o y → ∃ k, Common.Plain (fun z => !o' z) (an y t) k) → RuleCOn β o a μ x e →
  RuleCOn β' o' (Prod.fst <$> a.serve an m) μ x e
end Gyre.Async.Ahead
