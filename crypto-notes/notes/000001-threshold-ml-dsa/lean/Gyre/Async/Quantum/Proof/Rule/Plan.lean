import Gyre.Async.Proof.Keys.Run
import Gyre.Async.Proof.Signing.ActsDeal
import Gyre.Async.Proof.Signing.CoverRunNodes
import Gyre.Async.Quantum.Proof.Rule.Coin
import Gyre.Async.Quantum.Statement.Rule
import Gyre.Async.Witness.Keys.SignVal
open Gyre.Async.Base.CoverRun Common Common.Coin
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Gyre.Async.Ahead Common.Ahead Classical
open Gyre.Async.Base.CoverRun (nodes)
open Common (mean ind)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {α : Type} (E : Coupling.Env L)

abbrev Wide (I : Idx L) := Ω I × (I.S → V L)
def third (ψ : I.S → V L) : Place (V L) → V L := inField sidOf (table I.S ψ)
def fake (ψ : Place (V L) → V L) : (x : Call₂ (V L)) → x.Reply
  | .old (.hash y) => ψ y | .old (.guess ..) => false | .old (.fips _) => 0 | .old (.act _) => none
  | .mul _ => 0 | .salt .. => none
def maskH (z : Wide I) (x : Call₂ (V L)) (σ : State ℕ (V L)) : x.Reply × State ℕ (V L) :=
  if Hid E z.1 x then (fake (third z.2) x, σ) else realH E z.1 x σ
def mask (t : Call₂ (V L) → Prop) (ψ : Place (V L) → V L) : Coin.Prog (Call₂ (V L)) Call₂.Reply α → Coin.Prog (Call₂ (V L)) Call₂.Reply α
  | .ret a => .ret a
  | .coin n k => .coin n fun i => mask t ψ (k i)
  | .ask x k => if t x then mask t ψ (k (fake ψ x)) else .ask x fun r => mask t ψ (k r)
def swap (z : Wide I) : Wide I :=
  (((fun y => if Hid E z.1 (.old (.hash y.1)) then z.2 y else z.1.1.1 y, z.1.1.2), z.1.2),
    fun y => if Hid E z.1 (.old (.hash y.1)) then z.1.1.1 y else z.2 y)
def Within (C : Finset (Call₂ (V L))) : Coin.Prog (Call₂ (V L)) Call₂.Reply α → Prop
  | .ret _ => True
  | .coin _ k => ∀ i, Within C (k i)
  | .ask x k => x ∈ C ∧ ∀ r, Within C (k r)
abbrev acts (x : Call₂ (V L)) : Bool := x matches .old (.act _)
structure Side {σ' : Type} (G : Ω I → (x : Call₂ (V L)) → σ' → x.Reply × σ') (s' : σ')
    (X : Ω I → Forgery → State ℕ (V L) → Prop) (Y : Ω I → Forgery → σ' → Prop) : Prop where
  trade : ∀ z x g, G (swap E z).1 x g = if Hid E z.1 x then (fake (third z.2) x, g) else G z.1 x g
  still : ∀ z f g, Y (swap E z).1 f g ↔ Y z.1 f g
  carry : ∀ (a : Foe L) n ω ω' Δ f, Base.Plain a → Fine E ω a n →
    Linked E ω ω' (realAt E ω a n).st (made E ω a n) Δ → (realAt E ω a n).prog = .ret f →
    X ω f (realAt E ω a n).st → ∃ f', (stage (G ω') a s' n).prog = .ret f' ∧ Y ω' f' (stage (G ω') a s' n).st
structure Roomy (I : Idx L) (C : Finset (Call₂ (V L))) (a : Foe L) (b : ℕ) : Prop where
  real : ∀ ω : Ω I, ∀ v ∈ CoverRun.nodes (realH E ω) a .init, ∀ x ∈ v.1, x ∈ C
  masked : ∀ z : Wide I, ∀ v ∈ CoverRun.nodes (maskH E z) a .init, ∀ x ∈ v.1, x ∈ C
  aimed : ∀ x ∈ C, Aimed I x
  all : ∀ a' : Foe L, Base.Plain a' → Within C a' → a'.Calls acts b → Enough E I a'
  own : ∀ a', Resolves a a' → ∀ t ψ, Enough E I (mask t ψ a')
variable [Fintype L]
abbrev avg (f : Ω I → ℝ≥0∞) : ℝ≥0∞ := mean (Common.unif (Ω I)) f
abbrev avgW (f : Wide I → ℝ≥0∞) : ℝ≥0∞ := mean (Common.unif (Wide I)) f
variable (L)
def Core : Prop := ∀ (E : Coupling.Env L) (I : Idx L) (a : Foe L) (σ' : Type) G (s' : σ') X Y, E.Fit →
  Base.Plain a → (∀ t ψ, Enough E I (mask t ψ a)) → Side E G s' X Y →
  avgW (fun z : Wide I => worth (maskH E z) (fun f σ => ind (X z.1 f σ ∧ (E.c z.1).NoLuck σ)) a .init) ≤
    avg fun ω => worth (G ω) (fun f g => ind (Y ω f g)) a s'
def Named : Prop := ∀ (E : Coupling.Env L) (I : Idx L) (C : Finset (Call₂ (V L))) (b : ℕ)
  (P : Coin.Prog (Call₂ (V L)) Call₂.Reply (Option (Call₂ (V L)))), E.Fit → Base.Plain P → Within C P → P.Calls acts b →
  (∀ x ∈ C, Aimed I x) →
  (∀ a' : Foe L, Base.Plain a' → Within C a' → a'.Calls acts b → Enough E I a') →
  avgW (fun z : Wide I => worth (maskH E z)
    (fun r σ => ind (∃ x ∈ r, x ∈ C ∧ Hid E z.1 x ∧ (E.c z.1).NoLuck σ)) P .init) ≤ .ofReal (1 / 2 ^ 256)
def Masked : Prop := ∀ (E : Coupling.Env L) (I : Idx L) C (a : Foe L) (b : ℕ) (x e : ℝ)
  (X : Ω I → Forgery → State ℕ (V L) → Prop), E.Fit → a.Calls acts b → Roomy E I C a b →
  RuleCOn stem oracle a (1 / 2 ^ 256) x e →
  Near (avg fun ω => worth (realH E ω) (fun f σ => ind (X ω f σ ∧ (E.c ω).NoLuck σ)) a .init).toReal
    (avgW fun z : Wide I => worth (maskH E z) (fun f σ => ind (X z.1 f σ ∧ (E.c z.1).NoLuck σ)) a .init).toReal x e
def Room : Prop := ∀ (E : Coupling.Env L) H (a : Foe L) (b : ℕ), ∃ C, ∃ I₀ : Idx L, ∀ I : Idx L, I.H = H →
  I₀.S ⊆ I.S → I₀.M ⊆ I.M → I₀.R ⊆ I.R → I₀.P ⊆ I.P → I₀.T ⊆ I.T → I₀.K ⊆ I.K → I₀.C ⊆ I.C → Roomy E I C a b
def Rules {L : Type} [Field L] [Algebra Fq L] (a : Foe L) (x e : ℝ → ℝ) : Prop :=
  ∀ μ, 0 ≤ μ → 0 ≤ x μ ∧ 0 ≤ e μ ∧ RuleCOn stem oracle a μ (x μ) (e μ)
def Lucky : Prop := ∀ (E : Coupling.Env L) H (a : Foe L) (b : ℕ) x e, E.Fit → a.Calls acts b → Rules a x e →
  ∃ S₀ M₀, ∀ I : Idx L, I.H = H → S₀ ⊆ I.S → M₀ ⊆ I.M →
    avg (fun ω : Ω I => worth (realH E ω) (fun _ σ => ind (¬ (E.c ω).NoLuck σ)) a .init) ≤ .ofReal (luck E.p b x e)
def Staged : Prop := ∀ (E : Coupling.Env L) H (a : Foe L) (b : ℕ) x e, E.Fit → a.Calls acts b → Rules a x e →
  ∃ I₀ : Idx L, ∀ I : Idx L, I.H = H → I₀.S ⊆ I.S → I₀.M ⊆ I.M → I₀.R ⊆ I.R → I₀.P ⊆ I.P → I₀.T ⊆ I.T →
    I₀.K ⊆ I.K → I₀.C ⊆ I.C → ∀ (σ' : Type) G (s' : σ') X Y, Side (I := I) E G s' X Y →
    Near ((avg fun ω => worth (realH E ω) (fun f σ => ind (X ω f σ)) a .init).toReal - luck E.p b x e)
      (avg fun ω => worth (G ω) (fun f g => ind (Y ω f g)) a s').toReal (x (1 / 2 ^ 256)) (e (1 / 2 ^ 256))
end Gyre.Async.Rule
