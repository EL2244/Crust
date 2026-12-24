import Sylvanite.Spec.Passwords.OprfTerms
import Sylvanite.Spec.Passwords.Numbers
import Sylvanite.Spec.Math.Passwords.Rom
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
import Sylvanite.Spec.Lemmas.Math.Quantum.SearchMore
import Sylvanite.Spec.Uc.QClaims
import Sylvanite.Spec.Math.Nizk.Key
/-!
What the games need of a simulation theorem: the costs of a simulator, the closeness of the games to the ideal world,
and the form of both for classical adversaries.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Sylvanite.Comp

variable {Leak G α : Type} {RG : G → Type} {M : Model Bytes H}
variable (hard : Stretch → Bytes → Bytes → Bytes)

/-- The weights cover what the game's steps do. -/
structure Covered (g : Game G RG α) (w : Weights G) (U : ℕ) where
  v : Price → G → ℕ
  u : G → ℕ
  costed : ∀ a, g.Costed a a.rand (v a) u U
  u_le : ∀ q, u q ≤ w.key q
  none : ∀ q, v {} q = 0
  gen : ∀ q, v { gen := 1 } q ≤ w.key q
  eval : ∀ q, v { eval := 1 } q ≤ w.evals * w.call q
  load : ∀ q, v { load := 1 } q ≤ w.loads * w.call q
  start : ∀ q, v { start := 1 } q ≤ w.sessions * w.own q
  fin : ∀ q, v { fin := 1 } q ≤ w.sessions * w.own q
  corrupt : ∀ q, v { corrupt := 1 } q ≤ (if w.all then U else 1) * w.theft q
  block : ∀ q, v { block := 1 } q ≤ w.blocks * w.call q

variable {hard} {g : Game G RG α} {w : Weights G} {A : Adv M Leak G RG α} {b : Budget}

section
variable {O : Type} {W : World Bytes H O} (X : Simulator M W Leak)
omit X in
/-- A call costs `c`, and a corruption at most 2^25. -/
def callPrice (c : ℕ) : Uc.SimQ → ℕ | .corrupt _ => min c (2 ^ 25) | _ => c
/-- The simulator makes at most `a` oracle queries per query of the adversary and `callPrice c` per call; bought values
count. -/
def Steps (a c : ℕ) : Prop := ∀ q s, (X.step q s).Cost (Sum.elim (Sum.elim W.M.cost fun _ => 1) fun _ => 1)
  (Sum.elim (fun q => a * Sum.elim M.cost (fun _ => 1) q) (callPrice c) q)
/-- It reads or buys at most one value per query of the adversary, and none otherwise. -/
def Values : Prop := ∀ q s,
  (X.step q s).Cost (Sum.elim (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1)) fun _ => 1)
    (Sum.elim (Sum.elim M.cost fun _ => 1) (fun _ => 0) q)
end

/-- A class of games. -/
abbrev Class := ∀ {G RG α}, Game G RG α → Prop
def Class.all : Class := fun _ => True

/-- The linear games of the class whose steps the weights cover are, as played, within the OPRF's term of the ideal
world. -/
def Close' {W : World Bytes H Digest} (cls : Class) (Γ : Played M Leak) (hard : Stretch → Bytes → Bytes → Bytes)
    (S : Scheme Bytes H Leak) (X : Simulator M W Leak)
    (ver : Bool) (o : Oprf M Leak) (n : Count) (k : ℕ × ℕ) (T : ℕ) : Prop :=
  ∀ {G RG α} {g : Game G RG α} {w : Weights G} {b A}, w.count b = n → w.extra b = k → g.Linear → cls g →
    Covered g w b.keys → w.Bounds A b → adv (Γ g A) (hybrid hard S X ver g A) ≤ o.err g A n k T

variable (Γ : Played M Leak) (hard) (S : Scheme Bytes H Leak) (a c : ℕ) (ver : Bool) (o : Oprf M Leak)

/-- A classical simulator with its costs. -/
def RomSimBy (X : Simulator M (World.rom Bytes H encD) Leak) : Prop := Steps X a c ∧ Values X ∧
  ∀ n k T, o.fits n k T → 0 < n.key → Close' Class.all Γ hard S (upSimRom X) ver o n k T
end Sylvanite.Pw
