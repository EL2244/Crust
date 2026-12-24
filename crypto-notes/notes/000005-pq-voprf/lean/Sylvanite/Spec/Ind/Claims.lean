import Sylvanite.Spec.Ind.Core
import Sylvanite.Spec.Final.Claims
import Sylvanite.Spec.Lemmas.Math.Final.ClientSym
/-!
The form of the theorems on the games of Machine.lean. A proof has two parts: `Tied`, which holds
for every hash function and assumes nothing, and the blinding and verifiability of the OPRF. The claims
hide only what the leakage omits at one step, and each instance must be read for that: which classes are
`anon`, whether each of them, with the classes apart from it, admits every input that a server can cause, what `L`
determines (the simulator's work is not bounded), and which traces of the OPRF its actions pass on (Witness/IndRule.lean).
-/
open ENNReal
namespace Sylvanite.Ind
open Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak D G α : Type} {RG : G → Type} {M : Model Q R}

/-- The calls of the clients as calls of `Core`. The state holds the references of the keys and
the reference, tag and inputs of each session. -/
def eager : ∀ q : Cli (List Bytes), Refs × List (Bytes × Bytes × List Bytes) →
    M.Adv (Core D) (Core.Ans Leak) (q.Ans Leak × Refs × List (Bytes × Bytes × List Bytes))
  | .load l, s => (fun o => (o, s.1 ++ [o.2], s.2)) <$> call (RG := Core.Ans Leak) (.load l)
  | .start k t xs, s => (·, s.1, s.2 ++ [((s.1.getD k none).getD [], t, xs)]) <$>
      call (RG := Core.Ans Leak) (.start (s.1.getD k none) t (xs.map List.length))
  | .finish j resp, s => do
    let o ← call (RG := Core.Ans Leak) (.finish j resp)
    let a := s.2.getD j default
    o.2.elim (pure ((o.1, none), s)) fun ds => (fun ys => ((o.1, some ys), s)) <$>
      (a.2.2.zip ds).mapM fun xd => call (RG := Core.Ans Leak) (.value a.1 a.2.1 xd.2 xd.1)

def overCore (A : Env M Leak α) : M.Adv (Core D) (Core.Ans Leak) α := Prod.fst <$> wrap eager A ([], [])

/-- On every path, Finalize is not called after `r` errors. This bounds the errors that the adversary
causes in all clients together. -/
def Stops : Env M Leak α → ℕ → Prop
  | .pure _, _ => True
  | .sample _ k, r => ∀ b, Stops (k b) r
  | .query (.inr (.finish ..)) k, r =>
    0 < r ∧ ∀ a, Stops (k a) (if a.1.isEmpty ∨ a.2.isSome then r else r - 1)
  | .query (.inr (.load _)) k, r | .query (.inr (.start ..)) k, r | .query (.inl _) k, r =>
    ∀ a, Stops (k a) r

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {F : Face} {Λ : Leakage F}

/-- A classical program beside an adversary of `M`. -/
def classical (M : Model Q R) (c : (rom Q R).Adv G RG α) : M.Adv G RG α :=
  c.subst fun
    | .inl (.inl e) => e.elim
    | .inl (.inr q) => alone (hon (Comp.ask q))
    | .inr q => call q

@[reducible] def Machine.on (K : Machine (rom Q R) G RG F) (M : Model Q R) : Machine M G RG F :=
  { K with step := fun i s h => classical M (K.step i s h), ask := fun x h => classical M (K.ask x h) }

@[reducible] def Simulator.on {B : Abstract Λ} (Y : Simulator (rom Q R) G RG B) (M : Model Q R) :
    Simulator M G RG B :=
  { Y with step := fun m i l s => classical M (Y.step m i l s), ask := fun x s => classical M (Y.ask x s) }

/-- The weight of the inputs. -/
def Obs.weight (w : F.In → ℕ) : Obs Λ → ℕ | .step _ _ i => w i | _ => 0

variable {S : Scheme Q R Leak} (X : S.ClientSim) (exact : Bool)
  (K : Machine (rom Q R) (Cli (List Bytes)) (Cli.Ans Leak) F) (leak : ∀ m, K.Sh → K.St → Λ.L m)
  {B : Abstract Λ} (Y : Simulator (rom Q R) (Core X.Dev) (Core.Ans Leak) B)
  (w : F.In → ℕ) (δ : ℕ → ℝ≥0∞)

/-- Over `core`, under any hash function, the clients and the simulator are within `δ`. So clients that
hide a secret by hashing it are not covered. The work of the simulator and of `core` is not counted. -/
def Tied : Prop := ∀ H (A : (fixed H).Adv (Obs Λ) (Obs.Ans Λ) Bool) m, Calls A (Obs.weight w) m →
  adv (withCore X exact ⊤ (overCore ((K.on _).play leak A))) (withCore X exact ⊤ ((Y.on _).play A)) ≤ δ m

/-- The claims. `real` plays a program against the OPRF and `ideal` against `core`. `ok P n`
says that the counts `n` bound `P`, which is the adversary together with the clients, on every path and
for all answers and coins: clients must test the lengths of what they hash. `split` only carries a bound over; the
instance bounds the ideal side. -/
structure ClientInd {ι : Type} (real : Env M Leak Bool → ℝ≥0∞)
    (ideal : M.Adv (Core X.Dev) (Core.Ans Leak) Bool → ℝ≥0∞) (ok : Env M Leak Bool → ι → Prop)
    (ε : ι → ℝ≥0∞) : Prop where
  obs : ∀ A n m, ok ((K.on M).play leak A) n → Calls A (Obs.weight w) m →
    gap (real ((K.on M).play leak A)) (ideal ((Y.on M).play A)) ≤ ε n + δ m
  swap : ∀ A n m, (∀ b, ok ((K.on M).play leak (swapped b A)) n ∧ Calls (swapped b A) (Obs.weight w) m) →
    gap (real ((K.on M).play leak (swapped false A))) (real ((K.on M).play leak (swapped true A))) ≤
      2 * (ε n + δ m)
  split : ∀ kin ready k A n m, ok ((K.on M).play leak (split kin ready k A)) n →
    Calls (split kin ready k A) (Obs.weight w) m → real ((K.on M).play leak (split kin ready k A)) ≤
      ideal ((Y.on M).play (split kin ready k A)) + (ε n + δ m)

/-- Every tie gives the claims. -/
def Composes {ι : Type} (real : Env M Leak Bool → ℝ≥0∞)
    (ideal : M.Adv (Core X.Dev) (Core.Ans Leak) Bool → ℝ≥0∞) (ok : Env M Leak Bool → ι → Prop)
    (ε : ι → ℝ≥0∞) : Prop :=
  ∀ (F : Face) (Λ : Leakage F) K leak (B : Abstract Λ) Y w δ, Tied X exact K leak Y w δ →
    ClientInd X K leak (B := B) Y w δ real ideal ok ε

variable (Γ : Play M Leak)
  (ideal : Bool → ℕ∞ → M.Adv (Core X.Dev) (Core.Ans Leak) Bool → ℝ≥0∞)
  (ok : Env M Leak Bool → Count → ℕ → Prop) (work : Count → ℕ) (ε : ℕ → Count → ℕ → ℝ≥0∞)
  (slack : ℕ → ℝ≥0∞) (verifiable : Prop) (tries : ℕ → ℕ → ℝ≥0∞)

/-- For the games `Γ` of a suite. `ε q n T` is the cost of simulating `q` sessions, and at `q = 0`
that of binding keys; `tries R T` is the gain from `R` errors; `ideal exact lim` plays against `core`;
`work n` is the number of hash calls that the counts `n` stand for; `slack N` is the loss of the model of the hash
function after `N` of its own calls. -/
structure Blinding : Prop where
  blind : ∀ lim P n N T, ok P n N → work n ≤ T →
    gap (Γ.clients lim P) (ideal false lim (overCore P)) ≤ ε n.start n T + ε 0 n T + slack N
  exact : verifiable → ∀ (R : ℕ) P n N T, ok P n N → work n + R ≤ T →
    gap (Γ.clients R P) (ideal true R (overCore P)) ≤ tries R T + ε n.start n T + ε 0 n T + slack N
  /-- Clients whose simulator may use the deviations. No limit on errors is needed. -/
  plain : Composes X false (Γ.clients ⊤) (ideal false ⊤)
    (fun P (x : Count × ℕ × ℕ) => ok P x.1 x.2.1 ∧ work x.1 ≤ x.2.2)
    fun x => ε x.1.start x.1 x.2.2 + ε 0 x.1 x.2.2 + slack x.2.1
  /-- Clients that show outputs, and that stop by themselves after `R` errors in all. -/
  shown : verifiable → ∀ R : ℕ, Composes X true (Γ.clients ⊤) (ideal true ⊤)
    (fun P (x : Count × ℕ × ℕ) => ok P x.1 x.2.1 ∧ work x.1 + R ≤ x.2.2 ∧ Stops P R)
    fun x => tries R x.2.2 + ε x.1.start x.1 x.2.2 + ε 0 x.1 x.2.2 + slack x.2.1
  /-- What a proof of `Tied` may use of the simulator in `core`. -/
  laws : ∀ H, SimLaws X H

/-- Claims with the arguments of `Blinding`. -/
abbrev Form (Q : Type) (R : Q → Type) : Type 1 := ∀ {Leak : Type} {M : Model Q R} {S : Scheme Q R Leak}
  (X : S.ClientSim), Play M Leak → (Bool → ℕ∞ → M.Adv (Core X.Dev) (Core.Ans Leak) Bool → ℝ≥0∞) →
  (Env M Leak Bool → Count → ℕ → Prop) → (Count → ℕ) → (ℕ → Count → ℕ → ℝ≥0∞) → (ℕ → ℝ≥0∞) → Prop →
  (ℕ → ℕ → ℝ≥0∞) → Prop

end Sylvanite.Ind
