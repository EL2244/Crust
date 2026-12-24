import Sylvanite.Spec.Final.Simulator
import Sylvanite.Spec.Final.Refine
import Sylvanite.Spec.Final.Password
import Sylvanite.Spec.Final.RedOne
/-!
Models under a fixed hash function, averages over them, the laws of keys, and the cores of the client and key
arguments.
-/
open ENNReal MeasureTheory
namespace Sylvanite.Final
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type}

/-- The model with hash function `H` in which `e` answers the adversary's effect. -/
@[reducible] noncomputable def Model.at (M : Model Q R) (H : ∀ q, R q) {τ : Type}
    (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) : Model Q R where
  E := M.E
  RE := M.RE
  σ := τ
  init := PMF.pure t
  step
    | .inl x, s => e x s
    | .inr q, s => PMF.pure (H q, s)
  cost := M.cost

/-- A run in `M` is an average of runs under fixed functions, all of them in `ok`. -/
structure Model.Average (M : Model Q R) (ok : (∀ q, R q) → Prop) where
  Ω : MeasCat.{0}
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  H : Ω → ∀ q, R q
  hok : ∀ ω, ok (H ω)
  τ : Type
  e : Ω → ∀ x : M.E, τ → PMF (M.RE x × τ)
  t : Ω → τ
  meas : ∀ {α : Type} (c : M.Prog α) (E : α → Prop),
    Measurable fun ω => Pr ((M.at (H ω) (e ω) (t ω)).run c) E
  avg : ∀ {α : Type} (c : M.Prog α) (E : α → Prop),
    Pr (M.run c) E = ∫⁻ ω, Pr ((M.at (H ω) (e ω) (t ω)).run c) E ∂μ

abbrev Model.Pointwise (M : Model Q R) (ok : (∀ q, R q) → Prop) : Prop := Nonempty (M.Average ok)

/-- Under `H` the program has the one result `a`. -/
abbrev Gives {α} (H : ∀ q, R q) (c : Comp Q R α) (a : α) : Prop := c.eval H = PMF.pure a
/-- Under `H` the program may return `a`. -/
abbrev May {α} (H : ∀ q, R q) (c : Comp Q R α) (a : α) : Prop := a ∈ (c.eval H).support

namespace Scheme
variable (S : Scheme Q R Leak) (X : S.ClientSim) (M : Model Q R)

/-- How keys load under `H`. -/
structure KeyLaws (H : ∀ q, R q) : Prop where
  validate : ∀ pk r, ∃ o, Gives H (S.validate pk r) o
  shorten : ∀ pk, ∃ o, Gives H (S.shorten pk) o
  stored : ∀ sh r, ∃ o, Gives H (S.stored sh r) o
  fn : ∀ pk r t x, ∃ o, Gives H (S.fn pk r t x) o
  /-- The key depends on the public key and the reference that results. -/
  same : ∀ pk r r' l l' ck ck', Gives H (S.validate pk r) (l, some ck) →
    Gives H (S.validate pk r') (l', some ck') → S.cref ck = S.cref ck' → ck = ck'
  short : ∀ pk r l ck sh l' ck', Gives H (S.validate pk r) (l, some ck) →
    Gives H (S.shorten pk) (some sh) → Gives H (S.stored sh (S.cref ck)) (l', some ck') → ck' = ck
  /-- Outputs are not empty, and there is one for each input. -/
  outs : ∀ ck t xs l req st, May H (S.blind ck t xs) (l, some (req, st)) → ∀ resp l' y st',
    May H (S.finalize st resp) ((l', some y), st') → y.length = xs.length ∧ [] ∉ y
  /-- A session gives outputs at its first Finalize only. -/
  once : ∀ st resp o st', May H (S.finalize st resp) (o, st') → ∀ resp' o' st'',
    May H (S.finalize st' resp') (o', st'') → o'.2 = none

/-! ### The cores -/

def Cli.wShort {I} : Cli I → ℕ | .load (.short ..) => 1 | _ => 0

/-- Bounds on hash queries, loads, starts and finishes. -/
structure EnvBound {M : Model Q R} {α} (A : Env M Leak α) (qH qL qS qF : ℕ) : Prop where
  hash : Hashes A qH
  load : Calls A Cli.wLoad qL
  start : Calls A Cli.wStart qS
  finish : Calls A Cli.wFinish qF

/-- Real and simulated clients, under keys loaded with their proofs. -/
def SimCore (ε : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (A : Env M Leak α) qH qL qS qF, EnvBound A qH qL qS qF → Calls A Cli.wShort 0 →
    Close (ε qH qL qS qF) (S.withClients ⊤ A) ((S.simulated X false).withClients ⊤ A)

open Classical in
/-- The simulator that remembers whether it accepted a response with a deviation. -/
noncomputable def ClientSim.marked {S : Scheme Q R Leak} (X : S.ClientSim) : S.ClientSim :=
  { X with
    St := X.St × Bool
    start := fun k t l => Prod.map id (Option.map (Prod.map id (·, false))) <$> X.start k t l
    finish := fun st r => (fun o => (o.1, o.2,
      st.2 || decide (∃ d, o.1.2 = some d ∧ ∃ a ∈ d, a ≠ X.one))) <$> X.finish st.1 r }

/-- The probability that a simulated client accepts a response with a deviation. -/
noncomputable def devAdv {M : Model Q R} {α} (exact : Bool) (lim : ℕ∞) (A : Env M Leak α) : ℝ≥0∞ :=
  Pr (M.run (serve ((S.simulated X.marked exact).clients lim) A {})) fun o =>
    ∃ s, some s ∈ o.2.sessions ∧ s.2.2.2 = true

def DevCore (ε : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (A : Env M Leak α) (lim : ℕ) qH qL qS qF, EnvBound A qH qL qS qF →
    S.devAdv X true lim A ≤ ε lim qH qL qS qF

/-- Key soundness and binding for adversaries that only load keys. -/
def KeyCore (good : Bytes → Bytes → Comp Q R Bool) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (A : Env M Leak α) qH qL, EnvBound A qH qL 0 0 → S.keyAdv good A ≤ ε qH qL

/-- Two keys from fresh seeds have the same reference with probability at most `ε`. -/
def FreshCore (ε : ℝ≥0∞) : Prop :=
  Pr (M.run (hon (do
    let k ← Comp.coin S.seed >>= S.keyGen
    let k' ← Comp.coin S.seed >>= S.keyGen
    pure (k.2, k'.2)))) (fun o => ∃ a b, o = (some a, some b) ∧ S.ref a.1 = S.ref b.1) ≤ ε

end Scheme
end Sylvanite.Final
