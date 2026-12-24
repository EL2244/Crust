import Sylvanite.Spec.Uc.QWrap
import Sylvanite.Proof.Math.Uc.Absorb
import Sylvanite.Proof.Math.Uc.Fixed
import Sylvanite.Proof.Math.Final.ClientTyped
/-! The laws and cores from which simulation under honest keys follows. -/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} (C : S.ClientSim) (L : S.Last)
  (K : Kit S O) (reply : C.St → Comp Q R Bytes) (setLens : List ℕ → C.St → C.St)

def Made (S : Scheme Q R Leak) (H : ∀ q, R q) (sk : S.SK) (pk : Bytes) : Prop :=
  ∃ s ∈ S.seed.support, ∃ l, May H (S.keyGen s) (l, some (sk, pk))

/-- The laws under a fixed hash function; see Proof/Math/Uc/Defs.lean. -/
structure Laws (H : ∀ q, R q) : Prop where
  key : S.KeyLaws H
  honest : S.HonestLaws C reply K.again H
  last : S.LastLaws L H
  derive : ∀ m ∈ S.master.support, ∀ l, ∃ s ∈ S.seed.support, Gives H (S.derive m l) s
  pinned : ∀ pk r l ck, Gives H (S.validate pk (some r)) (l, some ck) → S.cref ck = r
  pinnedShort : ∀ sh r l ck, Gives H (S.stored sh r) (l, some ck) → S.cref ck = r
  unpinned : ∀ pk r l ck, Gives H (S.validate pk r) (l, some ck) →
    ∃ l', Gives H (S.validate pk none) (l', some ck)
  start : ∀ ck t lens l o, May H (C.start ck t lens) (l, some o) → lens.length = S.nOut ∧
    K.okLens lens ∧ ∀ n ∈ lens, ∃ l', Gives H (L.permit (S.cref ck) t n) (l', true)
  relen : ∀ ck t lens lens', K.okLens lens → K.okLens lens' → (C.start ck t lens).eval H =
    ((C.start ck t lens').eval H).map
      (Prod.map (K.relen lens) (Option.map (Prod.map id (setLens lens))))
  relenFin : ∀ st lens r, (C.finish (setLens lens st) r).eval H =
    ((C.finish st r).eval H).map (Prod.map (Prod.map (K.relenFin lens) id) (setLens lens))
  exact : ∀ ck t lens l req st, May H (C.start ck t lens) (l, some (req, st)) → ∀ a, Gives H (reply st) a →
    ∀ r l' d st', May H (C.finish st r) ((l', some d), st') → (∀ e ∈ d, e = C.one) → r = a
  again : ∀ pk t r a l b, May H (K.again pk t r a) (l, some b) → b = a
  correct : ∀ sk pk l ck, Made S H sk pk → Gives H (S.validate pk (some (S.ref sk))) (l, some ck) →
    ∀ t xs l₁ req st, May H (S.blind ck t xs) (l₁, some (req, st)) →
    ∀ req' l₂ a, S.reqId req' = S.reqId req → May H (S.blindEval sk t req') (l₂, some a) →
    ∀ ys, List.Forall₂ (fun x y => ∃ l₃, Gives H (S.evaluate sk t x) (l₃, some y)) xs ys →
    ∀ o, May H (S.finalize st a) o → o.1.2 = some ys

/-- Everything that holds without a probability, in the model M. -/
structure Setting [Fintype O] [Nonempty O] (M : Model Q R) (cKey cLoad cBlind cEval cFin cVal : ℕ) : Prop where
  avg : M.Pointwise (Laws C L K reply setLens)
  inj : Function.Injective K.bytes
  out : S.out = (PMF.uniformOfFintype O).map K.bytes
  nonce : ∀ ys : List O, ys.length = S.nOut → K.okLens (ys.map fun y => (K.bytes y).length)
  costs : S.Costs C cKey cLoad cBlind cEval cFin cVal
  again : ∀ pk t r a, (K.again pk t r a).QBound cEval
  few : C.Few

variable (S) (M : Model Q R)

def SimFull (ε : (qH qL qS qF : ℕ) → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (Z : Scheme.Env M Leak α) lim qH qL qS qF, Scheme.EnvBound Z qH qL qS qF →
    Close (ε qH qL qS qF) (S.withClients lim Z) ((S.simulated C false).withClients lim Z)

/-- The prefix of a simulated request is hard to predict. -/
def EntropyCore (ε ε' : ℝ≥0∞) : Prop :=
  ∀ (H : ∀ q, R q) ck t lens (ps : Finset Bytes),
    Pr ((C.start ck t lens).eval H) (fun o => ∃ r ∈ o.2, S.reqId r.1 ∈ ps) ≤ ps.card * ε + ε'

variable {M} in
/-- The probability that a simulated client accepts a response with a deviation. In plain suites
it is about 1 once a response is altered in transit. -/
noncomputable def altAdv {free : Q → Prop} {α} (lim : ℕ∞) (Z : Env M free Leak α) : ℝ≥0∞ :=
  S.devAdv C false lim (asClientEnv S Z)

variable {M} in
/-- Bounds on an adversary against the servers that runs no sessions through them. -/
structure SrvBound {α} (A : M.Adv Srv (Srv.Ans Leak) α) (qH u qU qE qV qC : ℕ) : Prop where
  hash : Model.Hashes A qH
  key : Calls A Srv.wKey u
  upkeep : Calls A Srv.wUpkeep qU
  eval : Calls A Srv.wEval qE
  value : Calls A Srv.wValue qV
  check : Calls A Srv.wCheck qC
  session : Calls A (fun q => q.wSession + q.wFinish) 0

/-- The hash queries of the wrapper. -/
def tWrap (cLoad cBlind cEval cFin qH qE qL qS qF : ℕ) : ℕ :=
  qH + (qE * (cEval + cFin) + qL * cLoad + qS * cBlind + qF * cFin)

/-- The error on the ideal side, times the size of the output space. -/
def nIdeal (n qE qV qS qF : ℕ) : ℕ := (qV + (qE + qF) * n) + qS * n * (qS * n + (2 * qE + 2 * qF) * n + qV)

end Sylvanite.Final.Uc.Wrap
