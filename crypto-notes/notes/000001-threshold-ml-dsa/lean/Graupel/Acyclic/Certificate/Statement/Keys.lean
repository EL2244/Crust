import Graupel.Acyclic.Statement.Setup
import Graupel.Proof.RowsSpec
import Graupel.Statement.Circuit.NoiseBounds
/-! # Graupel with no key cycle: bad keys

Drawn lists three bounds on each large key, one on the opening key, and bounds on the norms of
errors and seed values. Hypothesis E of proofs/graupel.md adds a bound on the norms of the lock secrets. These claims bound the chance that one draw of the dealer of Statement/Setup leaves
them. Embeddings, kept embeddings (one of each conjugate pair) and the sets of 256 embeddings are those of
Graupel/Statement/Circuit/NoiseBounds, a size is the absolute value at an embedding, and a norm (Proof.Rows.size) is the Euclidean norm of the coefficients. The bound leaves out zero keys of
the PRF and cut halves, which add under 2 ^ (-231) by code/calc/graupel/acyclic_numbers.py. The model has no test on such keys and cuts no half, so they are no bad event here.

No claim leads from Drawn to Evaluator.Right. So no evaluator that runs the list is shown to be correct at 2 ^ (-130.9). -/
noncomputable section
namespace Graupel.Acyclic.Certificate
open Classical Finset Common
open Graupel.Proof.Noise (Emb odd Kept ex s2max)

/-- The bound on the size of a large key at each embedding. -/
def smax : ℝ := 650
/-- The bound on the sum of the squared sizes of a large key over one embedding of each conjugate pair. -/
def etot : ℝ := 231800000
/-- A large key meets three bounds. The second is ex = 2,255,000, over each set of 256 embeddings that
agree on ζ₅, ζ₇ and ζ₁₁. -/
def Inside (S : RingSk) : Prop := (∀ σ : Emb, ‖σ S‖ ≤ smax) ∧
  (∀ σ : Emb, ∑ τ : Emb with odd τ = odd σ, ‖τ S‖ ^ 2 ≤ ex) ∧ ∑ σ : Emb with Kept σ, ‖σ S‖ ^ 2 ≤ etot
/-- **The three tails of one key.** -/
def Tails : Prop := let key := partsOf sparseTernary
  chance key (fun v => ∃ σ : Emb, smax < ‖σ (RingSk.element v)‖) ≤ .ofReal (2 ^ (-137.3 : ℝ)) ∧
  chance key (fun v => ∃ σ : Emb, ex < ∑ τ : Emb with odd τ = odd σ, ‖τ (RingSk.element v)‖ ^ 2) ≤ .ofReal (2 ^ (-142.1 : ℝ)) ∧
  chance key (fun v => etot < ∑ σ : Emb with Kept σ, ‖σ (RingSk.element v)‖ ^ 2) ≤ .ofReal (2 ^ (-140.1 : ℝ))

/-- Each entry of e is an error of norm at most 42,200, and it is 0 on a seed row. -/
def Quiet (l : List Row) (e : RowValues l) : Prop := ∀ i : Fin l.length, ∃ v, Proof.Rows.size v ≤ 42200 ∧
  ((∃ b, l[i].holds = .seed b) → v = 0) ∧ e i = RingSk.reduce _ (RingSk.element v)
/-- The value y is the image under f of a vector of norm at most 42,200. -/
def Short {R : Type} (f : Coefficients → R) (y : R) : Prop := ∃ v, ∑ k, v k ^ 2 ≤ 42200 ^ 2 ∧ y = f v
/-- The errors of the rows under the large keys: their phases less their payloads. -/
def errorSk (κ : Keys) : rowsSk.R := κ.table.bodiesSk + κ.table.halvesSk * rowsSk.into κ.sk - payloadSk κ.sk κ.s κ.Γ
/-- The errors of the rows under ok. -/
def errorOk (κ : Keys) : rowsOk.R := κ.table.bodiesOk + κ.table.halvesOk * rowsOk.into κ.ok - payloadOk κ.sk κ.s.1 κ.g κ.ok
/-- All draws lie within their bounds: the 39 keys, ok (size at most s2max = 902.5), the 48 seed values (norm at most
9380 * 284.2), the errors of all 316 rows and the five lock secrets (norm at most 27). Three more bounds hold on each draw:
on the coefficients of the signing key, on those of ok, and on the product of Γ with the autocorrelation of a good
challenge. -/
structure Drawn (κ : Keys) : Prop where
  keys : ∀ j, Inside (RingSk.element (κ.sk.1 j))
  ok : ∀ σ : Emb, ‖σ (RingSk.ofOk (RingOk.element κ.ok))‖ ≤ s2max
  seeds : ∀ r, Proof.Rows.size (κ.sk.2 r) ≤ 9380 * 284.2
  large : ∀ j : Fin 39, Quiet (rowsUnder j) (errorSk κ j)
  toOk : Quiet (rowsUnder 39) (errorOk κ).1
  small : Short ringElement (errorOk κ).2.1 ∧ (∀ r, Short ringElement ((errorOk κ).2.2.1 r)) ∧
    ∀ r, Short LockRing.element ((errorOk κ).2.2.2 r)
  signing : (∀ i, |κ.s.1 i| ≤ 32) ∧ ∀ i, |κ.s.2 i| ≤ 32
  locks : ∀ k, ∑ i, κ.g k i ^ 2 ≤ 729
  ternary : ∀ i, |κ.ok i| ≤ 1
  gamma : ∀ c, GoodChallenge c → |((∑ i, autocorrelation c i * κ.Γ i : ℤ) : ℝ)| ≤ 2 ^ (26.9 : ℝ)
/-- A single draw, with a signing key that passes the key test, leaves its bounds with chance at most 2 ^ (-130.9). -/
def Rare : Prop := chance keyGenDist (¬ Drawn ·) ≤ .ofReal (2 ^ (-130.9 : ℝ))
end Graupel.Acyclic.Certificate
