import Nunatak.Statement.Protocol
import Common.Tools.Law
import Common.Tools.Coupled
/-! # The protocol with false values refused

An honest signer that checks a value of a corrupt signer under a tag accepts it if the tag passes. The ideal parties
refuse every value that differs from the true one, whatever its tag, and answer as the real parties do on a failed tag.
Beside the state, a record keeps each false value that an honest signer checked, with its tag, and the batch of each
attempt. The two runs agree until some recorded value passes its check under the keys of the state (`Bad`). -/
noncomputable section
namespace Nunatak.Protocol
open Classical Finset Function Common

variable {M : EtaMac}

/-- A false value that a corrupt signer sent with its tag, and that an honest signer checked: `eta j i e τ` is a value
`η` of signer `i` in attempt `j`, and `vec j i ch v τ` a pair `(ψ, ψ')` of signer `i` under the challenge `ch`. -/
inductive Rec (M : EtaMac)
  | eta (j : ℕ) (i : Signer) (e : Eta) (τ : M.F)
  | vec (j : ℕ) (i : Signer) (ch : Fin 256 → ℤ) (v : ModPair) (τ : Tag)

/-- The record passes its check under the keys of the state. -/
def Rec.Passes (st : State M) : Rec M → Prop
  | .eta j i e τ => ∃ t ∈ st.attempts[j]?, τ = M.tag (t.key i).2.2 e
  | .vec j i ch v τ => ∃ t ∈ st.attempts[j]?, τ = expectedTag t ch i v

/-- The bookkeeping beside a state: the batch of each attempt, and the false values that honest signers checked. -/
structure Extra (M : EtaMac) where (batchOf : List ℕ) (records : List (Rec M))

/-- Some recorded false value passes its check. -/
def Bad (u : State M × Extra M) : Prop := ∃ r ∈ u.2.records, r.Passes u.1

section Ideal
variable (c : Corruption) (A : Mat) (piece : Party → ModPair)

/-- The false value that the ask shows an honest signer, if it is one: a value of a corrupt signer that differs from the
true one, at a step where the honest signer checks it. -/
def falseRec : Ask M → State M → Option (Rec M)
  | .step2 j _ m, st => match st.find j with
    | some (t, n) =>
      if c.At n.roles 1 ∧ t.message 1 = none ∧ n.spent 1 = false ∧ m.1 ≠ t.eta 0 then some (.eta j 0 m.1 m.2) else none
    | none => none
  | .step3 j m, st => match st.find j with
    | some (t, n) =>
      if c.At n.roles 2 ∧ t.message 0 ≠ none ∧ n.live 0 = some j ∧ n.spent 0 = false ∧ m.1 ≠ t.eta 1 then
        some (.eta j 1 m.1 m.2.1)
      else none
    | none => none
  | .step4 j m, st => match st.find j with
    | some (t, n) => match t.message 1, t.challenge 1 with
      | some _, some ch =>
        if c.At n.roles 1 ∧ n.live 1 = some j ∧ n.spent 1 = false ∧ m.1 ≠ responseAt A piece n t ch.2.2 0 then
          some (.vec j 0 ch.2.2 m.1 m.2)
        else none
      | _, _ => none
    | none => none
  | .step5 j m, st => match st.find j with
    | some (t, n) => match m, t.message 0, t.challenge 0, t.topHeard with
      | some (lo, psi, tag, _, _), some _, some ch, some hi =>
        if c.At n.roles 2 ∧ n.live 0 = some j ∧ n.spent 0 = true ∧ (psi, joinBits hi lo) ≠ responseAt A piece n t ch.2.2 1
        then some (.vec j 1 ch.2.2 (psi, joinBits hi lo) tag)
        else none
      | _, _, _, _ => none
    | none => none
  | _, _ => none

/-- What the honest signer does with a value whose tag fails, at the steps where it checks one: it aborts, which ends its
session. At step 2 it first marks the attempt used and drops its nonce. -/
def refuse : (x : Ask M) → State M → Option (Ask.Reply x × State M)
  | .step2 j msg _, st => (st.find j).map fun tn =>
      (none, (st.put j { tn.1 with message := update tn.1.message 1 (some msg) } (tn.2.spend 1) [(msg, none)]).endSession
        (tn.2.roles 2))
  | .step3 j _, st => (st.find j).map fun tn => (none, st.endSession (tn.2.roles 1))
  | .step4 j _, st => (st.find j).map fun tn => (none, st.endSession (tn.2.roles 2))
  | .step5 j _, st => (st.find j).map fun tn => (none, st.endSession (tn.2.roles 1))
  | _, _ => none

/-- The bookkeeping after an ask: a prepared attempt records its batch, and a false value that an honest signer checks is
recorded. -/
def book (x : Ask M) (st : State M) (e : Extra M) : Extra M :=
  ⟨match x with
    | .prepare b k .. => match st.batches[b]?, st.nonces[k]? with
      | some bb, some nn => if bb.roles = nn.roles then e.batchOf ++ [b] else e.batchOf
      | _, _ => e.batchOf
    | _ => e.batchOf,
   (falseRec c A piece x st).toList ++ e.records⟩
end Ideal

section Hosts
variable [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The ideal parties: a false value is refused, as on a failed tag. -/
def partiesI : (x : W.Q ⊕ Ask M) → State M → W.Prog (Two W.R Ask.Reply x × State M)
  | .inl y, st => parties W c a s piece (.inl y) st
  | .inr x, st => match falseRec c a.2 piece x st, refuse x st with
    | some _, some r => pure r
    | _, _ => parties W c a s piece (.inr x) st

/-- The real parties with the bookkeeping. -/
def partiesX : (x : W.Q ⊕ Ask M) → State M × Extra M → W.Prog (Two W.R Ask.Reply x × State M × Extra M)
  | .inl y, u => (fun r => (r.1, r.2, u.2)) <$> parties W c a s piece (.inl y) u.1
  | .inr x, u => (fun r => (r.1, r.2, book c a.2 piece x u.1 u.2)) <$> parties W c a s piece (.inr x) u.1

/-- The ideal parties with the bookkeeping. -/
def partiesIX : (x : W.Q ⊕ Ask M) → State M × Extra M → W.Prog (Two W.R Ask.Reply x × State M × Extra M)
  | .inl y, u => (fun r => (r.1, r.2, u.2)) <$> partiesI W c a s piece (.inl y) u.1
  | .inr x, u => (fun r => (r.1, r.2, book c a.2 piece x u.1 u.2)) <$> partiesI W c a s piece (.inr x) u.1
end Hosts
end Nunatak.Protocol
