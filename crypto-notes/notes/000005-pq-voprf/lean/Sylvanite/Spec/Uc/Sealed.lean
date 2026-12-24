import Sylvanite.Spec.Uc.Claims
/-!
Responses authenticated before Finalize. A filter between the environment and the parties always
passes the server's answer to a session's own request, byte for byte, if it is the first call of
Finalize on that session number. Of all other responses to sessions under the references of honest
keys it passes the first `m`. This also holds after a compromise: then at `m = 0` only the key leaks.
Keys, requests and sessions under the adversary's keys are not restricted. A dropped response
reaches no party. The channel itself, and authentication after Finalize, are not modelled.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q Leak α : Type} {R : Q → Type} {M : Model Q R} {free : Q → Prop}

/-- What the filter notes: references, sessions (reference, tag, request), the servers' answers,
the sessions that got a response, and the number of other responses delivered. -/
structure Wire where
  keys : List (Option Bytes) := []
  held : List (Option Bytes) := []
  sessions : List (Option (Bytes × Bytes × Bytes)) := []
  answers : List (Triple × Bytes) := []
  done : List ℕ := []
  altered : ℕ := 0

/-- The session is under an honest key, and this is not a first delivery of its server's answer. -/
def Wire.alters (c : Wire) (j : ℕ) (resp : Bytes) : Bool :=
  c.sessions[j]?.join.any fun e => (c.keys.idxOf? (some e.1)).any fun i =>
    j ∈ c.done ∨ ((i, e.2), resp) ∉ c.answers

def Wire.note (c : Wire) : ∀ q : Call free, q.Ans R Leak → Wire
  | .key _, r => { c with keys := c.keys ++ [r.2.map Prod.snd] }
  | .eval i t req, r => { c with answers := r.2.toList.map ((i, t, req), ·) ++ c.answers }
  | .cli (.load _), r => { c with held := c.held ++ [r.2] }
  | .cli (.start k t _), r =>
    { c with sessions := c.sessions ++ [c.held[k]?.join.bind fun ref => r.2.map (ref, t, ·)] }
  | .cli (.finish j resp), _ => { c with done := j :: c.done, altered := c.altered + (c.alters j resp).toNat }
  | _, _ => c

def Wire.step (m : ℕ) (q : Call free) (c : Wire) : Env M free Leak (q.Ans R Leak × Wire) :=
  match q with
  | .cli (.finish j resp) => if c.alters j resp ∧ m ≤ c.altered then pure (([], none), c) else
    (fun r => (r, c.note (.cli (.finish j resp)) r)) <$> call (RG := Call.Ans R Leak) (.cli (.finish j resp))
  | q => (fun r => (r, c.note q r)) <$> call (RG := Call.Ans R Leak) q

def sealed (m : ℕ) (Z : Env M free Leak α) : Env M free Leak α := Prod.fst <$> wrap (Wire.step m) Z {}

variable {Z : Suite} [Nonempty (Fin Z.P.m)] {free : Bytes → Prop}
  (real : ℕ∞ → Env Rom free Leak Bool → ℝ≥0∞) (S : Scheme Bytes (Bridge.RB Bytes Block) Leak)
  (X : Simulator Rom World.strings Leak) (C : Z.Setup)
  (red : (lim : ℕ∞) → (u qH m : ℕ) → Env Rom free Leak Bool → Z.OmuAdv) (k : Numbers)

/-- `Simulates` (the plain functionality) with `m` in place of the number of responses. Batches need
`m = 0`. -/
def SimulatesSealed : Prop :=
  ∀ m lim E n g T, m = 0 ∨ S.nOut = 1 → Within E Call.srvCalls Call.cliCalls n → Calls E Call.wHash g →
    0 < n.key → ucWork n g m ≤ T →
    let F := red lim n.key (n.hash + g) m (sealed m E)
    gap (real lim (sealed m E)) (ideal S X false lim (sealed m E) true) ≤ bound C k F n T ∧
      Uses C F T (n.eval + n.finish) ((n.hash + g) * (2 * m + 1) + n.finish * S.nOut)

end Sylvanite.Final.Uc
