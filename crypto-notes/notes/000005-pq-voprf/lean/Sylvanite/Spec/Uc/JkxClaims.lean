import Sylvanite.Spec.Uc.JkxSim
import Sylvanite.Spec.Uc.Claims
/-! The form of the theorem that one key, one tag and one input length realise Fig. 3 of JKX18. -/
open ENNReal
namespace Sylvanite.Final.Uc.Jkx
open Model
variable {Q Leak α : Type} {R : Q → Type} {free : Q → Prop} {len : ℕ}

def Call.wFree : Call free len → ℕ | .hash .. => 1 | _ => 0
def Call.wInit : Call free len → ℕ | .party .init => 1 | _ => 0
def Call.wOffline : Call free len → ℕ | .party (.offline _) => 1 | _ => 0
def Call.wKey : Call free len → ℕ | .adv (.key ..) => 1 | _ => 0
def Call.wReq : Call free len → ℕ | .adv (.req ..) => 1 | _ => 0
def Call.wResp : Call free len → ℕ | .adv (.resp ..) => 1 | _ => 0

/-- Hash calls, hashes of other protocols, offline evaluations, and deliveries of keys, requests
and responses. -/
structure Tally where
  (hash free offline key req resp : ℕ)

structure Bounded {M : Model Q R} (Z : Env M free len Leak α) (n : Tally) : Prop where
  hash : Model.Hashes Z n.hash
  free : Calls Z Call.wFree n.free
  init : Calls Z Call.wInit 1
  offline : Calls Z Call.wOffline n.offline
  key : Calls Z Call.wKey n.key
  req : Calls Z Call.wReq n.req
  resp : Calls Z Call.wResp n.resp

/-- The calls that the protocol then makes. -/
def Tally.count (n : Tally) : Count :=
  { hash := n.hash, key := 1, upkeep := 0, eval := n.req, value := n.offline, check := 0, session := 0
    close := 0, load := n.key, start := n.key, finish := n.resp }

/-- The hash calls of the environment and of the parties. -/
def Tally.calls (n : Tally) : ℕ :=
  n.hash + n.free + 2 ^ 43 + 2 ^ 9 * n.offline + 2 ^ 39 * n.key + 2 ^ 23 * n.req + 2 ^ 5 * n.resp

/-- The environment said `b` and the server did not fail. -/
def side (b : Bool) (o : Bool × Bool) : Bool := o.1 == b && !o.2

variable {Z : Suite} [Nonempty (Fin Z.P.m)] {free : Bytes → Prop}
  (real : ℕ∞ → Uc.Env Rom free Leak Bool → ℝ≥0∞) (S : Scheme Bytes (Bridge.RB Bytes Block) Leak)
  (X : Uc.Simulator Rom World.strings Leak) (C : Z.Setup)
  (red : (lim : ℕ∞) → (u qH m : ℕ) → Uc.Env Rom free Leak Bool → Z.OmuAdv) (k : Numbers)

/-- The protocol realises Fig. 3 with SndrComplete by the adversary after compromise, and, if the
leakage of offline evaluations is `shown`, with notice of them. Clients have no limit on errors.
`ok` says which tags and inputs the protocol admits; `live` bounds the probability that the server fails. -/
def Fig3 (ok : Bytes → List Bytes → Prop) (live : ℕ → ℝ≥0∞) : Prop :=
  ∀ (shown : Bool) tag len (E : Env Rom free len Leak Bool) n T, (∀ x : Input len, ok tag [x.1]) →
    Bounded E n → ucWork n.count n.free n.resp ≤ T →
    let F := fun b => red ⊤ 1 (n.hash + n.free) n.resp (side b <$> under S.reqId tag shown E)
    gap (real ⊤ (Prod.fst <$> under S.reqId tag shown E))
      (ideal ⟨true, shown⟩ (.own 0, tag) (simulator S X false ⊤ tag len) E true) ≤
      (⨆ b, bound C k (F b) n.count T) + live n.calls ∧
    ∀ b, Uses C (F b) T (n.req + n.resp) ((n.hash + n.free) * (2 * n.resp + 1) + n.resp)

end Sylvanite.Final.Uc.Jkx
