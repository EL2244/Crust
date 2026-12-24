import Refine.RimeWider.Statement.Measured
/-! # Heads of messages, (V2) and (V8)

The calls that a host makes put a head before each message of a session but the request of Commit, test it, and run the steps of Statement/Session and
Statement/Coordinator on what follows it. -/
noncomputable section
namespace Refine.RimeWider
open Classical Common
open Rust (le)
open Fips204 (part)
variable (φ : Fns)

/-- The value x is the coordinator's name for the session or ssid, and it stands whole. -/
def head (step j : ℕ) (x : Bytes) : Bytes := le 1 step ++ le 2 j ++ x
/-- The step ran, or the state comes back for the reason w. -/
inductive Heard (τ : Type) | done (t : τ) | back (w : Why)
/-- (V8) -/
def taken {τ : Type} (fits : Prop) (h b : Bytes) (step : Bytes → Except Why τ) : Except Why (Heard τ) :=
  if fits ∧ h <+: b then .done <$> step (b.drop h.length) else pure (.back .refused)

namespace Signer
variable (a : Signer)
/-- The state keeps the coordinator's name. -/
def onCommit (b fresh : Bytes) : Except Why ((Committed × Bytes) × Bytes) := do
  need (b.length = 32) .malformed
  need (b.take 16 = (a.g.gid φ).take 16) .refused
  let z ← a.commit φ fresh
  pure ((z.1, b.drop 16), head 1 a.i (b.drop 16) ++ z.2)
/-- A request of Reveal has room for T digests and names a set that holds the party, and cm is the digest at its place. -/
def Lists (cm b : Bytes) : Prop := let S := setOf (num b 19 8); let m := (members S).idxOf a.i
  27 + 64 * a.g.ρ.T ≤ b.length ∧ a.i ∈ S ∧ m < a.g.ρ.T ∧ part b (27 + 64 * m) 64 = cm
/-- The argument reveal is the step of Reveal for the party's kind of Load. -/
def onReveal (reveal : Bytes → Except Why (Revealed × Bytes)) (c : Committed × Bytes) (b : Bytes) :
    Except Why (Heard (Revealed × Bytes)) :=
  taken (a.Owns φ c.1.owner ∧ a.Lists c.1.cm b) (head 2 0 c.2) b fun x => do let z ← reveal x; pure (z.1, head 2 a.i z.1.ssid ++ z.2)
/-- The state keeps ssid. -/
def onFlag (flag : Bytes → Except Why (Flagged × Bytes)) (r : Revealed) (b : Bytes) :
    Except Why (Heard ((Flagged × Bytes) × Bytes)) :=
  taken (a.Owns φ r.c.owner) (head 3 0 r.ssid) b fun x => do let z ← flag x; pure ((z.1, r.ssid), head 3 a.i r.ssid ++ z.2)
def onRespond (serves : Parties → Prop) (f : Flagged × Bytes) (b : Bytes) : Except Why (Heard Bytes) :=
  taken (a.Owns φ f.1.owner) (head 4 0 f.2) b fun x => do
    need (serves f.1.S) .refused; pure (head 4 a.i f.2 ++ (← a.respond φ f.1 x))
end Signer

/-- (V2), the tests with which each reply begins. -/
def Run.tests (u : Run) (b : Bytes) : Except Why Unit := do
  let ρ := u.d.ρ; let r := u.round; let w := { u with replies := u.replies ++ [b] }
  need (b.length = ρ.entryAt φ r (ρ.N + 1)) .malformed
  need (w.body φ r u.i = u.mine) .coordinator
  blame ρ.parties fun j => u.d.Verifies φ (u.under φ) r j (w.body φ r j) (part b (ρ.entryAt φ r j + ρ.bodyLen φ r j) 4627)
/-- A reply that fails (V2) names nobody. -/
def Run.onReply (u : Run) (b : Bytes) : Except Why (Heard Next) :=
  match u.tests φ b with
  | .error w => pure (.back (if w = .malformed then w else .nobody))
  | .ok _ => .done <$> u.reply φ b

/-- The values without their heads. A value under another head names nobody, and one that ends with its head names its sender. -/
def bodiesOf (step : ℕ) (S : Parties) (x : Bytes) (v : List Bytes) : Except Why (List Bytes) := do
  need (∀ j ∈ members S, head step j x <+: valueOf S v j) .nobody
  blame (members S) fun j => (valueOf S v j).length ≠ 3 + x.length
  pure (v.map (·.drop (3 + x.length)))
/-- The coordinator's state, its name for the session, and from Reveal on ssid. -/
structure Front where (d : Desk) (nm ssid : Bytes)
namespace Front
def ask (g : Group) (nm : Bytes) : Bytes := (g.gid φ).take 16 ++ nm
def committed (g : Group) (S : Parties) (nm : Bytes) (v : List Bytes) : Except Why Front := do
  need (g.ρ.Quorum S ∧ v.length = g.ρ.T) .refused
  pure ⟨← Desk.committed φ g S (← bodiesOf 1 S nm v), nm, List.replicate 64 0⟩
variable (n : Front) (g : Group)
def reveal (ctx msg : Bytes) : Except Why (Bytes × Front) := do
  let z ← n.d.reveal φ g ctx msg; let d := z.2
  pure (head 2 0 n.nm ++ z.1, ⟨d, n.nm, φ.H "session" [d.gid, d.mu, le 8 (bitset d.S), d.digests, d.sum]⟩)
def revealed (v : List Bytes) : Except Why (Bytes × Front) := do
  n.d.ready φ g 2 v.length
  let z ← n.d.revealed φ g (← bodiesOf 2 n.d.S n.ssid v)
  pure (head 3 0 n.ssid ++ z.1, { n with d := z.2 })
def flagged (v : List Bytes) : Except Why (Option Bytes × Front) := do
  n.d.ready φ g 3 v.length
  let z ← n.d.flagged φ g (← bodiesOf 3 n.d.S n.ssid v)
  pure (z.1.map (head 4 0 n.ssid ++ ·), { n with d := z.2 })
def responded (v : List Bytes) : Except Why (Option Bytes × Front) := do
  n.d.ready φ g 4 v.length
  let z ← n.d.responded φ g (← bodiesOf 4 n.d.S n.ssid v)
  pure (z.1, { n with d := z.2 })
end Front
end Refine.RimeWider
