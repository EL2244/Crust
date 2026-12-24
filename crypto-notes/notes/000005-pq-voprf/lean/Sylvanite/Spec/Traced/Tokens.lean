import Sylvanite.TCB.Traces.Tokens
/-!
The public views of the token layer (code/tokens) with the library's SHAKE256: shown and stored tokens, plans,
origins, claims, client states, actions, events and steps. Secret: MAC keys, the origin's secret, and a client's
nonces and authenticators until it shows them (digests of challenges follow from the public settings). No claim is
made for the keys of the hash tables.
-/
open sylvanite_tokens sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Tokens
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
abbrev Bytes := alloc.vec.Vec U8
abbrev Shown := U16 × Array U8 32#usize × Bytes
def credential (c : auth.Credential) : Shown := (c.token.kind, c.token.key_id, c.extensions)
abbrev Kept := Shown × U64
def stored (c : record.Held) : Kept := ((c.token.kind, c.token.key_id, c.extensions), c.ends)
/-- A plan without the digest of its challenge. -/
def plan (p : machine.Plan) : machine.Plan :=
  ⟨p.op, p.now, p.cell, p.till, p.key, p.url, Array.repeat 32#usize 0#u8, p.extensions⟩
def origin (o : origin.Origin) := (o.kind, o.issuer, o.origin_info, o.keys, o.extensions, o.period)
def claim (c : origin.Claim) := (c.key, c.info, lenV c.input, c.expires)
def ending (e : machine.End) : machine.End ⊕ Kept := match e with
  | .Show x => .inr (stored x)
  | e => .inl e
/-- The client's state without nonces, authenticators, digests and unsent requests. -/
def state (a : machine.At) : machine.At ⊕ machine.At × List ℕ × List (Option Kept) × Option (machine.End ⊕ Kept) := match a with
  | .TakeSwap x => .inr (.Idle, [], [some (stored x)], none)
  | .Blind p e ns rs => .inr (.Nonces (plan p) e, lenV ns :: lens rs, [], none)
  | .Post p e ns => .inr (.KeySwap (plan p) e, [lenV ns], [], none)
  | .Finalize p e ns ys rs i => .inr (.Blind (plan p) e (.new _) rs, [lenV ns, lenV ys, i.val], [], none)
  | .AddRead p g => .inr (.AddRead (plan p) (.new _), [], mapV (some <| stored ·) g, none)
  | .AddSwap p g => .inr (.AddSwap (plan p) (.new _), [], mapV (some <| stored ·) g, none)
  | .DueRead p => .inl (.DueRead (plan p))
  | .List p o n => .inl (.List (plan p) o n)
  | .DueSwap p => .inl (.DueSwap (plan p))
  | .TakeRead p => .inl (.TakeRead (plan p))
  | .KeyRead p e => .inl (.KeyRead (plan p) e)
  | .KeyCheck p e o => .inl (.KeyCheck (plan p) e o)
  | .KeyOld p e o => .inl (.KeyOld (plan p) e o)
  | .KeyGet p e o => .inl (.KeyGet (plan p) e o)
  | .KeyNew p e o k => .inl (.KeyNew (plan p) e o k)
  | .KeySeal p e o k => .inl (.KeySeal (plan p) e o k)
  | .KeySwap p e => .inl (.KeySwap (plan p) e)
  | .BeginRead p e n => .inl (.BeginRead (plan p) e n)
  | .BeginSwap p e n => .inl (.BeginSwap (plan p) e n)
  | .Nonces p e => .inl (.Nonces (plan p) e)
  | .RefundRead t x n => .inr (.ForgetRead, [t.val, n.val], [], some (ending x))
  | .RefundSwap t x n => .inr (.ForgetSwap, [t.val, n.val], [], some (ending x))
  | a => .inl a
/-- An action without the contents of records, requests, inputs and the token that is shown. -/
def action (a : machine.Action) : machine.Action ⊕ List ℕ × Option Bytes := match a with
  | .Swap r x y => .inr ([0, r.val, lenV x, lenV y], none)
  | .Post u f b n => .inr ([1, f.val, lenV b, n.val], some u)
  | .Seal m => .inr ([2, lenV m], none)
  | .Check m t => .inr ([3, lenV m, lenV t], none)
  | .Blind xs i => .inr (4 :: lens xs, some i)
  | .Header h => .inr ([5, lenV h], none)
  | a => .inl a
def event (e : machine.Event) : machine.Event ⊕ List ℕ := match e with
  | .Bytes b => .inr [0, lenV b]
  | .Outputs o => .inr [1, lenV o]
  | e => .inl e
def next (r : (machine.At × machine.Action) × machine.Memory) := (state r.1.1, action r.1.2, r.2)

end Sylvanite.Leak.Tokens
