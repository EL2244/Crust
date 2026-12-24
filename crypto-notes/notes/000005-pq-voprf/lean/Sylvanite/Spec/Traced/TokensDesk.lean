import Sylvanite.TCB.Traces.TokensDesk
/-! The public view of the client object of desk.rs. -/
open sylvanite_tokens Aeneas.Std
namespace Sylvanite.Leak.Plain.Tokens
open Sylvanite.Leak.Tokens

/-- The action that waits, without the contents of records, requests, inputs and the token that is shown. -/
def waits (a : machine.Action) : machine.Action × List ℕ := match a with
  | .Swap r x y => (.Swap r (.new _) (.new _), [lenV x, lenV y])
  | .Post u f b n => (.Post u f (.new _) n, [lenV b])
  | .Seal m => (.Seal (.new _), [lenV m])
  | .Check m t => (.Check (.new _) (.new _), [lenV m, lenV t])
  | .Blind xs i => (.Blind (.new _) i, lens xs)
  | .Header h => (.Header (.new _), [lenV h])
  | a => (a, [])
def desk (d : desk.Desk Key State) := (client d.client, d.site, d.clerk, waits d.todo)
/-- A step for the caller without the contents of swapped records, requests and the token that is shown. -/
def io (a : desk.Io) : desk.Io ⊕ List ℕ × Option Bytes := match a with
  | .Swap r t x y => .inr ([0, t.val, lenV x, lenV y], some r)
  | .Post u f b n t => .inr ([1, f.val, lenV b, n.val, t.val], some u)
  | .Header h => .inr ([2, lenV h], none)
  | a => .inl a
def turn (r : desk.Io × desk.Desk Key State) := (io r.1, desk r.2)

end Sylvanite.Leak.Plain.Tokens
