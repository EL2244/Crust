import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Quantum.Proof.Attackers.Code
import Gyre.Async.Statement.Circuit.Signing
open Gyre.Async.Circuit Common Quantum
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async.Circuit Classical Common
variable {G A α β γ : Type} {RG : G → Type} {RA : A → Type}
attribute [local irreducible] prepare keygen Circuit.accepts
set_option maxRecDepth 8000
local notation "any" => fun _ => True

def halting (hash : Bytes → Prog G RG Common.Out) (b : Bool) (y : Bytes) : Prog G RG Common.Out := if b then pure 0 else hash y
def passC (hash : Bytes → Prog G RG Common.Out) (b : Bool) : (x : Call) → Prog G RG x.Reply
  | .hash y => halting hash b y
  | .step _ | .message .. => pure []
abbrev hashP : Bytes → Prog Bytes (fun _ => Common.Out) Common.Out := call
abbrev hashC (y : Bytes) : Prog Call Call.Reply Common.Out := call (Call.hash y)
abbrev isC : Call → Bool := (· matches .hash _)
abbrev In := Circuit.Seed × Arith.Mat × Vec 6 Fq × List (List Fq)
def curry (q : In → Coin.Prog Call Call.Reply Forgery) : Arith.Attacker := fun rho A t ws => q (rho, A, t, ws)
theorem route_call (pass : (x : A) → Prog G RG (RA x)) (x : A) : route pass (call x) = pass x := by
  change Prod.fst <$> (((·, ()) <$> pass x) >>= fun r => pure (r.1, r.2)) = _
  simp
theorem pays_halting {hash : Bytes → Prog G RG Common.Out} (hh : ∀ y, Bills (hash y) 1 any) (b y) : Bills (halting hash b y) 1 any := by
  cases b; exacts [hh y, trivial]
variable {hash : Bytes → Prog G RG Common.Out}
theorem route_halting {pass : Bool → (x : Call) → Prog G RG x.Reply} (e : ∀ b y, pass b (.hash y) = halting hash b y)
    (b₁ b₂ y) : Law.Plain isC (halting hashC b₁ y) 1 ∧ route (pass b₂) (halting hashC b₁ y) = halting hash (b₁ || b₂) y := by
  cases b₁
  · exact ⟨⟨rfl, one_pos, fun _ => trivial⟩, (route_call _ _).trans (e _ _)⟩
  · exact ⟨trivial, rfl⟩
end Gyre.Async.Quantum
