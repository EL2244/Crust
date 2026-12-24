import LedgerRules.Wallet
/-! Default host policy (no memory needed; last is a cache or is read from the pool). -/
namespace LedgerRules.ChainCircuits
variable (P : Par) (Hs : Hist)
/-- a wallet starts only if a fresh form lives a block at least -/
def walletOk : Bool := P.D + P.lag + Hs.early < P.E
/-- the anchor of a form released at chain length n: f(tip), but kept in index x while a released form of index x lives.
    If a reorg files an input above that anchor, the wallet waits for exp x (no loss). -/
def anchorFor (n : Nat) : Option Nat → Nat
  | some x => if n ≤ Hs.exp x then min (P.ancAt n) ((x + 1) * P.E + P.lag) else P.ancAt n
  | none => P.ancAt n
/-- A first form leaves only on the anchor of the moment: V is proved again while a press or a delegate is awaited. -/
def release (n a : Nat) : Bool := a == P.ancAt n
/-- n: chain length; last: anchor of the last form and whether it is still on the chain (a cache). A lost anchor does not change the index early -/
def next (n : Nat) (last : Option (Nat × Bool)) (bump : Bool) : Next := match last with
  | some (a, on) => if on && n ≤ Hs.exp (P.x a) then (if bump then .proveAt a else .resend) else .proveAt (anchorFor P Hs n (P.x a))
  | none => .proveAt (P.ancAt n)
/-- With a signed last index x1 (win = 2): a first form leaves at an index below x1; later forms up to x0 + 1, x0 the index
    of the first (in the plan file); then a new plan. -/
def mayProve (x1 x : Nat) : Option Nat → Bool | none => x < x1 | some x0 => x ≤ x0 + 1
/-- A press lives to exp x1, whoever proves it: until then a new plan for the same payment spends one of its inputs (or its lane id). -/
def replan [BEq α] (n x1 : Nat) (old new : List α) : Bool := Hs.exp x1 < n || old.any new.contains
/-- Clock in seconds. A tip older than 30 minutes is refused. -/
def tipFresh (now tipTime : Nat) : Bool := now ≤ tipTime + 1800
/-- no release or new proof without the user, unless the tip is fresh and the plan file names a try within 40 blocks of it -/
def unattended (now tipTime n : Nat) (tried : Option Nat) : Bool := tipFresh now tipTime && tried.any (n ≤ · + 40)
end LedgerRules.ChainCircuits
