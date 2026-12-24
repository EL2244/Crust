import LedgerRules.OrderTransport
import LedgerRules.Wallet
/-! Literal voids, terms: the key 0 and its public name adv 0 change places where a payment key is hashed. -/
namespace LedgerRules.LiteralVoids
open LedgerRules.ChainCircuits
def sg (x : Term) : Term := if x = .num 0 then .adv 0 else if x = .adv 0 then .num 0 else x
def sr (r x : Term) : Term := if r = .num 0 then x else sg x
def isN : Term → Bool | .num _ => true | _ => false
/-- on a reversed list: every third word -/
def third : List Term → List Term | a :: b :: k :: r => a :: b :: sg k :: third r | l => l
def tau (t : Nat) (l : List Term) : List Term :=
  if t = DomainTagNumber.k then match l with | [r, x] => [r, sr r x] | l => l
  else if t = DomainTagNumber.dig then match l with
    | a :: b :: c :: d :: m :: g :: e :: h :: n :: r => if isN d then l else a :: b :: c :: d :: m :: sg g :: e :: h :: n :: (third r.reverse).reverse | l => l
  else l
/-- the key of address j of the idle party, and its name -/
def zk (P : Par) (s : Acct) (j : Nat) : Term := (pak symOps box (.seed s.1) j).pk symOps P
def nm (s : Acct) (j : Nat) : Term := if j = s.2 then .adv 0 else .coin 2 (j + 1)
end LedgerRules.LiteralVoids
