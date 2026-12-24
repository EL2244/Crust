import LedgerRules.LeakFn
/-! Terms for names of L0: keys, class word, blind, seal, pad, fee word, tag and plan word. -/
namespace LedgerRules.AllowedLeakage.SymbolicName
abbrev T := Term
def H (g : Nat) (xs : List T) : T := .h g (.ofList xs)
def ak : Option Acct → T | some (p, j) => H 1 [.seed p, .num j] | none => .adv 0
def nk : Option Acct → T | some (p, j) => H 2 [.seed p, .num j] | none => .adv 1
def pk (k : Option Acct) : T := H 3 [ak k, nk k]
def pkn (n : Note) : T := if n.key.isNone then H 3 [.adv (2 * n.hk), .adv 1] else pk n.key
def clW (n : Note) : T := .coin 1 n.cls
def rcm (n : Note) : T := .coin 2 n.grp
/-- seal, pad and fee word: one word each of an opening (value, key, class word, blind) -/
def cm (n : Note) : T := H 4 [.num n.v, pkn n, clW n, rcm n]
def pad (n : Note) : T := H 5 [.num n.v, pkn n, clW n, rcm n]
def feW (p : Plan) : T := H 6 [.num p.cap, pkn p.chg, clW p.chg, rcm p.chg]
/-- a tag: one word of key, class and epoch -/
def nf (n : Note) (e : Nat) : T := H 7 [nk n.key, clW n, .num e]
/-- a plan word: an atom for the plan and the action -/
def pw (a : Act) : T := .coin 3 (64 * a.r + a.i)
end LedgerRules.AllowedLeakage.SymbolicName
