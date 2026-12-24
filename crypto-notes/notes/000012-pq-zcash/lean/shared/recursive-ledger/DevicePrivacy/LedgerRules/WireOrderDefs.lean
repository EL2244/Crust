import DevicePrivacy.LedgerRules.PlainRunWords
import LedgerRules.WireOrder
import LedgerRules.AlignedFirstClause
import LedgerRules.PackProfiles
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The wire-order core with parts against the device, on all runs. -/
namespace DevicePrivacy.LedgerRules.Criterion.UnseenMerges
open LedgerRules.ChainCircuits
/-- the recursive design's node model -/
def designPS (P : Par) (two : Bool) (K : Nat) (cap : Option Nat) : Design := fun W _ o => prof o (designS P two K W o) cap
def designT (P : Par) (two : Bool) (K : Nat) : Design := fun W _ o =>
  { designQ P two K W o with
    docPack := fun k => .cons (dPackS o P k.1) (dParts k.2), docBlk := fun b => .bag (List.map (dPackS o P) b)
    mkBlk := fun _ ks => Doc.sortOn o.lt (dPackS o P) (ks.map (·.1)) }
theorem designT_eq (P two K) : designPS P two K none = designT P two K := by
  funext W _ o
  simp only [designPS, prof, designS, coreS, coreAt, Option.map_map]; rfl
variable (lt : Term → Term → Bool) (P : Par)
abbrev pS (k : Pack Term) : Doc Term := dPackS (symOps lt) P k
def bS (b : Blk Term) : Doc Term := .bag (b.map (pS lt P))
/-- what is written, in the games' core and in the wire-order core -/
inductive TI : Doc Term → Doc Term → Prop
  | same {d} : (∀ r, d ≠ .cons (.n 3) r ∧ d ≠ .cons (.n 4) r) → TI d d
  | forge (t b s) : TI (.tup 3 [t, dBlk b, s]) (.tup 3 [t, bS lt P b, s])
  | offer (k x s) : TI (.tup 4 [.cons (dPack k) x, s]) (.tup 4 [.cons (pS lt P k) x, s])
/-- what is shown; i: the input of the move in the games' core -/
inductive TE (i : Doc Term) : Ev → Doc Term → Doc Term → Prop
  | same {e d} : (match e with | .send .. | .block .. | .offer .. => False | _ => True) → TE i e d d
  | unseen {v to} : TE i (.send v to) .nil .nil
  | none {v to} (r) : TE i (.send v to) (.cons r (.n 0)) (.cons r (.n 0))
  | send {v to} (r a b k x s) : TE i (.send v to) (.cons r (.list [.n a, .w b, .cons (dPack k) x, s])) (.cons r (.list [.n a, .w b, .cons (pS lt P k) x, s]))
  | no {a t e vs fs} : TE i (.block a t e vs fs true false) (.n 0) (.n 0)
  | mine {a t e vs fs} (u r b s) : TE i (.block a t e vs fs true true) (.list [.n u, r, dBlk b, .set s]) (.list [.n u, r, bS lt P b, .set s])
  | forgeNo {a t e vs fs} (u b st) : i = .tup 3 [u, dBlk b, st] → TE i (.block a t e vs fs false false) (.list [u, dBlk b]) (.list [u, bS lt P b])
  | forge {a t e vs fs} (u r b s st) : i = .tup 3 [u, dBlk b, st] →
      TE i (.block a t e vs fs false true) (.list [u, r, dBlk b, s]) (.list [u, r, bS lt P b, s])
  | offer {v l} (r k x) : TE i (.offer v l) (.cons r (.cons (dPack k) x)) (.cons r (.cons (pS lt P k) x))
variable {P} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
abbrev SP (P two R accts roles) := Play (designT P two R) accts roles
structure Pair (u : KP P two R accts roles) (p : SP P two R accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  len : p.ms.length = u.ms.length ∧ p.w.view.length = u.ms.length
  inp : ∀ (k : Nat) a b, u.ms[k]? = some a → p.ms[k]? = some b → TI u.lt P a.input b.input
  ent : ∀ (k : Nat) e d, u.x[k]? = some e → p.w.view.reverse[k]? = some d → TE u.lt P (Criterion.inp u k) e (Criterion.ent u k) d
  adm : ∀ m, m.formed (symEnv accts roles p.lt) p.w = true → ∃ n, TI u.lt P n.input m.input ∧ n.formed (symEnv accts roles u.lt) u.w = true ∧
    (step (symEnv accts roles u.lt) u.w n).isSome = (step (symEnv accts roles p.lt) p.w m).isSome
  tx : ∀ v, txD p v = txD u v
variable (P two R) in
def Sim : Prop := ∀ accts roles, (∀ p : SP P two R accts roles, ∃ u, Pair u p) ∧ ∀ u : KP P two R accts roles, ∃ p, Pair u p
end DevicePrivacy.LedgerRules.Criterion.UnseenMerges
