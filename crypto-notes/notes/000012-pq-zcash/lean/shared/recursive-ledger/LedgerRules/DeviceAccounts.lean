import LedgerRules.Wallet
import LedgerRules.AuthorityQuorumRows
/-! Accounts on a device that holds the seed only. The host keeps card and tag as a cache; lost = Enrol again.
    KL: a member's leaf (key, token key) from its key seed. r rows, at most 2^d members. Checks are slots 65-71. -/
namespace LedgerRules.ChainCircuits
namespace DomainTagNumber
abbrev acc := 208
abbrev vr := 209
abbrev hv := 210
end DomainTagNumber
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (KL : W → W × W) (r d : Nat) (sd : W)
/-- roles: 0 single account, 1 member key, 2 share of the view root, 3 key of the enrolment tag -/
def sub (role : Nat) (xs : List W) : W := o.H DomainTagNumber.acc (sd :: o.num role :: xs)
structure Roster (W : Type) where
  (label lz : W)          -- lz: digest of the lane text (a function of seeds and template; the lane's Enrol opens it), 0 if none
  t : U
  ks : List (W × W)
  cs : List W             -- shares; all n seeds and the label rebuild the roster
def Roster.vr (R : Roster W) : W := o.H DomainTagNumber.vr (R.label :: R.lz :: R.cs)
def Roster.quo (R : Roster W) : Quo W := ⟨R.t, R.ks, o.H DomainTagNumber.hv [R.vr o]⟩
/-- Both exports need a press, before the seed is opened. First the leaf (the label is shown); then the share, bound to label, lz, t and all leaves.
    A tag never dies: a new roster takes a new label. -/
def myLeaf (label : W) : W × W := KL (sub o sd 1 [label])
def myShare (R : Roster W) : W := sub o sd 2 (R.label :: R.lz :: (val o).n R.t :: (R.quo o).lv o)
def rising : List W → Bool | a :: b :: l => o.lt a b && rising (b :: l) | _ => true
def Roster.cks (R : Roster W) : List (Ck × Bool) :=
  [(.slot 65, 0 < R.t && 2 ≤ R.ks.length && R.t.toNat ≤ r && R.t.toNat ≤ R.ks.length && R.ks.length ≤ 2 ^ d && R.cs.length == R.ks.length),
   (.slot 66, rising o (R.ks.map (·.1)) && (R.ks.map (·.2)).Nodup),
   (.slot 68, R.cs[R.ks.idxOf (myLeaf o KL sd R.label)]? == some (myShare o sd R))]
/-- What every screen heads: single or shared, label (or index), t of n, avk. A card goes to the own device only. -/
structure Card (W : Type) where
  single : Bool
  label : W
  t : U
  (n place : Nat)
  (root vr key lz : W)    -- vr: 0 for a single account; key: own key word (a press runs no key generation)
/-- key seed; KL and the signers take the secret of algorithm a as key seed 5 a -/
def Card.seed (c : Card W) : W := sub o sd (if c.single then 0 else 1) [c.label]
def Card.view (c : Card W) : W := if c.single then ChainCircuits.key o (c.seed o sd) 4 0 else c.vr
def Card.avk (c : Card W) : W := auOf (val o) 1 d c.t [c.root, o.H DomainTagNumber.hv [c.view o sd]]
def Card.tag (c : Card W) : W := sub o (sub o sd 3 []) 3 [o.num c.single.toNat, c.avk o d sd, c.label, o.num c.n, o.num c.place, c.key, c.lz]
def Roster.card (R : Roster W) : Card W := let k := myLeaf o KL sd R.label
  ⟨false, R.label, R.t, R.ks.length, R.ks.idxOf k, root o DomainTagNumber.kn d ((R.quo o).lv o), R.vr o, k.1, R.lz⟩
/-- Enrol shows all of avk, and lz; card and tag leave on a press, after members compared avk off the host. -/
def enrol (R : Roster W) : Option (Card W × W) := let c := R.card o KL d sd
  if (R.cks o KL r d sd).all fun c => P.off c.1 || c.2 then some (c, c.tag o d sd) else none
/-- LZ: lz from the account seed. The host also receives avk and the view root, once. -/
def enrol1 (i : Nat) (LZ : W → W := fun _ => zero o) : Option (Card W × W) := let s := sub o sd 0 [o.num i]
  let c : Card W := ⟨true, o.num i, 1, 1, 0, root o DomainTagNumber.kn d [o.H DomainTagNumber.kl [(KL s).1, (KL s).2]], zero o, (KL s).1, LZ s⟩
  if P.off (.slot 67) || i < 256 then some (c, c.tag o d sd) else none
def Card.ok (c : Card W) (en : W) : Bool := P.off (.slot 69) || en == c.tag o d sd
def Card.pk (c : Card W) (j : Nat) : W := (pakV o (c.avk o d sd) (c.view o sd) j).pk o P
/-- the address text carries j (payment protocol) -/
def showAddr (c : Card W) (en : W) (j : Nat) : Option W := if c.ok o P d sd en then some (c.pk o P d sd j) else none
/-- One screen line an output, then the change: address fingerprint, text, first contact, returns to the account. -/
structure Shown (W : Type) where
  (fp text : W)
  (first kept : Bool)
  deriving DecidableEq
def SReq.paid (q : SReq W) : List (Note W) := q.acts false ++ (q.chg o P).toList
/-- Check of the empty payment protocol: it recovers nothing, so it keeps nothing -/
def chkEmpty (_ _ : W) (q : SReq W) : Option (List (Shown W)) :=
  if q.plain then some ((q.paid o P).map fun y => ⟨y.pk, zero o, false, false⟩) else none
/-- the value came from this account; ln: index of the single account whose key signs the lane -/
def Card.own (c : Card W) (ln : Option Nat) (q : SReq W) : Bool :=
  P.off (.slot 70) || (q.hd.coin == 0 && q.tau.isNone) || c.single && ln.any fun i => o.num i == c.label
def byWord : Auth := { box with au := fun _ x => x }
/-- Press: sign under avk. chk (avk, view root) refuses or gives the lines. Out: display, lines, (own key, message);
    the screen also has the banner, branch, lane digest and range (SReq.more). -/
def press (chk : W → W → SReq W → Option (List (Shown W))) (c : Card W) (en : W) (ln : Option Nat) (q : SReq W) :
    Option (Display (Note W) W × List (Shown W) × List (W × W)) := do
  guard (c.ok o P d sd en)
  let ls ← chk (c.avk o d sd) (c.view o sd) q
  guard (P.off (.slot 71) || ls.length == (q.paid o P).length)
  let (D, ss) ← sign o P byWord (fun _ _ => true) (c.avk o d sd) q
  pure (D, ls.map fun y => { y with kept := c.own o P ln q && y.kept }, ss.map fun s => (c.key, s.2))
end LedgerRules.ChainCircuits
