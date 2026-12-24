import LedgerRules.EntryPerCellMemo
import LedgerRules.Press
/-! The default memo: the one-entry-a-cell bytes under one table. Device entry points, pages, the host's ask and coins, the wallet from the seed, disclosure. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)
/-- Part of the branch table, in devices and readers: live versions of each branch; m: par and keys of mints; cap: single accounts a seed.
    Rows are only added; m is fixed; cap never falls in readers. -/
structure Tab (W : Type) where
  rows : List (U × List (Vs W × Bool))
  m : PS W
  cap : Nat
/-- the account first; one page an output, a text on its own page after the fingerprint's; last the fee note at the fee cap (cap, vbal and lane are the recursive design's screens) -/
inductive Page (W : Type) | acct (avk label : W) (t n : Nat) | own (v : U) (kept : Bool) | to (fp : W) (v : U) | text (t : List W)
  deriving DecidableEq
namespace DefaultFormat
open PS
variable (T' : Tab W)
def row (br : U) : List (Vs W × Bool) := (T'.rows.lookup br).getD []
def all : List (Vs W) := T'.rows.flatMap (·.2.map (·.1))
def ver (j : Nat) : Option (Vs W × Bool) := (row T' P.branch).find? (·.1.s.has j)
section device
variable (KL : W → W × W) (d : Nat) (sd : W)
def enrol (LZ : W → W) (i : Nat) : Option (Card W × W) := if P.off (.slot 103) || i < T'.cap then enrol1 o P KL d sd i LZ else none
def lim (c : Card W) : Bool := P.off (.slot 103) || !c.single || (List.range T'.cap).any (o.num · == c.label)
def shw (c : Card W) (en : W) (j : Nat) : Option (Adr W × W) := do
  guard (lim o P T' c)
  match ← ver P T' j with | (.inl X, _) => X.shw o P d sd c en j | (.inr X, _) => X.shw o P d sd c en j
def shwM (c : Card W) (en : W) (k : Nat) := (T'.m.shwM o P d sd c en k).filter fun _ => lim o P T' c
def page (ys : List (Payee W)) (x : Note W × Shown W) : Option (List (Page W)) :=
  if !x.2.first then some [.own x.1.v x.2.kept] else if x.2.fp = zero o then some [] else
    (ys.find? fun y => P.off (.slot 104) || o.H DomainTagNumber.stx y.text == x.2.text).map fun y => [.to x.2.fp x.1.v, .text y.text]
/-- Press; the pages replace the lines of the outputs -/
def press (R : Reads W) (ys : List (Payee W)) (c : Card W) (en : W) (ln : Option Nat) (own : Bool) (q : SReq W) (x : Option R.Sec) := do
  guard (lim o P T' c)
  let r ← pressL o P d sd R (chkB o P (row T') ys) c en ln own q x
  let ps ← (r.1.1.1.outs.zip r.1.1.2.1).mapM (page o P ys)
  pure (r, Page.acct (c.avk o d sd) c.label c.t.toNat c.n :: ps.flatten ++ r.1.1.1.chg.toList.map fun n : Note W => Page.own (n.v - UInt64.ofNat r.1.1.1.cap) (c.own o P ln q))
end device
/-- Bytes on the screen: a title, a body, form feed. Text: trailing zeros cut, 32..126 but \ as they are, else \hh. -/
def hex (b : Nat) : List Nat := [b / 16 % 16, b % 16].map fun x => if x < 10 then 48 + x else 87 + x
def esc (b : Nat) : List Nat := if P.off (.slot 105) || 32 ≤ b && b < 127 && b != 92 then [b] else 92 :: hex b
def le (k n : Nat) : List Nat := (List.range k).map (n / 256 ^ · % 256)
def body (un : W → Nat) : Page W → List Nat
  | .acct a l t n => 66 :: (le 32 (un a) ++ le 32 (un l) ++ le 8 t ++ le 8 n).flatMap hex
  | .own v k => (if k then 75 else 79) :: (le 8 v.toNat).flatMap hex
  | .to fp v => 65 :: (le 32 (un fp) ++ le 8 v.toNat).flatMap hex
  | .text t => 84 :: ((t.flatMap (le 32 <| un ·)).reverse.dropWhile (· == 0)).reverse.flatMap (esc P)
def draw (un : W → Nat) (ps : List (Page W)) : List Nat := ps.flatMap (body P un · ++ [12])
/-- The user: the A pages are, as a multiset, the (fingerprint, value) that she means, each fingerprint got off the host;
    no O page unless she means to fund the account shown (into) -/
def approves (means : List (W × U)) (into : Option W) (ps : List (Page W)) : Bool := (ps.filterMap fun | .to f v => some (f, v) | _ => none).isPerm means &&
  (ps.all (fun | .own _ k => k | _ => true) || ps.head?.any fun | .acct a .. => into == some a | _ => false)
/-- the host reads a string from outside: public, of a live version, payable -/
def getPub (l : List W) : Option (Vs W × Adr W) := (row T' P.branch).findSome? fun V =>
  ((match V.1 with | .inl X => (X.getA o l).filter fun a => X.ok a.ek.tail | .inr X => X.getA o l : Option (Adr W)).filter fun a =>
    P.off (.slot 106) || V.1.s.has a.j && a.pk != zero o).map (V.1, ·)
def self (V : Vs W) (au vr z : W) : Adr W := match V with | .inl X => X.self o P au vr z | .inr X => X.self o P au vr z
/-- The ask with own values os: their coins come from the ck of the ask with blank addresses in their place. -/
def ask (V : Vs W) (au vr : W) (x : Nat) (r : Ask W) (os : List U) : Option (Ask W) := do
  guard (P.off (.slot 106) || r.to.all fun y => V.s.has y.1.j)
  let tx := List.replicate V.s.t (zero o)
  let k ← V.s.req o P true au vr x { r with to := r.to ++ os.map fun v => (⟨0, zero o, []⟩, v, tx) }
  pure { r with to := r.to ++ os.zipIdx.map fun y => (self o P V au vr (o.H DomainTagNumber.sco [k.1, o.num y.2, zero o, zero o, zero o]), y.1, tx) }
def build (V : Vs W) (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (r : Ask W) (os : List U) : Option (Plan W × List (Payee W)) := do
  V.build o P Au low live au vr x (← ask o P V au vr x r os)
/-- new indices and mint words read a fresh word z and the tip's header word -/
def issue (V : Vs W) (ik z tip : W) : Nat := V.s.issue o ik (o.H DomainTagNumber.sco [V.s.key o ik 10 0, z, tip])
def mintD (vr z tip : W) : Nat := T'.m.un (o.H DomainTagNumber.sco [T'.m.key o (T'.m.key o vr 2 0) 10 0, z, tip]) % 2 ^ 96 + 2 ^ 96
variable (ch : List (Blk W)) (ms : List (Nat × Nat × W × U))
def found (au vr : W) : List (Got W) := foundD o P (all T') au vr ch ++ ms.filterMap (T'.m.minted o P au vr)
def credit (a : Arch W (Hs.S W)) (au vr : W) : List (Note W) :=
  (((found o P T' ch ms au vr).filter fun y => accept o P Hs a (pakV o au vr y.j) y.nt).map (·.nt)).eraseDups
/-- The wallet from the seed alone: all accounts below the cap, no gap rule. ks: every (KL, d) that a branch had. -/
def wallet (a : Arch W (Hs.S W)) (ks : List ((W → W × W) × Nat)) (sd : W) : List (Nat × Note W) :=
  List.eraseDups <| ks.flatMap fun k => (List.range T'.cap).flatMap fun i => (enrol o P T' k.1 k.2 sd (fun _ => zero o) i).toList.flatMap fun c =>
    (credit o P Hs T' ch ms a (c.1.avk o k.2 sd) (c.1.view o sd)).map (i, ·)
/-- the holder of ik alone: no list -/
def view (V : Vs W) (ik : W) (b : Body W) : List (Got W) := match V with
  | .inl X => X.incoming o P ik (fun _ u => some u) b | .inr X => X.incoming o P ik (fun _ u => some u) b
/-- Disclosure of entry k of a body, from ovk: r, pk, hr. The reader needs no key. -/
def ent (X : PS W) (b : Body W) (k : Nat) : Option (List W) := (X.parse o b.memo).bind (·.2[k]?)
def opens (X : PS W) (b : Body W) (k : Nat) (t : W × W × W) : Option (Got W) := (ent o X b k).bind (X.opn o P b.pairs t.1 · fun _ _ => some t.2)
def tell (X : PS W) (ovk : W) (b : Body W) (k : Nat) : Option (W × W × W) := do
  let e ← ent o X b k; pure (X.told o ovk ((← X.out o P ovk b.pairs e).nt.cm o) e)
end DefaultFormat
/-- memo formats: vsDf ML-KEM-1024, 8 keys; vsDv the one-key format; vsLT as vsDf with 16 text words (a dial: one t a row); vsWG as vsDf with 256 keys (g is the format's); ps1 serves only for its par in mints -/
def vsDf (K : PS W4) : Vs W4 := .inl { ps1 K with ver := 2 }
def vsDv (K : PD W4) : Vs W4 := .inr (pdB 3 49 49 2 K)
def vsLT (K : PS W4) : Vs W4 := .inl { psB 8 16 K with ver := 4 }
def vsWG (K : PS W4) : Vs W4 := .inl { psB 256 2 K with ver := 5 }
def tab0 (br : U) (K : PS W4) : Tab W4 := ⟨[(br, [(vsDf K, true)])], ps1 K, 8⟩
end LedgerRules.ChainCircuits
