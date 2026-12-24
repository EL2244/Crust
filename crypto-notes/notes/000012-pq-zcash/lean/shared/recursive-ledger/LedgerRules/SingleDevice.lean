import LedgerRules.BranchRecord
import LedgerRules.SinglePayoutLaw
import LedgerRules.LaneKeysPress
/-! One device: every word that leaves it is the reply of device, under one screen and one test of the user. Whole bundles. Tag 212. Under seed hang two children, acctSeed (tag 303) and the lane secrets (tag 300); c.branch follows the table (a duty of the release). -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.inp := 212
/-- a name for each input: the first lane id, the notes -/
def inA {W : Type} (o : Ops W) (id0 : Nat) (ns : List (Note W)) : List (List W) := (if id0 = 0 then [] else [[o.num id0]]) ++ ns.map fun n => [zero o, n.cm o]
def names {W : Type} (o : Ops W) (id0 : Nat) (ns : List (Note W)) : List W := (inA o id0 ns).map (o.H DomainTagNumber.inp)
namespace SingleDevice
open TransparentLane _root_.Lane
/-- a lane section at height y, its clear memo, the account's text, the leaf to sign under, coins -/
structure Lq where
  (y : Nat) (x : Sec Bytes) (mm : Bytes) (z : Option Text) (ks : List Nat) (rnd : Bytes)
inductive Ask
  | press (k : Card W4) (en : W4) (ys : List (Payee W4)) (q : SReq W4) (l : Option Lq)
  | lane (k : Card W4) (en : W4) (l : Lq)
  | shw (k : Card W4) (en : W4) (j : Nat) | shwM (k : Card W4) (en : W4) (j : Nat) | shwL (k : Card W4) (en : W4) (z : Option Text) (j : Nat)
  | view (k : Card W4) (en : W4) | leaf (label : W4) (less : List Nat) | share (Ro : Roster W4) | one (i : Nat) | join (Ro : Roster W4) (z : Option Text)
inductive Ans | sigs (pool : List (W4 × W4)) (lane : List ((Nat × Nat) × Bytes)) | adr (a : Adr W4) | words (l : List W4) | card (k : Card W4 × W4)
/-- kind: which ask; head: the words that she compares (a press: the inputs' names); pages: banner first; the lane's screen with its memo; told: what she learns -/
structure Screen where
  kind : Nat
  head : List W4
  pages : List (Pg W4) := []
  lane : Option (Scr × Bytes) := none
  told : List Nat := []
  dig : W4 := .z      -- the word on page V
variable (net : Prim) (o : Ops W4) (T' : Table W4) (KL : Nat → W4 → W4 × W4) (c : Cf W4 Bytes) (occ : W4 → Card W4 → SReq W4 → Bool) (seed : Nat)
/-- a shared account with no lane text keeps, marks and signs nothing there -/
def Lq.text (b : Branch W4) (k : Card W4) (en : W4) (l : Lq) : Option Text :=
  if !k.single && k.lz == .z && l.ks.isEmpty then some ⟨0, 0, 1, 0, []⟩ else TransparentLane.text net o b.par b.d seed k en l.z
def Lq.run (b : Branch W4) (k : Card W4) (en : W4) (vbal : Int) (m : Option W4) (cells : Bool) (l : Lq) := (l.text net o seed b k en).bind fun z =>
  (devLane net o b.d c seed (fun au vr m => (T'.m.minted o b.par au vr m).isSome) k z l.y l.x vbal m (cells || z.keys.isEmpty) l.ks l.rnd).filter fun s =>
    (!z.keys.isEmpty || s.1.marked.all (·.kind != 0)) && l.x.memo == (if l.mm = [] then 0 else memoW net.H l.mm) && l.x.outs.length ≤ s.1.named.length + (if z.keys = [] then 0 else 2)      -- on the lane
/-- shown too: the lane's branch -/
def Lq.told (l : Lq) : List Nat := [c.branch l.y]
def own (l : Option Lq) : Bool := l.any (!·.ks.isEmpty)
def pool (k en ys) (q : SReq W4) (l : Option Lq) := T'.press o (acctSeed net seed) (TransparentLane.reads c) occ (TransparentLane.one c) (fun _ => true) ys [] k en
  (if k.single && own l then some k.label.toNat else none) (own l) ⟨q, [], none, false⟩ (l.map fun l => (l.y, false, l.x))
/-- a tag binds the kind of leaf: a single's card holds alg as lz, a roster's label ends in it; a shared card with t < 2, or a card with n or place past a byte, fits no row -/
def algOf (k : Card W4) : Nat := if k.n < 256 ∧ k.place < 256 then if k.single then k.lz.toNat else if 2 ≤ k.t then k.label.toNat % 256 else 256 else 256
def Ask.card : Ask → Option (Card W4 × W4) | .press k en .. | .lane k en _ | .shw k en _ | .shwM k en _ | .shwL k en .. | .view k en => some (k, en) | _ => none
def Ask.alg : Ask → Option Nat
  | .press k .. | .lane k .. | .shw k .. | .shwM k .. | .shwL k .. | .view k _ => some (algOf k)
  | .leaf lb _ => some (lb.toNat % 256) | .share R | .join R _ => some (R.label.toNat % 256) | .one _ => none
def Ask.lq : Ask → Option Lq | .press _ _ _ _ l => l | .lane _ _ l => some l | _ => none
/-- br: any row (all have one leaf and depth); a press takes the row of its bundle and section; a card's key, and a single's root, are made again -/
def device (br : U) (a : Ask) : Option (Screen × Ans) :=
  ((T'.at? br).filter fun b => a.alg.all (· == b.alg) && (a.lq.all (fun l => c.branch l.y == br.toNat && l.rnd.length == 16) &&
    a.card.all fun k => let y := KL b.alg (k.1.seed o (acctSeed net seed)); k.1.key == y.1 && (!k.1.single || k.1.root == root o DomainTagNumber.kn b.d [o.H DomainTagNumber.kl [y.1, y.2]]))).bind fun b =>
  let sd := acctSeed net seed; let ok k en := k.ok o b.par b.d sd en && DefaultFormat.lim o b.par T'.tab k; let see n k t : Screen := ⟨n, [k.avk o b.d sd], [banner o b.d sd k], none, t, .z⟩
  match a with
  | .press k en ys q l => do
    guard (br == q.hd.branch)
    let r ← pool net o T' c occ seed k en ys q l
    let s ← l.mapM fun l => (l.run net o T' c seed b k en (toInt q.hd.vbal) r.1.2.2 (q.acts true != [])).map (·, l.mm)
    pure (⟨0, names o q.hd.coin (q.acts true), r.2, s.map fun s => (s.1.1, s.2), l.toList.flatMap (·.told c), q.hd.lane⟩, .sigs r.1.2.1 (s.toList.flatMap (·.1.2)))
  | .lane k en l => ((l.run net o T' c seed b k en 0 (some (l.x.head c).1) false).filter fun _ => ok k en).map fun s =>
    (⟨1, names o (l.x.head c).2 [], [banner o b.d sd k], some (s.1, l.mm), l.told c, .z⟩, .sigs [] s.2)
  | .shw k en j => (T'.shw o sd br k en j).map fun y => ({ see 2 k [] with pages := y.2 }, .adr y.1)
  | .shwM k en j => (T'.shwM o sd br k en j).map fun y => (see 3 k [y.1.1, y.1.2.1, y.1.2.2.toNat], .words [y.1.2.2])
  | .shwL k en z j => ((showL net o b.par b.d seed k en z j).filter fun _ => ok k en).map fun y => (see 4 k [y.1.1, y.1.2, y.2.2.1, y.2.2.2], .words [.ofNat y.2.2.2])
  | .view k en => if ok k en then some (see 5 k [], .words (k.avk o b.d sd :: k.view o sd ::      -- a single's token key and lane key too
      if k.single then (KL b.alg (k.seed o sd)).2 :: (single net seed k.label).keys.map .ofNat else [])) else none
  | .leaf lb less => let y := myLeaf o (KL b.alg) sd lb
    if less.all (· < 2 ^ 256) && less.getLast? != some 1 then some (⟨6, lb :: less.map .ofNat, [], none, [(o.H DomainTagNumber.kl [y.1, y.2]).toNat, laneKey net seed .z lb less], .z⟩, .words [y.1, y.2, .ofNat (laneKey net seed .z lb less)]) else none
  | .share Ro => if 2 ≤ Ro.t && Ro.ks.contains (myLeaf o (KL b.alg) sd Ro.label) then
    some (⟨7, Ro.label :: Ro.lz :: (val o).n Ro.t :: (Ro.quo o).lv o, [], none, [], .z⟩, .words [myShare o sd Ro]) else none
  | .one i => (T'.enrol o KL sd br (fun _ => .ofNat b.alg) (fun _ _ => false) (.inl i)).map fun y => ({ see 8 y.1 [] with head := [o.num i] }, .card y)
  | .join Ro z => (T'.enrol o KL sd br (fun _ => .z) (fun s R => z.any fun z => z.th' != 1 && lzRead net o c seed (KL b.alg) z s R) (.inr Ro)).map fun y =>
    ({ see 9 y.1 [] with head := y.1.avk o b.d sd :: (val o).n Ro.t :: o.num y.1.n :: if Ro.lz = zero o then [] else z.toList.flatMap fun z => (z.less ++ z.keys).map .ofNat }, .card y)
/-- on the lane: all value in, payouts not kept, most surplus, latest expiry, memo, the leaf signed under -/
structure LMeans where
  (vin exp : Nat) (named : List (Out Nat)) (tip : Int) (memo : Bytes := []) (leaf : List (Nat × Nat) := [])
def LMeans.ok (L : LMeans) (s : Scr × Bytes) : Bool :=
  s.1.vin == L.vin && s.1.named.isPerm L.named && s.1.rest ≤ L.tip && s.1.exp ≤ L.exp && s.2 == L.memo && s.1.leaf == L.leaf
/-- again: the first name on the first screen of this act; later screens must list it. see: the kind and the words known off the host (avk; label and lane text; roster; index; avk, t, n and lane text) -/
inductive Act | pay (M : Means W4) (L : Option LMeans) (again : Option W4) | move (src : W4) (L : LMeans) (again : Option W4) | see (kind : Nat) (head : List W4)
/-- a member of a shared account always compares a name: one an act, agreed off the host by all members who hold the act, never taken from a co-signer alone; else two quorums pay twice -/
def Screen.names (s : Screen) : Option W4 → Bool | some w => s.head.contains w | none => s.pages.all fun | .pg (.acct _ _ _ n) => n ≤ 1 | _ => true
/-- page I's first number; an act that pays nobody must name it -/
def Screen.spent (s : Screen) (M : Means W4) : Bool := match M.total with
  | none => !M.pay.isEmpty || M.out != 0 | some t => s.pages.all fun | .inf .range _ l => l.head? == some t | _ => true
/-- The user's test. The digest on page V is not hers to know: L stands for it. An act names one class of life: an expiry, or a last index x (mined through epoch x + 1). -/
def yes (s : Screen) : Act → Bool
  | .pay M L g => (s.kind == 0 && ((M.till == 0 || M.last < 0) && s.spent M)) && s.names g && consents { M with lane := s.dig } s.pages &&
      match L, s.lane with | none, none => true | some L, some y => L.ok y | _, _ => false
  | .move a L g => s.kind == 1 && s.names g && s.lane.any L.ok && s.pages.all fun | .pg (.acct u ..) => u == a | _ => true
  | .see n h => 2 ≤ n && s.kind == n && s.head == h
/-- Bytes: six pages of 32-byte numbers (ask, digest, words to compare; what she learns; vin, kept, expiry, surplus; leaf; payouts; marks), the memo, then the pages -/
def Screen.rows (s : Screen) : List (List Nat) := let l := s.lane.toList.map (·.1); let w (q : Out Nat) := [q.kind, q.v, q.d, q.w]
  [s.kind :: s.dig.toNat :: s.head.map (·.toNat), s.told, l.flatMap fun y => [y.vin, y.kept, y.exp, y.rest.toNat], l.flatMap (·.leaf.flatMap fun y => [y.1, y.2]),
   l.flatMap (·.named.flatMap w), l.flatMap (·.marked.flatMap w)]
def Screen.fit (s : Screen) : Bool := s.rows.all (·.all (· < 256 ^ 32)) && s.lane.all (0 ≤ ·.1.rest)
def Screen.draw (P : ChainCircuits.Par) (s : Screen) : List Nat := (s.rows.flatMap fun r => 78 :: (r.flatMap (DefaultFormat.le 32)).flatMap DefaultFormat.hex ++ [12]) ++
  (77 :: (s.lane.toList.flatMap (·.2.map (·.toNat))).flatMap (DefaultFormat.esc P) ++ 12 :: drawK P W4.toNat s.pages)
def release (act : Act) (br : U) (a : Ask) : Option Ans := ((device net o T' KL c occ seed br a).filter fun y => yes y.1 act && y.1.fit).map (·.2)
/-- what she holds of an account: a single's index, a roster's avk; new: asks 6-9 -/
inductive Who | idx (i : Nat) | avk (a : W4) | new
def Act.under (u : W4) : Act → Act | .pay M L g => .pay { M with src := u, into := M.into.map fun _ => u } L g | .move _ L g => .move u L g | .see n _ => .see n [u]
/-- the act as read off the banner -/
def Who.act (s : Screen) (act : Act) : Who → Option Act
  | .idx i => match s.pages.head? with | some (.pg (.acct u l 1 1)) => if l = o.num i ∧ s.kind < 6 then some (act.under u) else none | _ => none
  | .avk u => if s.kind < 6 then some (act.under u) else none | .new => if 6 ≤ s.kind then some act else none
/-- The release point: release, with the account named as she knows it -/
def give (w : Who) (act : Act) (br : U) (a : Ask) : Option Ans := (device net o T' KL c occ seed br a).bind fun y => (w.act o y.1 act).bind (release net o T' KL c occ seed · br a)
end SingleDevice
end LedgerRules.ChainCircuits
