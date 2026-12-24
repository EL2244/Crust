import LedgerRules.LeakEquivalence
/-! L0, the target leakage: names, items, documents. -/
namespace LedgerRules.AllowedLeakage

/-- A note by name. cls names the class word, grp the blind; key and cls fix all tags. -/
structure Note where
  id : Nat
  key : Option Acct
  v : Nat
  cls : Nat
  grp : Nat
  kind : Nat := 0     -- 1 fee change note, else 0
  hk : Nat := 0       -- key = none: which key of the coalition
  deriving DecidableEq, Repr, Inhabited

/-- Names of words. Two words are equal iff their names are. nf k c 0 e is a nullifier, j > 0 a decoy of the same key and class. -/
inductive Nm where
  | plnW (r i : Nat) | feW (r : Nat) | memo (m i : Nat) | cm (n : Nat) | pad (n : Nat)
  | nf (k : Option Acct) (c j e : Nat) | decoy (a b e : Nat) | key (p j : Nat) | ak (p j : Nat) | clW (c : Nat) | rcm (g : Nat)
  | rdW (s e : Nat) (x : Nm) | party (p : Nat) | rel (v : Nat) | sig (r i k : Nat) | inp (n : Nat) | fresh (k : Nat) | zone (z : Nat) (x : Nm)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- The items of L0; a leak function is a set of items. -/
inductive Item where
  | time | recv | parent | order | count | pub | fee | ext | len | memo | pairing
  | ancPool | ancChain | group | mark
  | plnW | feW | chg | rel | sig | out | nfFF | clsChg | clsTwin
  | sess | range | extend | nfLL | nfFL | rdPriv | rdClear
  | kE | kO | kOfee | kN | job | press | part | plan | index | credit | verdict | oracle
  | ord | would | wide | sent | ancBlock
  deriving DecidableEq, Repr, Hashable, Inhabited

structure Act where
  r : Nat
  i : Nat
  spend : Bool
  n : Note
  deriving Repr, Inhabited

/-- A signed plan. f: the base plan that owns the fee note. -/
structure Plan where
  acts : List Act
  f : Nat
  cap : Nat
  pub : Int
  memo : Nat
  len : Nat
  ext : Ext
  chg : Note            -- the fee note (v = cap)
  me : Nat := f         -- the base plan of the holder
  ord : List Nat := []  -- the shuffle of the closed plan's actions
  deriving Repr, Inhabited

structure Form where
  p : Plan
  e : Nat
  fee : Nat
  chg : Note            -- the fee change note at this fee
  skip : List Nat := [] -- base plans whose actions are not proved yet
  sigs : List (Nat × Nat) := []  -- base plan, press whose signatures it carries
  coin : Bool := true   -- the coin's owner has approved
  deriving Repr, Inhabited

structure Stamp where
  anchor : Nat
  forms : List Form     -- the marked form first
  rel : Nat := 0        -- the release: proof bytes
  own : List Int := []  -- packs of the coalition merged in (+) or cut out (-), by number
  deriving Repr, Inhabited

/-- Zones: 0 forms, 1 lists, 2 openings and keys, 3 the change note of a form, 4 words read in the clear. -/
abbrev Wd := Nat × Nm
abbrev D := Doc Wd
abbrev On := Item → Bool

def num (b : Bool) (k : Int) : D := .n (if b then k else 0)
def keyD : Option Acct → D
  | some (p, j) => .w (2, .key p j) | none => .nil
/-- the class part of a nullifier's name: the note's class if its class item is on, else the note's own id. -/
def nfc (on : On) (n : Note) : Nat :=
  if on (if n.kind = 1 then .clsChg else .clsTwin) then 2 * n.cls else 2 * n.id + 1
def pair (on : On) (a : Act) (e : Nat) : List D :=
  if a.spend then [.w (0, .nf a.n.key (nfc on a.n) 0 e), .w (0, .nf a.n.key (nfc on a.n) 0 (e + 1))]
  else [.w (0, .cm a.n.id), .w (0, .pad a.n.id)]
def akD : Option Acct → D
  | some (p, j) => .w (2, .ak p j) | none => .nil
def opening (n : Note) : D := .tup 20 [.n n.v, if n.key.isNone then .n n.hk else keyD n.key, .w (2, .clW n.cls), .w (2, .rcm n.grp)]

def extD (b : Bool) (x : Ext) : D := .list [num b x.coin, num b x.till]
def memoD (z : Nat) (p : Plan) : D := .ws ((List.range p.len).map fun i => (z, .memo p.memo i))

/-- a plan's actions: a set, or a list in the shuffle box's order (slots of hostile parts by number) -/
def listed (on : On) (p : Plan) (l : List D) : D :=
  let k := fun (l : List D) => l.filter (· != .nil)
  if on .ord && p.ord != [] then .list (k (p.ord.map fun i => l.getD i (.n (i - l.length)))) else .bag (k l)

/-- a bundle body. -/
def form (on : On) (f : Form) : D :=
  let out (a : Act) : Bool := f.skip.contains a.r && (a.spend || !on .wide)     -- not proved or signed yet
  let d (a : Act) : D := .cons (.w (0, .plnW a.r a.i)) (if out a || !on .sig then .nil else   -- the press
    .w (0, .sig a.r a.i ((f.sigs.lookup a.r <|> f.sigs.lookup f.p.me).getD 0)))
  let c : D := if f.skip.contains f.p.f && !on .wide then .nil else .w (3, .cm f.chg.id)
  let pr (a : Act) : List D := if out a then [] else pair on a f.e
  let acts : List D :=
    if !on .pairing then [.bag (f.p.acts.map d), .bag (c :: f.p.acts.flatMap pr)]
    else [listed on f.p (f.p.acts.map fun a => .tup 21 [d a, .bag (pr a)]), c]
  .tup 22 (num (on .pub) f.p.pub :: num (on .fee) f.fee :: extD (on .ext) f.p.ext ::
    (if on .len then memoD 0 f.p else .w (0, .memo f.p.memo (f.p.len - 1))) :: .w (0, .feW f.p.f) :: acts)

/-- a stamp with the bodies it covers. -/
def stamp (on : On) (anc : Bool) (s : Stamp) : D :=
  let o : D := .cons (if on .rel then .w (0, .rel s.rel) else .nil) (.list (num (on .ext && s.forms.all (·.coin)) 1 :: s.own.map .n))
  match s.forms with
  | h :: r => if on .mark then .tup 23 [num anc s.anchor, o, form on h, .bag (r.map (form on))]
              else .tup 23 [num anc s.anchor, o, .bag (s.forms.map (form on))]
  | [] => .tup 23 [num anc s.anchor, o]

/-- own actions and fee note are opened; a co-payer's only in the wide form. -/
def planD (on : On) (p : Plan) (own : Nat → Bool) (idx : Bool) (rest := true) : List D :=
  [listed on p (p.acts.map fun a => if !own a.r then (if rest then .w (2, .plnW a.r a.i) else .nil) else
      .tup 24 [.w (2, .plnW a.r a.i), .n (if a.spend then 1 else 0), opening a.n, if a.spend then akD a.n.key else .nil,
        if idx && a.spend && a.r = p.me then .n ((a.n.key.map (·.2)).getD 0) else .nil]),
   if own p.f then .cons (.w (2, .feW p.f)) (opening p.chg) else if p.cap > 0 && rest then .w (2, .feW p.f) else .nil]
def Plan.net (p : Plan) : Int := (p.acts.map fun a => if a.spend then (a.n.v : Int) else -a.n.v).sum - p.cap

/-- every visible word that the coalition can recompute, with its recipe. -/
def known (on : On) (vis : List Nm) (notes : List Note) (fees : List (Nat × Note)) (paks : List Acct) : List D :=
  let pak (a : Acct) := paks.contains a || vis.contains (.party a.1)
  let opened (n : Note) := vis.contains (.clW n.cls) && vis.contains (.rcm n.grp) &&
    n.key.all fun a => vis.contains (.key a.1 a.2) || pak a
  let rec ok (x : Nm) : Option D := match x with
    | .cm i => (notes.find? (fun n => n.id = i && opened n && on .kO)).map fun n => .tup 30 [opening n]
    | .pad i => (notes.find? (fun n => n.id = i && opened n && on .kO)).map fun n => .tup 31 [opening n]
    | .feW r => (fees.find? (fun q => q.1 = r && opened q.2 && on .kOfee)).map fun q => .tup 32 [opening q.2]
    | .nf k c j e => (notes.find? (fun n => n.key = k && nfc on n = c && on .kN && vis.contains (.clW n.cls) &&
        n.key.all pak)).map
          fun n => .tup 33 [.n j, .n e, keyD n.key, .w (2, .clW n.cls)]
    | .rdW _ _ y => if vis.contains y then some (.tup 34 [.w (2, y)]) else (ok y).map fun d => .tup 35 [d]
    | _ => none
  let l : List D := vis.filterMap fun x => (ok x).map fun d => .tup 36 [.w (2, x), d]
  l ++ (vis ++ l.flatMap fun d => d.words.map (·.2)).eraseDups.filterMap fun
    | x@(.key p j) | x@(.ak p j) => if vis.contains (.party p) then some (.tup 37 [.w (2, x), .w (2, .party p), .n j]) else none
    | _ => none

/-- Which occurrences keep their name. A deleted equality item makes the occurrence fresh,
    unless another item still names the word. -/
def keep (on : On) (occ : Wd → Bool) (w : Wd) : Option Nm :=
  let x := w.2
  let inK := occ (2, x)
  match x, w.1 with
  | .plnW .., 0 => if on .plnW || inK then some x else none
  | .feW _, 0 => if on .feW || inK then some x else none
  | .memo .., 0 => if on .memo || inK then some x else none
  | .cm _, 3 => if on .chg || inK then some x else none
  | .cm _, 0 | .pad _, 0 => if on .out || inK then some x else none
  | .key .., _ | .ak .., _ => if on .kE then some x else none
  | .nf .., 0 => if inK then some x else
      if on .nfFF || (on .nfFL && occ (1, x)) then some (if on .nfFL then x else .zone 0 x) else none
  | .nf .., 1 => if inK then some x else
      if on .nfLL || (on .nfFL && occ (0, x)) then some (if on .nfFL then x else .zone 1 x) else none
  | .decoy .., _ => if on .nfLL then some x else none
  | _, _ => some x

def rename (f : Wd → Option Nm) : D → Nat → Doc Nm × Nat
  | .w x, k => match f x with | some y => (.w y, k) | none => (.w (.fresh k), k + 1)
  | .n i, k => (.n i, k) | .nil, k => (.nil, k)
  | .cons a b, k => let (a', k) := rename f a k; let (b', k) := rename f b k; (.cons a' b', k)
  | .set d, k => let (d', k) := rename f d k; (.set d', k)

/-- Deleting the action count: drop each action all of whose words occur once. -/
def dropLone (once : Nm → Bool) : Doc Nm → Doc Nm
  | .cons a b => match a with
      | .cons (.n 21) _ => if a.words.all once then dropLone once b else .cons a (dropLone once b)
      | _ => .cons (dropLone once a) (dropLone once b)
  | .set d => .set (dropLone once d)
  | d => d

def number (d : Doc Nm) : Doc Nat :=
  let ws := d.words.eraseDups
  let rec go : Doc Nm → Doc Nat
    | .w x => .w (ws.idxOf x) | .n i => .n i | .nil => .nil
    | .cons a b => .cons (go a) (go b) | .set a => .set (go a)
  go d

end LedgerRules.AllowedLeakage
