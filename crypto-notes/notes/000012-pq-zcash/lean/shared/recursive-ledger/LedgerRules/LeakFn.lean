import LedgerRules.LeakDoc
/-! L0: events with their objects resolved, and the function. -/
namespace LedgerRules.AllowedLeakage

/-- What a list or a read is about: a note's nullifiers, its commitment, or a decoy. -/
inductive Src where
  | nf (n : Note) (j : Nat := 0) | cm (n : Note) | decoy (a b : Nat)
  deriving Repr, Inhabited
def Src.nm (on : On) (e : Nat) : Src → Nm
  | .nf n j => .nf n.key (nfc on n) j e | .cm n => .cm n.id | .decoy a b => .decoy a b e
def Src.notes : Src → List Note
  | .nf n _ | .cm n => [n] | _ => []

/-- What reaches whom. party p sees its own keys, plans, notes and asks through key/note/plan events. -/
inductive LEv where
  | hid
  | send (to : List Role) (s : Stamp)
  | block (b parent epoch : Nat) (ss : List Stamp)
  /-- lists for epochs lo, lo+1, ..: real and decoy values alike, each after the values of the proof it extends -/
  | list (to : List Role) (sess lo : Nat) (vals : List (List (Nat × Src) × List (Nat × Src)))
  /-- reads of evidence (network s) for word x in epoch e -/
  | read (to : List Role) (s sess : Nat) (clear : Bool) (xs : List (Nat × Src))
  | job (to : List Role) (f : Form) (anchor : Nat)
  | plan (k : Item) (to : List Role) (p : Plan) (signed : Bool := false)  -- k: press, part, plan
  | pk (a : Acct) | pak (a : Acct) | party (p : Nat) | notes (ns : List Note)  -- shown to the coalition
  | seed (c : Nat)                                         -- class word and blind named c
  | credit (ok : Bool) | own (k : Nat) | both (x y : LEv)  -- own: an object of the coalition
  | held (fs : List Form)                                  -- honest plans' bodies in a block or pack that the coalition wrote
  /-- all that is extracted from a block or note of the coalition: index in the block, tag epoch, role (0 spent, 1 made, 2 change, 3 delivered,
      4, 5 made or change known by seal and value only), note;
      index of each honest plan in the block -/
  | used (ns : List (Nat × Nat × Nat × Note)) (ps : List (Nat × Nat))
  | oracle (p : Nat)                                       -- a hostile host presses p's device
  | no (to : List Role)                                    -- the tally refuses the step
  deriving Repr, Inhabited

def roleD : Role → D
  | .chain => .n 0 | .pool => .n 1 | .agg a => .tup 2 [.n a] | .svc s => .tup 3 [.n s]
  | .prover q => .tup 4 [.n q] | .peer p => .tup 5 [.n p]

def seen (C : List Role) : LEv → Bool
  | .hid => false | .block .. => C.contains .chain | .both x _ => seen C x
  | .send t .. | .list t .. | .read t .. | .job t .. | .plan _ t .. | .no t => t.any C.contains
  | _ => true

def inKeys (p : Plan) : List Acct := (p.acts.filterMap fun a => if a.spend && a.r = p.me then a.n.key else none).eraseDups

def ev (on : On) (C : List Role) (x : LEv) : D :=
  let rc (t : List Role) : D := if on .recv then .list ((t.filter C.contains).map roleD) else .nil
  match x with
  | .hid => .nil
  | .send t s => .tup 40 [rc t, stamp on (on .ancPool) s]
  | .block _ p _ ss =>
      let l (xs : List D) : D := if on .order then .list xs else .bag xs
      let st := stamp on (on .ancChain)
      .tup 41 (num (on .parent) p :: if on .group then [l (ss.map st)] else
        [l (ss.map fun s => st { s with forms := s.forms.take 1 }), .bag (ss.flatMap fun s => s.forms.tail.map fun f => Doc.cons (num (on .ancChain) s.anchor) (form on f))])
  | .list t s lo vs =>
      let l (xs : List (Nat × Src)) : D := .ws (xs.map fun q => (1, q.2.nm on q.1))
      .tup 42 [rc t, num (on .sess) s, num (on .range) lo, .bag (vs.map fun v => .list [if on .extend then l v.1 else .nil, l v.2])]
  | .read t s ss c xs => .tup 43 [rc t, num (on .sess) ss, num c (s + 1), if !on .rdPriv then .nil else
      .bag (xs.map fun q => .tup 25 [.n q.1, if c && on .rdClear then .w (4, .rdW s q.1 (q.2.nm on q.1)) else .nil])]
  | .job t f a => .tup 44 (rc t :: if !on .job then [] else
      .n f.fee :: .n a :: .bag ((inKeys f.p).map fun k => keyD (some k)) ::
      planD on f.p (fun r => on .wide || r = f.p.me) false false)
  | .plan k t p sg => .tup 45 (rc t :: if !on k then [] else .n p.pub :: extD true p.ext :: memoD 2 p ::
      num sg 1 :: num (k = .part) p.net ::
      planD on p (fun r => on .wide || (k != .part && r = p.me)) (k != .part && on .index))
  | .pk a => .tup 46 [keyD (some a)]
  | .pak a => .tup 47 [keyD (some a), akD (some a)]
  | .held fs => .tup 55 [.bag (fs.map (form on))]
  | .used ns ps => .tup 56 [.list (ns.map fun (i, e, k, n) => .list [.n i, .n e, .n k, .w (2, .inp n.id), if k > 2 then .n n.v else opening n]),
      .bag (ps.map fun x => .cons (.n x.1) (.w (0, .feW x.2)))]
  | .oracle p => .tup 53 [.n p]
  | .no t => .tup 54 [rc t]
  | .party p => .tup 52 [.w (2, .party p)]
  | .notes ns => .tup 48 [.bag (ns.map opening)]
  | .credit ok => .tup 49 [num (on .credit) (if ok then 1 else 0)]
  | .seed c => .tup 50 [.w (2, .clW c), .w (2, .rcm c)]
  | .own k => .tup 51 [.n k]
  | .both x y => .cons (ev on C x) (ev on C y)

def Plan.notes (p : Plan) : List Note := p.chg :: p.acts.map (·.n)
def forms : LEv → List Form
  | .send _ s => s.forms | .block _ _ _ ss => ss.flatMap (·.forms) | .job _ f _ => [f] | .held fs => fs | _ => []
def plans : LEv → List Plan
  | .plan _ _ p _ => [p] | x => (forms x).map (·.p)
def notesOf (x : LEv) : List Note :=
  (match x with
    | .notes ns => ns | .list _ _ _ vs => vs.flatMap fun v => (v.1 ++ v.2).flatMap (·.2.notes)
    | .read _ _ _ _ xs => xs.flatMap (·.2.notes) | _ => []) ++ (forms x).map (·.chg) ++ (plans x).flatMap (·.notes)

def LEv.to : LEv → List Role
  | .send t .. | .list t .. | .read t .. | .job t .. | .plan _ t .. => t | .both x _ => x.to | _ => [.chain]
def flat : LEv → List LEv
  | .both x y => flat x ++ flat y | x => [x]

/-- The leak with item set 'on', over names. -/
def leakN (on : On) (C : List Role) (X : List LEv) : Doc Nm :=
  let S := X.filter (seen C)
  let es : List D := X.foldl (fun l x => l ++ [if !seen C x then .nil else match x with
    | .oracle p | .both (.oracle p) _ => .cons (ev on C x) (.bag (((l.flatMap Doc.words).eraseDups.filterMap fun   -- which seen ak and seeds are p's
        | (z, .ak q j) => if q = p && on .oracle then some (.cons (.w (z, .ak q j)) (.n j)) else none
        | (z, .party q) => if q = p && on .oracle then some (.w (z, .party q)) else none | _ => none)))
    | _ => ev on C x]) []
  let es := if on .time then es else es.filter (· != .nil)
  let X := X.flatMap flat
  let paks := ((S.flatMap flat).flatMap fun | .pak a => [a] | .job _ f _ => if on .job then inKeys f.p else [] | _ => []).eraseDups
  let notes := (X.flatMap notesOf).eraseDups
  let body : D := if on .time then .list es else .bag es
  let vis := (body.words.map (·.2)).eraseDups
  let fees := (X.flatMap plans).map fun p => (p.f, p.chg)
  let all : D := .cons body (.bag (known on vis notes fees paks))
  let ws := all.words
  let d := (rename (keep on ws.contains) all 0).1
  if on .count then d else let w := d.words; dropLone (w.count · = 1) d

/-- L0. chg is not an item: it follows from the other items. -/
def coreItems : List Item := [.time, .recv, .parent, .order, .count, .pub, .fee, .ext, .len, .memo, .pairing,
  .ancPool, .ancChain, .group, .mark, .plnW, .feW, .rel, .sig, .out, .nfFF, .clsChg, .clsTwin, .sess, .range, .extend,
  .nfLL, .nfFL, .rdPriv, .kE, .kO, .kOfee, .kN, .job, .press, .part, .plan, .index, .credit, .verdict, .oracle]
def onCore : On := coreItems.contains
def onExtra : On := fun i => onCore i || [.rdClear, .wide, .would, .sent].contains i

end LedgerRules.AllowedLeakage
