import LedgerRules.NodeCore
/-! The node with a sync service. Mode 0: the wallet sends the epochs and one list of tags a key (the note's, decoys) in clear;
    the service answers each from the chain's files, as data; only the birth row is read privately. Modes 1, 2: private reads, as the node. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (em : Bool) (Hs : Hist)
structure Lst (W : Type) where
  reads : List (Nat × W)
  (lo hi : Nat)
  lists : List (List (Nat × W))
def dTags (l : List (Nat × W)) : Doc W := dl (fun y => .cons (.n y.1) (.w y.2)) l
/-- the lists in wire order -/
def Lst.sent (q : Lst W) : List (List (Nat × W)) := Doc.sortOn o.lt dTags q.lists
def Lst.doc (q : Lst W) : Doc W := .list [dl (fun j : Nat => .n j) ((q.reads.map (·.1 / 3)).mergeSort), .n q.lo, .n q.hi, .bag ((q.sent o).map dTags)]
/-- what the service looks up: upkeep of the epochs, and the listed tags -/
def Lst.items (q : Lst W) : List (Nat × W) := ((List.range' q.lo (q.hi - q.lo)).map fun j => (3 * j + 2, zero o)) ++ (q.sent o).flatten
def listAsk (k : PK W) (n : Note W) (b : Nat) (pl : Pol) (co : Nat → W) : Lst W :=
  let mk := k.mkk o P n
  let ms := (if pl.real then [mk] else []) ++ (List.range pl.decoys).map fun i : Nat => if pl.det then o.H DomainTagNumber.co [mk, o.num i] else co i
  if pl.mode = 0 then ⟨if pl.birth then [(3 * b, n.cm o)] else [], pl.lo, pl.hi, (ms.map fun m =>
    (Hs.asks (if pl.birth then pl.lo else pl.lo + 2 - Hs.kept) pl.hi).map fun j => (3 * j + 1, Hs.Nf (val o) m (.ofNat j)))⟩
  else ⟨wants o P Hs k n b pl co, 0, 0, []⟩
/-- the order in which the service reads the slot's files (tables 3 j + 1); by default the words' own -/
class SvOrd where ord : {W : Type} → [DecidableEq W] → Ops W → W → W → Bool
instance plainOrd : SvOrd := ⟨fun o => o.lt⟩
variable [SvOrd]
def oy (i : Nat) : Ops W := { o with lt := if i % 3 = 1 then SvOrd.ord o else o.lt }
omit [SvOrd] in
/-- the row answers y, as in the read box -/
def answers (y : Nat × W) : Stp W → Bool
  | .own f _ => (rowKey o f).any fun k => k.1 == y.1 && (k.2.1 == some y.2 || k.2.1.all (o.lt · y.2) && k.2.2.all (o.lt y.2 ·))
  | _ => false
def coreL (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) : Core W :=
  { coreV o P em Hs low ar with
    Ask := Lst W, docAsk := Lst.doc o, want := (·.reads)
    ask := fun ks _ ch y pl _ co => some (listAsk o P Hs (ks y.1) y.2 ((ar ch).born P (y.2.cm o)) pl co, ())
    serve := fun ch q _ => let db := (ar ch).store o P Hs; ((q.items o).filterMap fun y => db.find? (answers (oy o y.1) y), none) }
/-- recursive view: pool packs show no parts -/
def nodeS (P : Par) (Hs : Hist) (em : Bool) : Design := fun _ _ o => coreL o P em Hs (fun _ => 0) (arch o P Hs)
/-- tower view at cap = none -/
def nodeL (P : Par) (Hs : Hist) (em : Bool) (cap : Option Nat) : Design := fun _ _ o => prof o (coreL o P em Hs (fun _ => 0) (arch o P Hs)) cap
end LedgerRules.ChainCircuits
