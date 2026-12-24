import Graupel.Moves.Proof.StoreRare
import Graupel.Moves.Proof.SoundMust
/-! # The players over the stores on hidden keys, for one whole table: states and invariants -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type}

/-! ## States -/
/-- The hash, the values of all tables, the picked handle and the table after the change. -/
structure Scene (E : Evaluator) (L : Line) (kem : Kem) where
  (F : Prims E L kem.CT) (T : (z : Spot L kem.CT) → z.Ans) (handle : Option Digest) (table : Table)
/-- What the proof keeps of a run of resharing: the role, the name of the request, the nonce, the capsules for honest
machines with their keys, the name of the run, the view that fixes the weights, and whether a tag on a dealing was sent. -/
structure Entry (L : Line) (CT : Type) where
  (o : Role L) (tid nonce : Digest) (cap : Number → Option (CT × Key)) (rid view : Option Digest) (dealt : Bool)
/-- The trace, the stores, the ledger and the entries of all runs. -/
structure World (E : Evaluator) (L : Line) (kem : Kem) where
  (tr : Trace E L) (v : Vault L kem) (l : List (Mark L kem.CT)) (g : Seat L → ℕ → Option (Entry L kem.CT))
namespace World
variable (w : World E L kem)
def mark (e : Mark L kem.CT) : World E L kem := { w with l := e :: w.l }
def note (e : Event L kem.CT) : World E L kem := { w with v := w.v.note e, l := .event e :: w.l }
def edit (s : Seat L) (r : ℕ) (f : Option (Entry L kem.CT) → Option (Entry L kem.CT)) : Seat L → ℕ → Option (Entry L kem.CT) :=
  update w.g s (update (w.g s) r (f (w.g s r)))
end World
variable (C : Scene E L kem)
/-- The host of the games on hidden keys, at the table of C. -/
def Does : Host (Door.Reply (L := L) (kem := kem)) (Vault L kem × List (Mark L kem.CT)) := does C.T fun x s =>
  (fun r => (r.1, r.2, ledger C.F s.2 s.1 r.2 x r.1)) <$> stores C.F (tabled call) x s.1
/-- The trace after a call of the store is listed. -/
def grown (l : Trace E L) (x : KeyCall L CT) : Trace E L := match x with
  | .sign _ (.coins _ string .coinOpener _) | .draw _ string .nonce _ => { l with strings := string :: l.strings } | _ => l
/-- The entries after a call of machine s in its run r on the request q. The first value stays. -/
def entered (s : Seat L) (r : ℕ) (q : Request L) (w : World E L kem) (v' : Vault L kem) :
    (x : KeyCall L kem.CT) → x.Ans → Seat L → ℕ → Option (Entry L kem.CT)
  | .draw me string .nonce tid, n => w.edit s r (·.or (some ⟨⟨q, me, string⟩, tid, n, fun _ => none, none, none, false⟩))
  | .send _ _ _ k _ d, _ => w.edit s r (Option.map fun y =>
      { y with cap := update y.cap k ((y.cap k).or (if d ∈ w.v.fallen then none else (v'.ring s).sent r k)) })
  | .tag _ ⟨_, _, _, .dealt, _, _⟩, _ => w.edit s r (Option.map fun y => { y with dealt := true })
  | _, _ => w.g
/-- The state after an input is hashed. -/
def hashed (s : Seat L) (r : ℕ) (w : World E L kem) (x : Hashed E L) : World E L kem :=
  let d := C.F.hash x
  { w with tr := { w.tr with hashed := x :: w.tr.hashed }, g := match x with
    | .inr (.run ..) => w.edit s r (Option.map fun y => { y with rid := y.rid.or (some d) })
    | .inr (.view ..) => w.edit s r (Option.map fun y => { y with view := y.view.or (some d) })
    | _ => w.g }
/-- The state on which the store runs: the trace lists the call, and a run gets the mark b before a stream is read. -/
def joins (b : Bool) (w : World E L kem) (x : KeyCall L kem.CT) : World E L kem := match x with
  | .point _ me _ rid _ => { w with v := w.v.join rid (b ∧ me.val < 128), l := .joined rid :: w.l } | _ => { w with tr := grown w.tr x }
/-- The answers of serving over these stores. -/
def serves (s : Seat L) (r : ℕ) (q : Request L) (ek : Seat L → kem.EK) (b : Bool) :
    Host (Ask.Ans (E := E) (L := L) (CT := kem.CT)) (World E L kem)
  | .oracle _, w, _, w' => w' = w
  | .hash x, w, y, w' => y = C.F.hash x ∧ w' = hashed C s r w x
  | .key x, w, y, w' => w'.tr = grown w.tr x ∧ w'.g = entered s r q w w'.v x y ∧
      if (grown w.tr x).Alive C.F C.handle then Does C (.key s ek x) ((joins b w x).v, (joins b w x).l) y (w'.v, w'.l)
      else w'.v = w.v ∧ w'.l = w.l

/-! ## One read -/
/-- Inputs whose value under a hidden key lies in the table of the key's name. -/
def Plain : PrfIn CT → Prop | .pair .. | .stored .. => True | _ => False
/-- The value in this table. -/
abbrev value (h : Label L kem.CT) (x : PrfIn kem.CT) : x.Ans := C.T (.own (.inl (.inr h, x)))
/-- A call of the PRF by anyone who knows the key. -/
def Asks (k : Key) (x : PrfIn kem.CT) (w : World E L kem) (y : x.Ans) (w' : World E L kem) : Prop :=
  w' = w.note (.asked k x) ∧ ∀ h ∈ w.v.shown k x, Plain x → y = value C h x
/-- The needs of the store of s. -/
def needs (s : Seat L) (ek : Seat L → kem.EK) : Host (Need.Ans (L := L) (CT := kem.CT)) (World E L kem)
  | .prf u k x, w, y, w' => match w.v.label s u with
    | some h => if w.v.Hidden h then (w' = if x matches .coinKey .. then w else w.note (.used h k x true)) ∧ (Plain x → y = value C h x)
        else Asks C k x (w.note (.used h k x false)) y w'
    | none => Asks C k x w y w'
  | .wrap d u, w, y, w' => y = kem.encaps (if d ∈ w.v.fallen then ek d else w.v.keys d) u ∧
      w' = w.note (.wrapped y.1 y.2 s d (d ∉ w.v.fallen))
  | .unwrap c, w, y, w' => y = kem.decaps (w.v.ring s).dk c ∧ w' = w

/-! ## Chains of hashed inputs -/
section
variable (H : List (Hashed E L))
/-- The digest that an input of signing continues. -/
def parent : HashInput E → Option Digest
  | .task d _ | .batch d .. | .blocks d _ | .bodies d _ | .request d .. | .openers d _ | .values d _ => some d | _ => none
/-- tid names the request q, by the lists of keys of both committees. -/
def Names (tid : Digest) (q : Request L) : Prop := ∃ ek ek' : Seat L → kem.EK, .inr (roster ek q.old) ∈ H ∧ .inr (roster ek' q.new) ∈ H ∧
  let x : Hashed E L := .inr (.task q.handle (C.F.hash (.inr (roster ek q.old))) (C.F.hash (.inr (roster ek' q.new))) q.signers)
  x ∈ H ∧ tid = C.F.hash x
/-- rid names a run on the request q with the nonces u. -/
def Runs (rid : Digest) (q : Request L) (u : Number → Option Digest) : Prop :=
  ∃ tid, Names C H tid q ∧ .inr (.run tid u) ∈ H ∧ rid = C.F.hash (.inr (.run tid u))
/-- view is a view of the run rid, and handle is a handle that this run forms. -/
def Views (view rid : Digest) : Prop := ∃ b, .inr (.view rid b) ∈ H ∧ view = C.F.hash (.inr (.view rid b))
def Hands (handle rid : Digest) : Prop :=
  ∃ view lists, Views C H view rid ∧ .inr (.handle view lists) ∈ H ∧ handle = C.F.hash (.inr (.handle view lists))
/-- name is the name of a sharing of committee c, which was dealt or which a run formed. -/
def Titled (name : Digest) (c : L.Place) : Option Digest → Prop
  | none => c = 0 ∧ name = C.F.hash (title C.handle C.table)
  | some rid => ∃ p T N handle q u, .inr (.group p T N handle) ∈ H ∧ Hands C H handle rid ∧ Runs C H rid q u ∧ q.new = c ∧
      name = C.F.hash (.inr (.group p T N handle))
/-- The digest goes back to such a name. -/
inductive Root : Digest → L.Place → Option Digest → Prop
  | base {d c o} : Titled C H d c o → Root d c o
  | next {x d c o} : .inl x ∈ H → parent x = some d → Root d c o → Root (C.F.hash (.inl x)) c o
end

/-! ## The ledger -/
/-- No rare event, and no two records with one hash. -/
def Calm (l : List (Mark L kem.CT)) : Prop :=
  ¬ Ever l Steady.Rare ∧ twins C.F (records (l.filterMap fun | .event y => some y | _ => none)) = none
/-- No clash in a calm part of the ledger. -/
def Clean (l : List (Mark L kem.CT)) : Prop := ¬ Ever l fun l' e => Clash l' e ∧ Calm C (e :: l')
/-- The trace is alive, and the ledger holds no rare event and no clash. -/
def Fine (w : World E L kem) : Prop := w.tr.Alive C.F C.handle ∧ ¬ Ever w.l Steady.Rare ∧ ¬ Ever w.l Clash

/-! ## Names and keys -/
/-- The machine keeps a share, which was dealt or which the run o formed. -/
def Keeps (v : Vault L kem) (s : Seat L) (o : Option Digest) : Prop := o = (v.origin s).map (·.1) ∧ (v.origin s = none → s.1 = 0)
/-- The key that number me reads toward number k in its run r. -/
def slot (r : ℕ) (me k : Number) : Under CT := if me.val < 128 ∧ k.val < 128 then .held k.party else .made r k
/-- The key under which number me draws. -/
def coinOf (s : Seat L) (me : Number) : Under CT := if me.val < 128 then .held s.2 else .hk
/-- The name of the pair key of s and d, and the input on which a reads its half toward b. c is the capsule of s. -/
def named (tid : Digest) (me k : Number) (c got : CT) (s d : Seat L) : Label L CT :=
  if me < k then .link tid c got s d else .link tid got c d s
def half (tid : Digest) (me k : Number) (c got : CT) (a b : Number) : PrfIn CT :=
  .pair a b tid (if me < k then c else got) (if me < k then got else c)
variable (w : World E L kem)
/-- Run r of machine s has the entry y, the name rid and the number me. -/
def At (rid : Digest) (me : Number) (s : Seat L) (r : ℕ) (y : Entry L kem.CT) : Prop := w.g s r = some y ∧ y.rid = some rid ∧ y.o.me = me
/-- h names the key of number me toward number k in the run rid. -/
def Toward (h : Label L kem.CT) (rid : Digest) (me k : Number) : Prop :=
  ∃ s r y, At w rid me s r y ∧ w.v.label s (slot r me k) = some h ∧ (me.val < 128 → ∃ o, Keeps w.v s o)
/-- Number k of the run rid holds h toward number me, and it is as far in its run as a tag of this use says. -/
def Heard (h : Label L kem.CT) (rid : Digest) (name : TagName) (view : Digest) (me k : Number) : Prop :=
  ∃ s r y, At w rid k s r y ∧ w.v.label s (slot r k me) = some h ∧ (k.val < 128 → ∃ o, Keeps w.v s o) ∧
    (name = .weights → y.view = some view) ∧ (name = .dealt → y.dealt)
/-- The machine has a named key toward each honest participant with which it makes one. -/
def Tied (s : Seat L) (r : ℕ) (o : Role L) : Prop := ∀ k, o.q.Keyed o.me k → o.q.seat k ∉ w.v.fallen → (w.v.link s r k).isSome
/-- The machine read coins with this string under its coin key. -/
def Owns (s : Seat L) (string : Seed) : Prop :=
  ∃ o k u x, Keeps w.v s o ∧ .used (.coin s o) k (.base (.coins s.2 string u x)) true ∈ w.v.log
/-- The place k of run r has no capsule yet, and the string gave no coins for it. -/
def Unsent (s : Seat L) (r : ℕ) (string : Seed) (k : Number) : Prop := (∀ me tid d, .aimed s r me k tid d ∉ w.l) ∧
  (∀ h κ me tid b, .used h κ (.capsule me string k tid) b ∉ w.v.log) ∧ ∀ y ∈ w.g s r, y.cap k = none
/-- k is the key of the name. -/
def KeyFits (k : Key) : Label L kem.CT → Prop
  | .hk s => k = (w.v.ring s).hk
  | .coin s o => Keeps w.v s o ∧ k = (w.v.ring s).held s.2
  | .pair c o i j => ∃ a b, a ≠ b ∧ i = min a b ∧ j = max a b ∧ Keeps w.v (c, a) o ∧ k = (w.v.ring (c, a)).held b
  | .capsule c a b => .wrapped c k a b true ∈ w.v.log
  | h@(.link ..) => ∃ s r j, w.v.link s r j = some h ∧ k = (w.v.ring s).made r j
/-- h may read the input. b says whether h was hidden. -/
def InFits (h : Label L kem.CT) (b : Bool) : PrfIn kem.CT → Prop
  | .base (.pad i j _ x) => ∃ c o, h = .pair c o i j ∧ Root C w.tr.hashed x.view c o
  | .base (.gate i j view _) => ∃ c o, h = .pair c o i j ∧ Root C w.tr.hashed view c o
  | .base (.coins _ string ..) | .draw _ string .. | .capsule _ string .. => string ∈ w.tr.strings
  | x@(.pair ..) => ∃ c s d, h = .capsule c s d ∧ sentIn x = some c
  | .tag x => Toward w h x.rid x.lo x.hi ∨ Toward w h x.rid x.hi x.lo
  | .point rid lo hi pad => (Toward w h rid lo hi ∨ Toward w h rid hi lo) ∧ (b → lo.val < 128 ∧ 128 ≤ hi.val ∧
      ∃ s r y, At w rid hi s r y ∧ w.v.link s r lo = some h ∧ pad = decide (hi.party ∉ low (L.t y.o.q.new)))
  | .stored rid i j => Toward w h rid (newNo i) (newNo j) ∨ Toward w h rid (newNo j) (newNo i)
  | .coinKey a c => ∃ s k, h = .hk s ∧ .kept s k a c ∈ w.l
/-- The record of the share of s. -/
def card (s : Seat L) (share : RQ) (N : ℕ) : RunInput L :=
  .record share fun j => if j.val < N then some (if j = s.2 then 0 else (w.v.ring s).held j) else none
/-- What a mark of the ledger says of the state. -/
def Fits : Mark L kem.CT → Prop
  | .event (.used h k x b) => KeyFits w k h ∧ InFits C w h b x
  | .kept s k a c => k = (w.v.ring s).hk ∧ ∃ rid N share, w.v.origin s = some (rid, a, N) ∧
      .recorded (card w s share N) ∈ w.v.log ∧ c = C.F.hash (.inr (card w s share N))
  | .told h x => ∃ k ≠ x.sender, x.lo = min x.sender k ∧ x.hi = max x.sender k ∧ Heard w h x.rid x.name x.view k x.sender
  | .aimed s r me k tid d => ∃ y ∈ w.g s r, me = y.o.me ∧ tid = y.tid ∧ d = y.o.q.seat k
  | _ => True
/-- What an entry says. -/
structure Began (s : Seat L) (r : ℕ) (y : Entry L kem.CT) : Prop where
  names : Names C w.tr.hashed y.tid y.o.q
  admits : y.o.q.Admits
  seat : s = y.o.q.seat y.o.me
  part : y.o.q.Old y.o.me ∨ y.o.q.New y.o.me
  keeps : y.o.me.val < 128 → ∃ o, Keeps w.v s o ∧ Root C w.tr.hashed y.o.q.handle s.1 o
  drew : .drew y.nonce ∈ w.l
  own : ∃ h k, w.v.label s (coinOf s y.o.me) = some h ∧ .used h k (.draw y.o.me y.o.fresh .nonce y.tid) true ∈ w.v.log
  cap : ∀ k, ∀ z ∈ y.cap k, y.o.q.Keyed y.o.me k ∧ .wrapped z.1 z.2 s (y.o.q.seat k) true ∈ w.v.log
  rid : ∀ rid ∈ y.rid, ∃ u, .inr (.run y.tid u) ∈ w.tr.hashed ∧ rid = C.F.hash (.inr (.run y.tid u)) ∧ u y.o.me = some y.nonce
  view : ∀ view ∈ y.view, ∃ rid ∈ y.rid, Views C w.tr.hashed view rid
/-- How the pair key of s toward k was formed from its capsule z and the capsule got: from two values under hidden keys, or
after the other end was corrupted, or on a capsule that the other end had not made for s. -/
def Linked (s : Seat L) (r : ℕ) (k : Number) (y : Entry L kem.CT) (z : kem.CT × Key) (got : kem.CT) : Prop :=
  let d := y.o.q.seat k; let x := half y.tid y.o.me k z.1 got
  (∃ κ, .wrapped got κ d s true ∈ w.v.log ∧ .used (.capsule z.1 s d) z.2 (x y.o.me k) true ∈ w.v.log ∧
    .used (.capsule got d s) κ (x k y.o.me) true ∈ w.v.log ∧
    (w.v.ring s).made r k = xor (value C (.capsule z.1 s d) (x y.o.me k)) (value C (.capsule got d s) (x k y.o.me))) ∨
  d ∈ w.v.fallen ∨ ∃ l, .opened s got :: l <:+ w.l ∧ ∀ κ, .event (.wrapped got κ d s true) ∉ l
/-- How s stored its keys in the run rid. -/
def Stored (s : Seat L) (rid handle : Digest) (N : ℕ) : Prop := ∃ r y, At w rid (newNo s.2) s r y ∧ N = L.n s.1 ∧
  .joined rid ∈ w.l ∧ Hands C w.tr.hashed handle rid ∧ ∀ j : Party, j.val < N → j ≠ s.2 → (s.1, j) ∉ w.v.fallen → ∃ h, w.v.link s r (newNo j) = some h ∧
    Toward w h rid (newNo j) (newNo s.2) ∧ .used h ((w.v.ring s).made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j)) true ∈ w.v.log ∧
    (w.v.ring s).held j = value C h (.stored rid (min s.2 j) (max s.2 j)) ∧ (w.v.ring s).held j ≠ 0
/-- The invariant of the stores, the ledger and the entries. -/
structure Base : Prop where
  top : title C.handle C.table ∈ w.tr.hashed
  marks : ∀ e ∈ w.l, Fits C w e
  runs : ∀ s r, ∀ y ∈ w.g s r, Began C w s r y
  nonces : ∀ s r s' r', ∀ y ∈ w.g s r, ∀ y' ∈ w.g s' r', y.nonce = y'.nonce → s = s' ∧ r = r'
  caps : ∀ s r k s' r' k', ∀ y ∈ w.g s r, ∀ y' ∈ w.g s' r', ∀ z ∈ y.cap k, ∀ z' ∈ y'.cap k', z.1 = z'.1 → s = s' ∧ r = r' ∧ k = k'
  sent : ∀ s r k, ∀ z ∈ (w.v.ring s).sent r k, ∃ y ∈ w.g s r, .aimed s r y.o.me k y.tid (y.o.q.seat k) ∈ w.l ∧
    ((w.v.dest s r k).isSome → y.cap k = some z)
  dest : ∀ s r k, ∀ d ∈ w.v.dest s r k, ∃ y ∈ w.g s r, d = y.o.q.seat k
  link : ∀ s r k, ∀ h ∈ w.v.link s r k, ∃ y ∈ w.g s r, ∃ z ∈ y.cap k, ∃ got,
    h = named y.tid y.o.me k z.1 got s (y.o.q.seat k) ∧ Linked C w s r k y z got
  links : ∀ s r k s' r' k', ∀ h ∈ w.v.link s r k, w.v.link s' r' k' = some h → (w.v.ring s).made r k = (w.v.ring s').made r' k'
  origin : ∀ s, ∀ o ∈ w.v.origin s, Stored C w s o.1 o.2.1 o.2.2
  pairs : ∀ c a b o, a ≠ b → Keeps w.v (c, a) o → Keeps w.v (c, b) o → (w.v.ring (c, a)).held b = (w.v.ring (c, b)).held a
/-- The invariant in all states. -/
structure Inv : Prop where
  log : ∀ e, e ∈ w.v.log ↔ .event e ∈ w.l
  clean : Clean C w.l
  base : Fine C w → Base C w

/-! ## Orders on states -/
/-- The later entry has all values of the earlier one. -/
structure Entry.Le (y y' : Entry L CT) : Prop where
  (o : y'.o = y.o) (tid : y'.tid = y.tid) (nonce : y'.nonce = y.nonce) (cap : ∀ k, ∀ z ∈ y.cap k, y'.cap k = some z)
  (rid : ∀ d ∈ y.rid, y'.rid = some d) (view : ∀ d ∈ y.view, y'.view = some d) (dealt : y.dealt → y'.dealt)
/-- The lists grow. -/
structure Grows (w w' : World E L kem) : Prop where
  (l : w.l <:+ w'.l) (hashed : w.tr.hashed ⊆ w'.tr.hashed) (strings : w.tr.strings <:+ w'.tr.strings) (log : w.v.log ⊆ w'.v.log)
  (fallen : w.v.fallen ⊆ w'.v.fallen) (hk : ∀ s, (w'.v.ring s).hk = (w.v.ring s).hk)
/-- What was set stays. -/
structure Le (w w' : World E L kem) : Prop extends Grows w w' where
  keeps : ∀ s o, Keeps w.v s o → w'.v.origin s = w.v.origin s ∧ (w'.v.ring s).held = (w.v.ring s).held
  link : ∀ s r k, ∀ h ∈ w.v.link s r k, w'.v.link s r k = some h ∧ (w'.v.ring s).made r k = (w.v.ring s).made r k
  g : ∀ s r, ∀ y ∈ w.g s r, ∃ y' ∈ w'.g s r, y.Le y'
/-- Only lists grow in the stores, and no machine is corrupted. -/
structure Still (w w' : World E L kem) : Prop extends Grows w w' where
  (still : w'.v.fallen = w.v.fallen) (ring : w'.v.ring = w.v.ring) (dest : w'.v.dest = w.v.dest) (link : w'.v.link = w.v.link)
  (origin : w'.v.origin = w.v.origin) (inner : w'.v.inner = w.v.inner)
/-- The entries stay too. -/
structure Quiet (w w' : World E L kem) : Prop extends Still w w' where (g : w'.g = w.g)
/-- Calls in run r of machine s: other runs keep their entries and places, and other machines their shares. -/
structure Step (s : Seat L) (r : ℕ) (w w' : World E L kem) : Prop extends Grows w w' where
  still : w'.v.fallen = w.v.fallen
  apart : ∀ s' r', (s', r') ≠ (s, r) → w'.g s' r' = w.g s' r' ∧ (w'.v.ring s').sent r' = (w.v.ring s').sent r' ∧
    w'.v.dest s' r' = w.v.dest s' r' ∧ w'.v.link s' r' = w.v.link s' r'
  others : ∀ s' ≠ s, w'.v.origin s' = w.v.origin s' ∧ (w'.v.ring s').held = (w.v.ring s').held
  le : Fine C w' → Le w w'
/-- The same, and s keeps no share in these calls. -/
structure Soft (s : Seat L) (r : ℕ) (w w' : World E L kem) : Prop extends Step C s r w w' where
  (origin : w'.v.origin s = w.v.origin s) (held : (w'.v.ring s).held = (w.v.ring s).held)
/-- The same, and no run gets a mark. -/
structure Even (s : Seat L) (r : ℕ) (w w' : World E L kem) : Prop extends Soft C s r w w' where (inner : w'.v.inner = w.v.inner)
/-- Only the place k of run r changes. -/
def Only (s : Seat L) (r : ℕ) (k : Number) (w w' : World E L kem) : Prop := ∀ k' ≠ k, (w'.v.ring s).sent r k' = (w.v.ring s).sent r k' ∧
  w'.v.dest s r k' = w.v.dest s r k' ∧ w'.v.link s r k' = w.v.link s r k'
end Graupel.Reshare.Moves.Sound
