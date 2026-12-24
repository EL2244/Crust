import Refine.Freshet.Statement.Prepare.Vault
import Refine.Freshet.Statement.Prepare.Relay
/-!
# The reduction to the vault

It runs the steps of Prepare.Relay on states that hold no secret of a link between honest parties. A public key stands for its seed, and the keys of such
a link are those of the empty secret. The vault gives the tags and stamps that go out, and tests those that come in.
-/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label bodyBytes padBytes)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack subVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}

abbrev Above (Y : Setting) := User Y (Dealing.Move Y.G ⊕ Party Y × Bytes) (Two Dealing.Move.Reply fun _ => Bytes)
def up {α : Type} (p : Below Y α) : Above Y α := p.via fun x => call (R := Two (Two Dealing.Move.Reply fun _ => Bytes) Call.Reply) (.inl x)
def keep (x : Call Y) : Above Y x.Reply := call (R := Two (Two Dealing.Move.Reply fun _ => Bytes) Call.Reply) (.inr x)
/-- The place i, from 0, is that of an honest party. -/
def Fair (Y : Setting) (i : ℕ) : Prop := ∃ j ∉ Y.C, j.val = i
def vec {α : Type} (l : List α) : alloc.vec.Vec α := if h : l.length ≤ Usize.max then .from l h else .new α
/-- The keys of links between honest parties are those of the empty secret. -/
def bareLinks (s : Session) (k : Links) : Links := { k with
  out := k.out.mapIdx fun j x => if Fair Y j then link Y.O s.sid s.me (j + 1) [] else x
  back := k.back.mapIdx fun j x => if Fair Y j ∧ k.heard[j]! = true then link Y.O s.sid (j + 1) s.me [] else x }
def bare (s : Session) (h : Held) : Held := { h with
  links := bareLinks (Y := Y) s h.links
  sieves := h.sieves.mapIdx fun j k => if Fair Y j ∧ (h.links.heard[j]! = true ∨ j + 1 = s.me) then sieve Y.O s.sid (j + 1) s.me [] else k }
def wiped (n : Notes Y) : Notes Y := { n with links := fun m => (n.links m).map ({ · with secret := [] }) }
variable (g : Group) (κ : Fin Y.U) (l : Party Y) (R : Fresh Y) (t : Kept Y)

/-- The string to seal, and the dealing under a seal, as in deals. -/
def drafted (x : Joined) (P : List ℕ) (keys : Keys) (pk : Bytes) (o : DealOut Y.G) : Bytes × (Option Bytes → Served Y) :=
  let O := Y.O; let s := x.session; let sh := s.shape; let n := g.s.n; let me := s.me
  let ct (m : Party Y) := keys.ciphertexts[m.val]!; let secret (m : Party Y) := keys.secrets[m.val]!
  let sent m := if ct m = [] ∨ m = l then [] else if g.Streams me (m + 1) then ct m
    else ct m ++ pack (if m ∈ Y.C then subVals (pointsIn o m) (.ofFn (R.stream m)) else .ofFn (R.stream m))
  let digests := ((List.ofFn fun b => List.ofFn (o.cm b)).take sh.keyLots).flatten
  let back := (List.ofFn fun b => if b.val < sh.keyLots then bodyBytes (o.bodies b).1 else padBytes (o.bodies b).2).flatten ++
    ((List.ofFn fun b => List.ofFn (R.hide b)).drop sh.keyLots).flatten
  let rootFor m := let k := sieve O s.sid me (m.val + 1) (secret m)
    if ct m = [] ∧ m ≠ l then zeros 48 else root O (if m ∈ Y.C then leaves O g sh k ((pointsIn o m).drop (sh.low g))
      else leaves (marked O (Link.leaves ⟨s.sid, [], [], secret m, R.grain m, R.leaf m⟩ l m)) g sh k [])
  let header := digestsDig O digests ++ backDig O back ++
    (List.ofFn fun m => if sent m = [] then zeros 64 else parcelDig O keys.digests[m.val]! (sent m)).flatten ++
    (List.ofFn rootFor).flatten ++ pack (atBases g me o.scores)
  let digest := headerDig O s.sid me header
  (Nilas.formatted (label "freshet/deal") digest, fun
  | none => plainly (.gone, some (.error .Signature)) t
  | some σ =>
    let own {α : Type} (u v : α) := (List.replicate n u).set (me - 1) v
    (.dealt ⟨s, x.seeds, x.keys, g.s.parties.map fun j => if j ∈ P then cut x.lives (64 * (j - 1)) 64 else zeros 64,
        ⟨own [] (.replicate (sh.low g) 0), own [] (.replicate (sh.high g) 0), own [] digests, own (zeros 64) digest,
          ⟨me, .ofFn fun m => link O s.sid me (m.val + 1) (secret m), .replicate n (zeros 98), .replicate n false⟩,
          own (zeros 98) (sieve O s.sid me me (secret l)), .replicate (g.s.f + 1) (.replicate (36 * sh.views) 0)⟩, own 1 0, .replicate n []⟩,
      some (.ok ((header ++ pk ++ σ ++ digests) :: back :: .ofFn sent, none)),
      some (o, fun m => if m ∉ Y.C then ([], []) else (secret m, if g.Streams me (m + 1) then pointsIn o m else .ofFn (R.stream m))),
      DealOut.got o, { t with out := update t.out κ (update (t.out κ) l (some o)) }))
/-- The key that a request shows for party j. -/
def shownKey (req : Bytes) (P : List ℕ) (j : ℕ) : Bytes := cut (req.drop g.s.n) (g.shownJoinLen * P.idxOf j + 64 * g.s.n) 1568
def dealsMasked (x : Joined) (req : Bytes) : Above Y (Served Y) :=
  match x.admit Y.O g req with
  | .error e => pure (plainly (.gone, some (.error e)) t)
  | .ok P => do
    let w ← keep (.send κ l x.session.sid fun m => if m.val + 1 ∈ P then some (shownKey g req P (m + 1)) else none)
    if ∃ m, w m = none then pure (plainly (.gone, some (.error .Malformed)) t) else do
    let some o ← up (ask κ l .deal) | pure (plainly (.gone, none) t)
    let _ ← up (ask κ l (.take l))
    let d := drafted g κ l R t x P ⟨g.s.parties.map fun j => if j ∈ P then keyDig Y.O (shownKey g req P j) else zeros 64,
      .ofFn fun m => ((w m).getD ([], [])).1, .ofFn fun m => ((w m).getD ([], [])).2⟩ x.once o
    d.2 <$> keep (.«seal» x.once d.1)
def joinsMasked (x : Greeted) (c : Ask) (lives : Bytes) : Above Y (Local × Told) :=
  match x.join Y.O g (shapeOf (Y.sh κ)) lives [] [] with
  | .error e => pure (.gone, some (.error e))
  | .ok z => if ¬ t.hall.Admits κ c (.joined z.1) then pure (.joined z.1, none) else do
    let w ← keep (.keys κ l (bytes (Y.lasting l).val ++ z.1.session.sid ++ le 1 x.me))
    let seeds := List.ofFn w; let ek i := if Fair Y (i - 1) then seeds[i - 1]! else Y.O.kemKey seeds[i - 1]!
    let keys := g.s.parties.flatMap fun i => if i = x.me then zeros 64 else keyDig Y.O (ek i)
    pure (.joined { z.1 with seeds := seeds, keys := keys },
      some (.ok ([(g.s.parties.filter (· ≠ x.me)).flatMap ek], stringOf g (l + 1) (joinBody Y.O z.1.session.sid x.me keys))))
/-- The tags on d that party l sends. -/
def tagsOut (k : Links) (d : Bytes) : Above Y Bytes := (fun w => (List.ofFn w).flatten) <$> each Y.s.n fun j =>
  if j = l then pure (zeros 32) else if j ∈ Y.C then pure (echoTag Y.O k.out[j.val]! d) else keep (.tag (κ, l, j) false d)
/-- The tag x on d from party j, under the key of the empty secret: true if the vault takes x, and else false. -/
def turned (k : Links) (b : Bool) (j : Party Y) (d x : Bytes) : Above Y Bytes :=
  if j ∉ Y.C ∧ j ≠ l ∧ k.heard[j.val]! = true then
    (fun ok => let y := tagOf Y.O b k.back[j.val]! d; if ok then y else y.map (· + 1)) <$> keep (.test (κ, j, l) b d x) else pure x
def tagsIn (k : Links) (d : Bytes) (tags : Slice U8) : Above Y (Slice U8) :=
  (fun w => if tags.val.length = 32 * Y.s.n then (vec (unbytes (List.ofFn w).flatten)).deref else tags) <$>
    each Y.s.n fun j => turned κ l k false j d (cut (bytes tags.val) (32 * j.val) 32)
def columnsIn (k : Links) (columns : Strings) : Above Y Strings :=
  (fun w => (vec (columns.val.mapIdx fun i c => ((partyAt Y (i + 1)).map fun j => vec (unbytes (w j))).getD c)).deref) <$> each Y.s.n fun j =>
    let c := (owned columns.val)[j.val]!; let y := c.take (c.length - 32)
    if j.val < columns.val.length then (y ++ ·) <$> turned κ l k true j y (c.drop (c.length - 32)) else pure []
/-- The reply with its first string replaced, if it is no refusal. -/
def Served.says (v : Served Y) (f : List Bytes → Above Y (List Bytes)) : Above Y (Served Y) :=
  match v.2.1 with | some (.ok (r, m)) => (fun r => (v.1, some (.ok (r, m)), v.2.2)) <$> f r | _ => pure v
/-- One call on a state without secrets. -/
def covers (x : Local) (c : Ask) : Above Y (Served Y) :=
  match x, c with
  | .idle, .hello => (fun k => plainly (k.elim (.gone, some (.error .Signature)) fun pk =>
      (.greeted ⟨g.mark, l + 1, keyDig Y.O pk, pk⟩, some (.ok ([keyDig Y.O pk], none)))) t) <$>
      keep (.life (bytes (Y.lasting l).val ++ g.m.hash ++ le 1 (l + 1)))
  | .greeted x, .join _ lives => (plainly · t) <$> joinsMasked g κ l t x c (bytes lives.val)
  | .joined x, .deal req => (forgedJoin g t x (bytes req.val)).elim (dealsMasked g κ l R t x (bytes req.val))
      fun e => pure (plainly (.gone, none) { t with forged := some e })
  | .dealt z, .take i front _ => do
      let front := bytes front.val; let a := g.headerLen
      let _ ← keep (.sealed (cut front a 2592) (Nilas.formatted (label "freshet/deal") (headerDig Y.O z.session.sid i.val (front.take a))) (cut front (a + 2592) 4627))
      (fun v => match v.1 with | .dealt y => (.dealt { y with held := bare (Y := Y) y.session y.held }, v.2) | _ => v) <$> up (serves g κ l R t x c)
  | .checked z, .echoDeal _ => up (serves g κ l R t x c) >>= fun v => match v.1 with
      | .echoed y => Served.says v fun _ => ([·]) <$> tagsOut κ l z.held.links y.deal | _ => pure v
  | .spared z, .echoPlan _ => up (serves g κ l R t x c) >>= fun v => match v.1 with
      | .planned y => Served.says v fun _ => ([·]) <$> tagsOut κ l z.earlier.held.links y.digest | _ => pure v
  | .echoed z, .spares tags => do
      let v ← up (serves g κ l R t x (.spares (← tagsIn κ l z.held.links z.deal tags)))
      Served.says v fun r => (fun w => r[0]! :: .ofFn w) <$> each Y.s.n fun j => let c := r[j.val + 1]!; let y := c.take (c.length - 32)
        if j ∈ Y.C ∨ c = [] then pure c else (y ++ ·) <$> keep (.tag (κ, l, j) true y)
  | .planned z, .open tags => do up (serves g κ l R t x (.open (← tagsIn κ l z.earlier.earlier.held.links z.digest tags)))
  | .opened z, .vouch req columns => do up (serves g κ l R t x (.vouch req (← columnsIn κ l z.links columns)))
  | _, _ => up (serves g κ l R t x c)
variable (a : Rho × Mat)
def masked (pub : Party Y → Bytes) : (x : Move Y) → Kept Y → Above Y (x.Reply × Kept Y)
  | .guess x, t => (·, t) <$> keep (.guess x)
  | .ask κ l c, t => match t.members with
    | some m => if t.Stopped ∨ l ∈ Y.C ∨ ¬ c.Fits then pure ((none, none), t) else do
      let R ← sample (Fresh.law Y)
      let g := Y.group m a; let x := t.hall.enter id .idle .gone κ l c
      let (x', r, more, got, t') ← covers g κ l R t x c
      if ¬ t.hall.Admits κ c x' then pure ((none, none), t) else
      let y := (r.bind (·.toOption)).getD ([], none)
      (fun said => ((said, more), { t' with
        hall := t.hall.leave id .gone κ l x' c
        notes := update t.notes κ (update (t.notes κ) l (wiped ((t.notes κ l).after g l R got x c x' y.1)))
        signed := y.2.toList.map (l, ·) ++ t.signed })) <$> up (signed (askSign l) r)
    | none => pure ((none, none), t)
  | y, t => up (relay a pub y t)
/-- The model's game with its tokens and the signers, on the model's tables. -/
def lower (k : Pairs Y) : (c : (Dealing.Move Y.G ⊕ Party Y × Bytes) ⊕ Call Y) → Dealing.State Y.G →
    User Y (Point Y.G) Point.Ans (Two (Two Dealing.Move.Reply fun _ => Bytes) Call.Reply c × Dealing.State Y.G)
  | .inl (.inl y), m => (Dealing.host a y m).via fun
    | .inl z => call (R := Two Point.Ans Call.Reply) (.inl z) | .inr e => pure (some (some e.2))
  | .inl (.inr (i, b)), m => (·, m) <$> sample (Y.sign (k i).2 b)
  | .inr x, m => (·, m) <$> call (R := Two Point.Ans Call.Reply) (.inr x)
/-- **The reduction to the vault.** It makes the identity keys, plays the model's game on the tables, and runs the adversary once. -/
def toVault (A : Adversary Y) : User Y (Point Y.G) Point.Ans Unit := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.s.n fun _ => sample Y.keygen
  discard (((A (a, fun j => (k j).1)).serve (masked a fun j => (k j).1) .start).serve (lower a k) .empty)

end Refine.Freshet.Whole.Links
