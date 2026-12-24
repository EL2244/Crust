import Refine.Freshet.Statement.Prepare.Game
import Freshet.Dealing.Statement.Joined
/-!
# The reductions from the game on the code

The reductions keep for each honest process the state of the specification with zeros in place of the points of honest dealers, run the steps on
it, and add what the model's game replies. They make the identity keys, and they stop at a forged join or notarize vote, or when two marks meet. They note a forged vouch at the end.
Each choice by chosen or epsilon acts on values that the reductions hold. It reads off a deal, a plan, a key or a card's parties, or gives the coefficients of a row.
The claims on these reductions stand in Prepare.Bounds.
-/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (sigOf)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}

/-! ## The steps of the specification as one function -/

def next {α : Type} (p : Local) (r : Except Spec.Abort α) (f : α → Local × List Bytes × Option Bytes) : Local × Told :=
  match r with | .ok y => ((f y).1, some (.ok (f y).2)) | .error e => (p, some (.error e))
/-- The string that FIPS 204 signs for a body of party i. -/
def stringOf (g : Group) (i : ℕ) (body : Bytes) : Bytes := Nilas.formatted [] (g.m.message i body)
def step (O : Oracles) (g : Group) (sh : Shape) (me : ℕ) (seed lasting : Bytes) : Local → Ask → Local × Told
  | .idle, .hello => next .gone (hello O g me seed lasting) fun y => (.greeted y.1, [y.2], none)
  | .greeted x, .join _ lives => next .gone (x.join O g sh (bytes lives.val) seed lasting) fun y => (.joined y.1, [y.2.1], stringOf g me y.2.2)
  | .joined x, .deal req => next .gone (x.deal O g (bytes req.val) seed lasting) fun y => (.dealt y.1, y.2.front :: y.2.back :: y.2.parcels, none)
  | .dealt x, .take i front pc => next (.dealt x) (x.take O g i.val (bytes front.val) (bytes pc.val)) fun y => (.dealt y.2, [le 1 y.1], none)
  | .dealt x, .check => (.checked x.check.1, some (.ok ([x.check.2], none)))
  | .checked x, .echoDeal req => next .gone (x.echo O g (bytes req.val)) fun y => (.echoed y.1, [y.2], none)
  | .echoed x, .spares tags => next .gone (x.spares O g (bytes tags.val)) fun y => (.spared y.1, y.2.1 :: y.2.2, none)
  | .spared x, .show dealers => next (.spared x) (x.show O g (bytes dealers.val)) fun y => (.spared x, [y], none)
  | .spared x, .echoPlan req => next .gone (x.echo O g (bytes req.val)) fun y => (.planned y.1, [y.2], none)
  | .planned x, .open tags => next .gone (x.open O g (bytes tags.val)) fun y => (.opened y.1, [y.2], none)
  | .opened x, .vouch req columns => next .gone (x.vouch O g (bytes req.val) (owned columns.val) seed lasting >>= fun y =>
      (y, ·) <$> load y.table y.holding) fun y => (.voter y.1.table y.2, [y.1.table.bytes], stringOf g me y.1.body)
  | .voter τ h, .notarize M => next (.voter τ h) (h.notarize O τ (bytes M.val)) fun y =>
      (.voter τ y.2, [y.1], stringOf g me (statement τ.tab (y.1.take 32) (bytes M.val)))
  | .voter τ h, .finalize M b => next (.voter τ h) (checkClaim O g.s g.m (bytes M.val) (bytes b.val) >>= h.finalize O τ (bytes M.val))
      fun y => (.voter τ y.2, [y.1], none)
  | .voter τ h, .pass final view => next (.voter τ h) (if final then h.passFinal τ view.val else h.pass τ view.val) fun y => (.voter τ y, [], none)
  | x, _ => (x, none)

/-! ## What the reductions keep -/

/-- The members, the processes and their notes; what the model showed of each honest dealing; the points of each party with the spares filled in;
for columns between honest parties the pad that gives the part of corrupt dealers, and this part; key vectors, offsets of rows and the votes sent;
the vouches, the signed strings, the first forged signature and a mark that two marks met. -/
structure Kept (Y : Setting) where
  (members : Option Members) (hall : Hall Y Local) (notes : Fin Y.U → Party Y → Notes Y) (out : Fin Y.U → Party Y → Option (DealOut Y.G))
  (filled : Fin Y.U → Party Y → List Vals) (pads parts : Fin Y.U → Party Y → Party Y → Vals)
  (keys : Fin Y.U → Party Y → Fin Y.K → Vec 6 Fq) (rows : Fin Y.U → Party Y → ℕ → ℕ → F → F)
  (sent : Fin Y.U → Party Y → Bool → ℕ → Option (Bytes × Bytes × Bytes)) (vouched : List (Fin Y.U × Party Y × Bytes))
  (signed : List (Party Y × Bytes)) (forged : Option (Party Y × Bytes × Bytes)) (met : Prop)
def Kept.start : Kept Y := ⟨none, ⟨fun _ _ => .idle, [], fun _ => none⟩, fun _ _ => .empty, fun _ _ => none, fun _ _ => [], fun _ _ _ => [],
  fun _ _ _ => [], fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => none, [], [], none, False⟩
def Kept.Stopped (t : Kept Y) : Prop := t.forged.isSome ∨ t.met
/-- The reductions make moves of the model's game, and have parties sign. -/
abbrev Below (Y : Setting) := Prog (Dealing.Move Y.G ⊕ Party Y × Bytes) (Two Dealing.Move.Reply fun _ => Bytes)
def move (x : Dealing.Move Y.G) : Below Y x.Reply := call (R := Two Dealing.Move.Reply fun _ => Bytes) (.inl x)
def ask (κ : Fin Y.U) (l : Party Y) (x : Dealing.Ask Y.G) : Below Y (Option x.Value) := move (.ask κ l x)
def askSign (i : Party Y) (m : Bytes) : Below Y Bytes := call (R := Two Dealing.Move.Reply fun _ => Bytes) (.inr (i, m))
instance (z : Point Y.G) : Nonempty z.Ans := ⟨(Point.law z).support_nonempty.choose⟩
def blank (Y : Setting) : Y.Table := fun _ => Classical.ofNonempty
/-- A table that holds the game's answers at the listed points too. -/
def fetch (T : Y.Table) (zs : List (Point Y.G)) : Below Y Y.Table :=
  zs.foldlM (fun T z => (fun y => update T z (y.getD (T z))) <$> move (.call z)) T
/-- What a step gives: state, reply, what a dealing shows, the value that the party keeps of a dealing, and the rest that is kept. -/
abbrev Served (Y : Setting) := Local × Told × More Y × Got Y × Kept Y
variable (g : Group) (κ : Fin Y.U) (l : Party Y) (R : Fresh Y) (t : Kept Y)
def plainly (y : Local × Told) (t : Kept Y) : Served Y := (y.1, y.2, none, 0, t)
/-- The step under the oracles O. -/
def under (O : Oracles) (x : Local) (c : Ask) : Local × Told :=
  step O g (shapeOf (Y.sh κ)) (l + 1) (.ofFn R.seed) (bytes (Y.lasting l).val) x c

/-! ## Dealings -/

/-- Both rows of points of a corrupt party. -/
def pointsIn (o : DealOut Y.G) (m : Party Y) : Vals := ((o.held m).bind fun h => (o.masks m).map fun k => lowOf h k ++ highOf h k).getD []
/-- A dealing from the game's reply. The fresh stream of a party is its parcel if it is honest, and the hiding bytes are the listed openings. -/
def deals (x : Joined) (req : Bytes) : Below Y (Served Y) :=
  let O := Y.O; let s := x.session; let sh := s.shape; let n := g.s.n; let me := s.me
  match (do let P ← x.admit O g req; pure (P, ← sealAll O g P (req.drop n) (.ofFn R.coins), ← oneTime O x.once) : Except Spec.Abort _) with
  | .error e => pure (plainly (.gone, some (.error e)) t)
  | .ok (P, keys, once) => do
    let some o ← ask κ l .deal | pure (plainly (.gone, none) t)
    let _ ← ask κ l (.take l)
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
    match O.sign 87 once.2 (Nilas.formatted (label "freshet/deal") digest) (fix 32 ((List.ofFn R.coins).drop (32 * n))) with
    | none => pure (plainly (.gone, some (.error .Signature)) t)
    | some σ =>
      let own {α : Type} (u v : α) := (List.replicate n u).set (me - 1) v
      pure (.dealt ⟨s, x.seeds, x.keys, g.s.parties.map fun j => if j ∈ P then cut x.lives (64 * (j - 1)) 64 else zeros 64,
          ⟨own [] (.replicate (sh.low g) 0), own [] (.replicate (sh.high g) 0), own [] digests, own (zeros 64) digest,
            ⟨me, .ofFn fun m => link O s.sid me (m.val + 1) (secret m), .replicate n (zeros 98), .replicate n false⟩,
            own (zeros 98) (sieve O s.sid me me (secret l)), .replicate (g.s.f + 1) (.replicate (36 * sh.views) 0)⟩, own 1 0, .replicate n []⟩,
        some (.ok ((header ++ once.1 ++ σ ++ digests) :: back :: .ofFn sent, none)),
        some (o, fun m => if m ∉ Y.C then ([], []) else (secret m, if g.Streams me (m + 1) then pointsIn o m else .ofFn (R.stream m))),
        DealOut.got o,
        { t with out := update t.out κ (update (t.out κ) l (some o)) })
/-- The first admitted join that passes for an honest party on a string that it has not signed. -/
def forgedJoin (x : Joined) (req : Bytes) : Option (Party Y × Bytes × Bytes) :=
  let P := (x.admit Y.O g req).toOption.getD []
  let b (j : Party Y) := stringOf g (j + 1) (joinBody Y.O x.session.sid (j + 1) ((shownJoin g req P j).take (64 * g.s.n)))
  ((List.finRange Y.s.n).find? fun j => j ∉ Y.C ∧ j.val + 1 ∈ P ∧ (j, b j) ∉ t.signed).map
    fun j => (j, b j, (shownJoin g req P j).drop (64 * g.s.n + 1568))
/-- An authentic dealing of an honest dealer counts as good, with zeros for its points. -/
def blind (x : Dealt) (j : Party Y) (front pc : Bytes) : Dealt :=
  let s := x.session; let h := x.held; let secret := Y.O.decaps x.seeds[j.val]! (pc.take 1568)
  { x with
    verdicts := x.verdicts.set j 0, complaints := x.complaints
    held := { h with
      low := h.low.set j (.replicate (s.shape.low g) 0), high := h.high.set j (.replicate (s.shape.high g) 0)
      digests := h.digests.set j (front.drop (g.headerLen + 7219)), headers := h.headers.set j (headerDig Y.O s.sid (j + 1) (front.take g.headerLen))
      sieves := h.sieves.set j (sieve Y.O s.sid (j + 1) s.me secret)
      links := { h.links with back := h.links.back.set j (link Y.O s.sid (j + 1) s.me secret), heard := h.links.heard.set j true } } }
def takes (x : Dealt) (c : Ask) (i : ℕ) (front pc : Bytes) : Below Y (Served Y) :=
  let y := under g κ l R Y.O (.dealt x) c; let note := t.notes κ l
  match partyAt Y i with
  | none => pure (plainly y t)
  | some j => if j ∈ Y.C then do
      let h := parcelHolding g note.sid j l pc note.seeds[j.val]!
      let T ← fetch (blank Y) [.salt κ j l, headerPoint g κ j front]
      let T ← fetch T [.root κ j l (T (.salt κ j l)) h.1 h.2, .weights κ j (T (headerPoint g κ j front))]
      let y := under g κ l R (marked Y.O (corruptMark g T κ j l note (cut x.keys (64 * j.val) 64) front pc)) (.dealt x) c
      let got := gotOf g T 0 κ l c
      if x.verdicts[j.val]! = 1 ∧ y.2 = some (.ok ([[0]], none)) then do
        let _ ← move (.submit κ j ⟨got.2, 0, 0, rootsIn front, fun _ => h.1, fun _ => h.2, got.1.2, front.take g.scoresAt⟩)
        let _ ← ask κ l (.give j)
      pure (y.1, y.2, none, got, t)
    else if x.verdicts[j.val]! = 1 ∧ ∃ v ≠ 1, y.2 = some (.ok ([[v]], none)) then do
      let _ ← ask κ l (.take j)
      pure (.dealt (blind g x j front pc), some (.ok ([[0]], none)), none, ((t.out κ j).map DealOut.got).getD 0, t)
    else pure (plainly y t)

/-! ## Spares, openings and the vouch -/

/-- The value at party l of the polynomial of degree f with the value v at zero and the values u at the corrupt parties. -/
def through (v : Op) (u : Party Y → Op) (l : Party Y) : Op := fun k =>
  let C := Y.C.sort (· ≤ ·)
  (blend (.ofFn v :: C.map fun c => .ofFn (u c)) (lagrange (0 :: points (C.map (·.val + 1))) (l.val + 1 : ℕ)) 0 17)[k.val]!
/-- The points of party l at the spares v of an honest dealer, and zeros elsewhere. -/
def spareHolding (o : DealOut Y.G) (v : Lot Y → Option (Pair × Op × Op)) : Dealing.Holding Y.G :=
  let held (c : Party Y) : Dealing.Holding Y.G := (o.held c).getD ⟨0, 0, 0, 0, 0, []⟩
  ⟨fun b => (v b).elim 0 fun y => through y.2.2 (fun c => (held c).seed b) l, fun b => (v b).elim 0 fun y => through y.2.1 (fun c => (held c).op b) l,
    0, 0, fun b => (v b).elim 0 fun y => Views.shareOf (St := Y.G.views) (modq y.1.1) (fun c => (held c.1).packed b) l, []⟩
def shows (x : DealEchoed) (c : Ask) (tags : Bytes) : Below Y (Served Y) :=
  match x.spares Y.O g tags with
  | .error e => pure (plainly (.gone, some (.error e)) t)
  | .ok (z, _) => do
    let v := (← ask κ l .spares).getD fun _ _ => none
    let fill (rows : List Vals) (part : Dealing.Holding Y.G → Vals) := List.ofFn fun i : Party Y =>
      if rows[i.val]! = [] then [] else (t.out κ i).elim rows[i.val]! fun o => part (spareHolding l o (v i))
    let x' := { x with held := { x.held with low := fill x.held.low (lowOf · 0), high := fill x.held.high (highOf · 0) } }
    let columns ← each Y.s.n fun j => if j = l ∨ j.val + 1 ∈ z.base then pure [] else do
      let w ← ask κ l (.columns j)
      let k := x.held.links.out[j.val]!
      let y := pack (if j ∈ Y.C then addVals (rowVals (w.join.getD 0)) (columnPad Y.O k (36 * Y.G.V)) else .ofFn (R.pad j))
      pure (y ++ stamp Y.O k y)
    let part (j : Party Y) := x.column g z.base (j + 1)
    pure (.spared z, some (.ok ((((under g κ l R Y.O (.echoed x') c).2.bind (·.toOption)).elim [] (·.1[0]!)) :: .ofFn columns, none)), none, 0,
      { t with
        filled := update t.filled κ (update (t.filled κ) l x'.held.high), parts := update t.parts κ (update (t.parts κ) l part)
        pads := update t.pads κ (update (t.pads κ) l fun j => subVals (.ofFn (R.pad j)) (part j)) })
/-- A reply of shares, with the values v added. -/
def plus (r : Bytes) (v : Vals) : Bytes := pack (addVals v ((unpack r v.length).toOption.getD []))
/-- Four values of the lock's field for each view. -/
def fieldsOf (v : Vals) (p : Fin Y.G.V) (k : Fin 4) : F := ofVals v (36 * p.val + 9 * k.val)
/-- The part of honest dealers in the column of the corrupt party c at party l. -/
def honestPart (base : List ℕ) (c : Party Y) : Vals :=
  blend (base.map fun b => (((partyAt Y b).bind (t.out κ)).bind (·.held c)).elim [] fun h => rowVals h.rows)
    (lagrange (points base) (l.val + 1 : ℕ)) 0 (36 * Y.G.V)
def vouches (x : Prepare.Opened) (c : Ask) (req : Bytes) (columns : List Bytes) : Below Y (Served Y) := do
  let note := t.notes κ l; let d := Y.s.f + 1; let O T pd := tabled g.a T κ note.sid [] pd
  let op (k j : ℕ) := opIn (cut req (51 * (k * d + j)) 51)
  let some π := note.plan | pure (plainly (.gone, none) t)
  let T ← fetch (blank Y) ((List.finRange Y.K).flatMap fun k => (List.finRange d).map fun j => .commit (κ, π.place (.inl k) j) (op k j))
  let keys := keyVectors (O T 0 fun _ _ => none) x req
  let T ← fetch T [.tab κ π keys]
  let pd : Dig := T (.tab κ π keys)
  let tb := x.digest ++ (x.session.shape.terms (List.ofFn fun k => (PK.of g.a (keys k)).encode).flatten).bytes ++ byteList x.base ++
    req.drop (51 * Y.K * d)
  let T ← fetch T [.g (.table (.ofFn pd ++ tb) (Y.G.ents κ (entriesIn Y tb)))]
  let O' := O T pd (padMark x.links.back fun j => some (if j ∈ Y.C then
    addVals (columnPad Y.O x.links.back[j.val]! (36 * Y.G.V)) (honestPart κ l t x.base j) else t.pads κ j l))
  let y := under g κ l R O' (.opened x) c
  let .voter τ h := y.1 | pure (plainly y t)
  if ∃ e ∈ t.vouched, e.1 ≠ κ ∧ e.2.2.take 64 = τ.tab then pure (plainly (.gone, none) { t with met := True }) else
  let _ ← each Y.K fun k => discard (ask κ l (.key k fun j => op k j))
  let _ ← ask κ l (.table (entriesIn Y tb) tb)
  let outside := l.val + 1 ∉ x.base; let own := fieldsOf (Y := Y) x.rows[0]!
  if outside then discard <| ask κ l (.decode (Finset.univ.filter fun j => j ≠ l ∧ (j ∈ Y.C ∨ (t.notes κ j).columns l ≠ []))
    fun j => if j ∈ Y.C then fieldsOf (honestPart κ l t x.base j) + own else own - fieldsOf (t.parts κ j l))
  let _ ← each Y.K fun k => discard (ask κ l (.vouch k))
  let rows := (x.decodeRows O' g columns (cut h.bytes 65 32)).toOption.getD []
  pure (y.1, y.2, none, 0, { t with
    keys := update t.keys κ (update (t.keys κ) l keys), vouched := (κ, l, τ.tab ++ τ.terms.bytes) :: t.vouched
    rows := update t.rows κ (update (t.rows κ) l fun p k z => if outside then
      Locks.evalRow (fun e : Fin d => ofVals rows[e.val]! (36 * p + 9 * k)) z - ofVals x.rows[0]! (36 * p + 9 * k) else 0) })

/-! ## Votes -/

/-- Check, spice, row and tags. -/
def ballotBytes (h : Holding) (final : Bool) (d chk : Bytes) (row : F → F) (tags : Party Y → Fin 10 → Fin 256) : Bytes :=
  chk ++ spice Y.O (cut h.bytes 65 32) final.toNat d ++
    encs (.ofFn (epsilon fun c : Fin (Y.s.f + 1) → F => ∀ y, Locks.evalRow c y = row y)) ++ (List.ofFn fun j => .ofFn (tags j)).flatten
/-- A vote on M at place p under the mark v. The mark may refuse it. A repeat gets the vote that was sent, a first vote comes from the model's
game, and a vote that passes the mark of another vote is a meeting. -/
def cast (τ : Table) (h : Holding) (final : Bool) (p : ℕ) (M v : Bytes) (first : Below Y (Option Bytes)) : Below Y (Served Y) :=
  match mark (if final then h.second else h.first) p v with
  | .error e => pure (plainly (.voter τ h, some (.error e)) t)
  | .ok marks =>
    let send (vote : Bytes) := plainly (.voter τ (if final then { h with second := marks } else { h with first := marks }),
      some (.ok ([vote], if final then none else some (stringOf g (l + 1) (statement τ.tab (vote.take 32) M)))))
    match t.sent κ l final p with
    | some u => pure (if (u.1, u.2.1) = (M, v) then send u.2.2 t else plainly (.gone, none) { t with met := True })
    | none => (fun w => send (w.getD []) { t with sent := update t.sent κ (update (t.sent κ) l (update (t.sent κ l) final
        (update (t.sent κ l final) p (some (M, v, w.getD []))))) }) <$> first
/-- A plain vote is kept as a vote on the empty message under the mark of ones. If it passes the mark of another vote, this is a meeting. -/
def passes (τ : Table) (final : Bool) (view : ℕ) (y : Local × Told) : Served Y :=
  match τ.terms.place view, y.2 with
  | .ok p, some (.ok _) => if ∀ u ∈ t.sent κ l final p, u = ([], plain, []) then plainly y { t with
      sent := update t.sent κ (update (t.sent κ) l (update (t.sent κ l) final (update (t.sent κ l final) p (some ([], plain, []))))) }
    else plainly (.gone, none) { t with met := True }
  | _, _ => plainly y t
/-- The first signature of a list that passes for an honest party on a string that it has not signed. -/
def forgedIn (list : Bytes) (who : List ℕ) (body : ℕ → Bytes) : Option (Party Y × Bytes × Bytes) :=
  let σ (j : Party Y) := signature Y.s list (who.idxOf (j.val + 1))
  ((List.finRange Y.s.n).find? fun j => j ∉ Y.C ∧ j.val + 1 ∈ who ∧ g.m.Signed Y.O (j + 1) (body (j + 1)) (σ j) ∧
    (j, stringOf g (j + 1) (body (j + 1))) ∉ t.signed).map fun j => (j, stringOf g (j + 1) (body (j + 1)), σ j)
def viewAt (p : ℕ) (f : Fin Y.G.V → Below Y (Option Bytes)) : Below Y (Option Bytes) := if h : p < Y.G.V then f ⟨p, h⟩ else pure none
def notarizes (τ : Table) (h : Holding) (M : Bytes) : Below Y (Served Y) :=
  match τ.placeOf M with
  | .error e => pure (plainly (.voter τ h, some (.error e)) t)
  | .ok p => do
    let T ← fetch (blank Y) [.g (.digest (τ.tab ++ M))]
    let d : Dig := T (.g (.digest (τ.tab ++ M)))
    let T ← fetch T [.g (.mult d)]
    let added z := Dealing.mix (G := Y.G) (T (.g (.mult d))) fun k => t.rows κ l p k z
    cast g κ l t τ h false p M (.ofFn d) (viewAt p fun v =>
      Option.map (fun w => ballotBytes h false (.ofFn d) (.ofFn w.chk) (w.row + added) w.tags) <$> ask κ l (.notarize v M))
def finalizes (τ : Table) (h : Holding) (M b : Bytes) : Below Y (Served Y) := do
  let O T := tabled g.a T κ [] [] 0 fun _ _ => none; let list := b.drop Y.s.claimLen
  let φ : Fin (Y.s.f + 1) → F := fun e => ((readElems (b.take Y.s.claimLen) 64 (Y.s.f + 1)).toOption.getD [])[e.val]!
  let T ← fetch (blank Y) [.g (.digest (b.take 64 ++ M))]
  let d : Dig := T (.g (.digest (b.take 64 ++ M)))
  let spot (j : Party Y) : Point Y.G := .g (.check d j (Locks.evalRow φ (Y.G.x j)))
  let T ← fetch T (.g (.salt d φ) :: List.ofFn spot)
  match checkClaim (O T) Y.s g.m M b with
  | .error e => pure (plainly (.voter τ h, some (.error e)) t)
  | .ok o =>
    let who := (signers Y.s Y.s.t list).getD []
    let chk (j : Party Y) : Fin 32 → Fin 256 := T (.g (.check d j (Locks.evalRow φ (Y.G.x j))))
    match forgedIn g t list who fun j => statement o.tab (((partyAt Y j).map fun j => .ofFn (chk j)).getD []) M with
    | some e => pure (plainly (.gone, none) { t with forged := some e })
    | none => do
      let p := Y.view M; let pk := τ.terms.keyFor p
      let T ← fetch T [.h pk]
      let x := take 64 (T (.h pk) : Out) ++ Nilas.formatted [] (o.salt ++ M)
      let T ← fetch T [.h x]
      let y := take 64 (T (.h x) : Out) ++ w1Encode (τ.entry p).w1
      let T ← fetch T [.h y]
      let T ← fetch T [.h (take 48 (T (.h y) : Out))]
      match o.challenge (O T) τ with
      | .error e => pure (plainly (.voter τ h, some (.error e)) t)
      | .ok ch => cast g κ l t τ h true p M ch.mu (viewAt p fun v => Option.map (fun w =>
          ballotBytes h true (.ofFn d) (.ofFn w.check) (w.row + t.rows κ l p 3) w.tags ++
            pack (addVals (.ofFn w.ct) (.ofFn (h.nonceShare τ p + scale ch.c (h.keyShare τ p))))) <$>
        ask κ l (.finalize v M φ (Finset.univ.filter fun j => j.val + 1 ∈ who) chk))

/-! ## The whole run -/

/-- One call on a state with zeros. -/
def serves (x : Local) (c : Ask) : Below Y (Served Y) :=
  let y := under g κ l R Y.O x c; let note := t.notes κ l
  match x, c, y with
  | .joined x, .deal req, _ => (forgedJoin g t x (bytes req.val)).elim (deals g κ l R t x (bytes req.val))
      fun e => pure (plainly (.gone, none) { t with forged := some e })
  | .dealt x, .take i front pc, _ => takes g κ l R t x c i.val (bytes front.val) (bytes pc.val)
  | .checked _, _, (.echoed z, _) => (fun _ => plainly y t) <$> (chosen (DealIs g z note.got)).elim (pure none) fun d => ask κ l (.echoDeal d)
  | .echoed x, .spares tags, _ => shows g κ l R t x c (bytes tags.val)
  | .spared x, .show _, _ => pure (plainly (.spared x, (under g κ l R
      (marked Y.O (.any ((List.finRange Y.s.n).filterMap fun j => ((t.notes κ j).links l).map (·.leaves j l))))
      (.spared { x with earlier := { x.earlier with held := { x.earlier.held with high := t.filled κ l } } }) c).2) t)
  | .spared _, _, (.planned z, _) => (fun _ => plainly y t) <$>
      (note.deal.bind fun d => chosen (PlanIs z d)).elim (pure none) fun π => ask κ l (.echoPlan π)
  | .planned x, _, (z, some (.ok (r, _))) => do
    let ops := (← ask κ l .openKeys).getD 0
    let masters := (← ask κ l .openMasters).getD 0
    pure (plainly (z, some (.ok ([plus r[0]! ((List.ofFn fun k => flat (ops k)).flatten ++
      x.plan.passing.flatMap fun i => .ofFn (((partyAt Y i).map masters).getD 0))], none))) t)
  | .opened x, .vouch req columns, _ => vouches g κ l R t x c (bytes req.val) (owned columns.val)
  | .voter τ h, .notarize M, _ => notarizes g κ l t τ h (bytes M.val)
  | .voter τ h, .finalize M b, _ => finalizes g κ l t τ h (bytes M.val) (bytes b.val)
  | .voter τ _, .pass final view, _ => pure (passes κ l t τ final view.val y)
  | _, _, _ => pure (plainly y t)
variable (a : Rho × Mat)
/-- One move of the adversary. After a forgery or a meeting, only the tables answer. -/
def relay (pub : Party Y → Bytes) : (x : Move Y) → Kept Y → Below Y (x.Reply × Kept Y)
  | .point z, t => if Callable z then (·, t) <$> move (.call z) else pure (none, t)
  | .parcel κ i l pc, t => match t.members with
    | some m => if i ∈ Y.C ∧ l ∉ Y.C ∧ (t.notes κ l).seeds ≠ [] then do
        let note := t.notes κ l; let h := parcelHolding (Y.group m a) note.sid i l pc note.seeds[i.val]!
        let T ← fetch (blank Y) [.salt κ i l]
        let T ← fetch T [.root κ i l (T (.salt κ i l)) h.1 h.2]
        pure (some (rootOf (Y.group m a) T κ i l note pc), t)
      else pure (none, t)
    | none => pure (none, t)
  | .enrol keys, t => pure <| if t.members = none ∧ ∀ i ∉ Y.C, keyAt (bytes keys.val) i = pub i then
      match newMembers Y.O Y.s (.ofFn Y.frame) (bytes keys.val) with
      | .ok m => (some (.ok []), { t with members := some m })
      | .error e => (some (.error e), t)
    else (none, t)
  | .sign i m, t => if ¬ t.Stopped ∧ i ∉ Y.C ∧ ¬ Reserved i m then
      (fun σ => (some σ, { t with signed := (i, m) :: t.signed })) <$> askSign i m else pure (none, t)
  | .guess _, t => pure ((), t)
  | .ask κ l c, t => match t.members with
    | some m => if t.Stopped ∨ l ∈ Y.C ∨ ¬ c.Fits then pure ((none, none), t) else do
      let R ← sample (Fresh.law Y)
      let g := Y.group m a; let x := t.hall.enter id .idle .gone κ l c
      let (x', r, more, got, t') ← serves g κ l R t x c
      if ¬ t.hall.Admits κ c x' then pure ((none, none), t) else
      let y := (r.bind (·.toOption)).getD ([], none)
      (fun said => ((said, more), { t' with
        hall := t.hall.leave id .gone κ l x' c, notes := update t.notes κ (update (t.notes κ) l ((t.notes κ l).after g l R got x c x' y.1))
        signed := y.2.toList.map (l, ·) ++ t.signed })) <$> signed (askSign l) r
    | none => pure ((none, none), t)
/-- The part of Accepts that reads no table. -/
def Formed (_ _ σ : Bytes) : Prop := σ.length = 3309 ∧ (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome
/-- The adversary's moves, the search for a forged vouch on its card, the test of the form of its finalization, and the forgery in the model's values: the key and the
token of an honest party that vouched for the card, beside the corrupt parties, in an order that chosen picks among several. E stands in for the parties if
the run has stopped, the card cannot be read, no honest party vouched for it, or the finalization fails the test of its form. The list on the card is not tested further. -/
def finish (pub : Party Y → Bytes) (E : Fin Y.G.D ↪ Party Y) (A : Adversary Y) : Below Y (Dealing.Forgery Y.G × Kept Y) := do
  let (o, t) ← (A (a, pub)).serve (relay a pub) .start
  let M := bytes o.M.val; let fin := bytes o.fin.val; let card := bytes o.card.val
  let out pk τ who v : Dealing.Forgery Y.G := ⟨pk, τ, who, v, M, fix 48 fin, sigOf (fin.drop 48)⟩
  let failed := out (PK.of a 0) [] E fun _ => none
  match t.members, readCard Y.s card with
  | some m, .ok (c, e) => if t.Stopped then pure (failed, t) else
    let list := card.drop e
    let t := { t with forged := forgedIn (Y.group m a) t list ((signers Y.s o.count.val list).getD []) fun _ => vouchBody m c.tab c.terms }
    match t.vouched.find? (·.2.2 = c.tab ++ c.terms.bytes), chosen fun k : Fin Y.K => k.val = Y.view M / Y.row.L ∧ c.Takes Formed M fin with
    | some (κ, j, _), some k => match chosen fun who : Fin Y.G.D ↪ Party Y => who 0 ≠ j ∧ ∀ i, i ∈ Set.range who ↔ i = j ∨ i ∈ Y.C with
      | some who => do
        let pk := PK.of a (t.keys κ j k); let τ := c.tab ++ zeros k
        let σ ← move (.sign j (pk.encode ++ τ))
        pure (out pk τ who fun n => if who n = j then σ.join else none, t)
      | none => pure (failed, t)
    | _, _ => pure (failed, t)
  | _, _ => pure (failed, t)
/-- **The reduction to the model's game.** It makes the identity keys and runs the adversary once. -/
def toModel (E : Fin Y.G.D ↪ Party Y) (A : Adversary Y) : Dealing.Adversary Y.G := fun i => do
  let k ← each Y.s.n fun _ => sample Y.keygen
  Prod.fst <$> (finish i.1 (fun j => (k j).1) E A).via fun
    | .inl y => call y
    | .inr (j, m) => sample (Y.sign (k j).2 m)
/-- The calls of a forger of identity keys, with the model's tables as oracles of its own. -/
abbrev Forging (Y : Setting) := Prog ((Bytes ⊕ Bytes) ⊕ Point Y.G) (Two (Two (fun _ => Out) fun _ => Option Bytes) Point.Ans)
/-- **The reduction to the identity key of party i.** It plays the model's game itself, and gives the forgery that the run notes. -/
def toForger (E : Fin Y.G.D ↪ Party Y) (A : Adversary Y) (i : Party Y) : Y.scheme.Forger (Bytes × Bytes) := fun pk => aside Point.law do
  let a ← sample (unif (Rho × Mat))
  let k ← each Y.s.n fun _ => sample Y.keygen
  let r ← (finish a (update (fun j => (k j).1) i pk) E A).serve (fun
    | .inl y, m => (Dealing.host a y m).via fun | .inl z => (call (Sum.inr z) : Forging Y _) | .inr e => pure (some (some e.2))
    | .inr (j, b), m => (·, m) <$> if j = i then (·.getD []) <$> (call (Sum.inl (Sum.inr b)) : Forging Y (Option Bytes))
        else sample (Y.sign (k j).2 b)) Dealing.State.empty
  pure ((r.1.2.forged.map (·.2)).getD ([], []))

end Refine.Freshet.Whole
