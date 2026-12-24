import Moulin.Enc
/-! One process as a function of the oracles: the party of Model.RO.RParty, with keys as bytes. -/
namespace Threshold.Moulin.Spec
open E2E E2E.RO Fields MM Classical
open MM.Share (groups)
noncomputable section

structure Ops where
  H : Bytes → Y
  ro : Call K → Big
  E : Env
/-- The value of a program over H. -/
def evalH {α : Type} [Inhabited α] (H : Bytes → Y) : Skel.Prog Bytes Y α → α
  | .ret a => a
  | .ask x k => evalH H (k (H x))
  | .coin .. => default
instance : Inhabited Y := ⟨fun _ => 0⟩

structure File where
  name : Y
  key : Key
  share : Vec
  pk : Place → Bytes
structure SP where
  p : Party
  hd : Head
  name : Option Y
  i : Place
  nonce : Y
  dk : Bytes
  cts : List (Place × Bytes × Bytes)
  sv : Bytes
  share : Vec
  pk : Place → Bytes
  rk : List (Place × Bytes) := []
  seeds : List Bytes := []
  rid : Option Y := none
  rc : List Y := []
  th : Y := fun _ => 0
  sk : Bytes := []
  round : Nat := 1
  ω : Om := zeroOm
  t : RunSt := .init
  dead : Bool := false
  cs : Option (List Common) := none
  out : Sec := Vec.nil.sec
  sent : Vec := .nil
  key : Option Key := none
  st : List FP := []
  wh : List Fq := []
  unused : List Nat := []
  phases : List RPhase := []
  psk : List Bytes := []
/-- The answer, the process after the step, and the stored share that it writes. -/
abbrev Res := RAns K × SP × Option File

variable (o : Ops) (U : Setup)
def pubH (c : PCall) : Y := (o.ro (.pub c)).y
def derive (k : Bytes) (c : KCall K) : Bytes := (o.ro (.key k c)).take c.len
def still (P : SP) : Res := (.quiet, P, none)
def refuse (P : SP) (j : Option Place := none) : Res :=
  (match j with | some j => if P.hd.kind = .batch then .complaint j else .quiet | none => .quiet, { P with dead := true }, none)
def onOk (P : SP) (v : Verdict) (k : (Place → Vec) → Res) : Res :=
  match v with | .drop => refuse P | .complain j => refuse P (some j) | .ok e => k e
def SP.at (P : SP) : At :=
  let R := U.par P.hd
  ⟨0, P.i, if P.hd.kind = .reshare then R.N else R.S, if P.hd.kind = .reshare then R.f' else R.f, fun _ => true, fun _ => true, ([], none)⟩

/-- Echo tags, and their tests. -/
def tag (P : SP) (th : Y) (nm : Tn) (a b j : Place) (x : Vec) : Bytes := (o.ro (.key (P.pk j) (.echo nm a b th x))).take 32
def mkTags (P : SP) (th : Y) (l : List (Tn × Place × Vec)) : List (Place × Bytes) := l.map fun x => (x.2.1, tag o P th x.1 P.i x.2.1 x.2.1 x.2.2)
def tagsFor (P : SP) (th : Y) (nm : Tn) (x : Place → Vec) : List (Place × Bytes) :=
  mkTags o P th (((P.at U).G.filter (· ≠ P.i)).map fun j => (nm, j, x j))
def checks (P : SP) (th : Y) (nm : Tn) (snd : List Place) (e : Place → Vec) (tags : Place → Bytes) (j : Place) : Bool :=
  decide (j ∈ snd ∧ j ≠ P.i ∧ tags j = tag o P th nm j P.i j (e j))
/-- The seal: view tags, hashes of the expected tags, and the message under the stream of their sum. -/
def plain (m : Inner) (keys : List Bytes) : Bytes := List.replicate 64 0 ++ keys.flatten ++ encM m
def tagHashes (P : SP) (y : Y) (w : Wt) (G : List Place) : List Bytes :=
  G.map fun j => (o.ro (.key (derive o (P.pk j) (.vtag j P.i y w)) (.thash y j P.i))).take 64
def sumKey (P : SP) (y : Y) (w : Wt) (G : List Place) : Bytes := sumOf (G.map fun j => derive o (P.pk j) (.vtag j P.i y w))
def sealed (P : SP) (y : Y) (w : Wt) (G H : List Place) (m : Inner) (keys : List Bytes) : RAns K :=
  .sealed (G.map fun j => (j, derive o (P.pk j) (.vtag P.i j y w))) (tagHashes o P y w H)
    (xorB (plain m keys) ((o.ro (.key (sumKey o P y w G) (.stream y P.i w))).take (plain m keys).length))
def Leaves (P : SP) : Prop :=
  (P.hd.kind = .reshare ∧ P.round = 5 ∧ P.i ∈ (U.par P.hd).S) ∨ (P.hd.kind = .batch ∧ P.round = (U.par P.hd).k + 7 ∧ P.i ∉ (U.par P.hd).S)
def emit (P : SP) (m : Inner) (keys : List Bytes := []) (file : Option File := none) : Res :=
  let G := peers U P.hd P.i (P.round + 1)
  (sealed o P P.th false G (if Leaves U P then G else []) m keys, { P with sk := sumKey o P P.th false G, round := P.round + 1 }, file)
/-- The own hash in the list, then the sum. k takes the common part with its list, and the next th. -/
def receive (P : SP) (x : RReply) (sum : Bytes) (rc : List Y) (k : Common → Y → Res) : Res :=
  let pl := listed U P.hd P.round
  if ¬ (rc.length = pl.length ∧ rc[pl.idxOf P.i]? = some (o.ro (.key [] (.rcpt (.later { x.x.prv with ok := fun _ => false } x.tags) sum))).y ∧
      sum = if P.round = 2 then [] else P.sk) then refuse P
  else k { x.x.com with aux := [rc] } (pubH o (.view P.th { x.x.com with aux := [rc] }))
def close (P : SP) (rid : Y) : Res :=
  let G := (U.par P.hd).places.filter (· ≠ P.i)
  if ¬ (P.hd.kind = .batch ∧ ¬ P.t.dead P.i ∧ (P.t.tr P.i).length < (U.par P.hd).k + 6) then still P
  else (sealed o P rid true G G ({}, []) (P.seeds ++ P.rk.map (·.2)), { P with dead := true }, none)
def handed (P : SP) (tags : Place → Bytes) : Res :=
  if ¬ (P.hd.kind = .batch ∧ 3 ≤ P.round ∧ ¬ P.t.dead P.i ∧ (P.cs.getD []).length < (U.par P.hd).k + 9 ∧
      (P.i ∈ (U.par P.hd).S ∨ P.round < (U.par P.hd).k + 8)) then still P
  else refuse P ((peers U P.hd P.i P.round).find? fun j => tags j ≠ derive o (P.pk j) (.vtag j P.i P.th false))
def echoIn (P : SP) (th : Y) (nm : Tn) (sent : Vec) (len : Nat × Nat) (x : RReply) (k : (Place → Vec) → Res) : Res :=
  if ¬ Clean (P.at U).G x.x.com then refuse P else
  onOk P ((P.at U).echo [] nm sent len (· = .none) ⟨x.x.com, { x.x.prv with ok := checks o P th nm (P.at U).G x.x.com.ents x.tags }⟩) k
def spreadIn (P : SP) (th : Y) (nm : Tn) (sent : Vec) (x : RReply) (k : (Place → Vec) → Res) : Res :=
  if ¬ Clean [] x.x.com then refuse P else
  onOk P ((P.at U).spread [] nm sent ⟨x.x.com, { x.x.prv with ok := checks o P th nm (P.at U).G x.x.prv.sym x.tags }⟩) k

def write (P : SP) (k : Key) (d : Vec) : Res :=
  emit o U { P with sent := .nil, key := some k } ({}, tagsFor o U P P.th .stored fun _ => .nil) []
    (some ⟨P.th, k, stored P.hd.kind P.out d, fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j⟩)
def passed (P : SP) (cs : List Common) (first : Vec) : Res :=
  match P.hd.kind with
  | .keygen => emit o U { P with sent := first } ({ sum := first }, [])
  | .batch => let v := form o.E P.out P.share.sec (.load (rhoAt P.hd.kh) P.hd.K)
    emit o U { P with sent := v } ({ ent := v }, tagsFor o U P P.th .load (syms (U.par P.hd).f v))
  | .reshare => match P.hd.kh with
    | some k => write o U P k (cs.getD 2 .nil).sum
    | none => still P
def last (P : SP) (x : RReply) (sum : Bytes) (rc : List Y) : Res :=
  receive o U P x sum rc fun _ _ => echoIn o U P P.th .stored P.sent (0, 0) x fun _ =>
    match P.key with
    | some k => (.report P.p.1 P.th k P.name, { P with dead := true }, none)
    | none => still P
def keygen (P : SP) (rid : Y) (cs : List Common) (x : RReply) (sum : Bytes) (rc : List Y) : Res :=
  let a := P.at U; let g := groups a.f 2048; let fm := form o.E P.out P.share.sec
  if 26 ≤ cs.length then last o U P x sum rc else
  receive o U P x sum rc fun c th =>
  let go := fun (c : Common) (v : Vec) (nm : Tn) (y : Place → Vec) =>
    let P' := { P with cs := some (cs ++ [c]), th := th, sent := v }
    emit o U P' ({ ent := v }, tagsFor o U P' th nm y)
  if cs.length = 22 then
    if ¬ (c.sum.Len (3926, 3926) ∧ c.word = .none ∧ Clean [] c) then refuse P else go c (fm .seed) .omega fun _ => fm .seed
  else if cs.length = 23 then
    echoIn o U P P.th .omega P.sent (12, 0) x fun e =>
      let sd := (valV a.G e (12, 0)).p
      let w := fm (.tz (rhoOf sd) (cs.getD 22 .nil).sum)
      go { c with word := .tie ((List.range 86).map fun l => tab 3840 fun n => (((o.ro (.pub (.tie rid sd l))).byte n % 16 : Nat) : Int) - 8) }
        w .Tz (syms a.f w)
  else if cs.length = 24 then
    spreadIn o U P P.th .Tz P.sent x fun e =>
      let v := fm (.tee (tieOf (cs.getD 23 .nil).word)); let v' : Vec := ⟨v.p, (valV a.G e (0, g)).q ++ v.q⟩
      go c v' .T fun _ => v'
  else
    echoIn o U P P.th .T P.sent (88, g + 86) x fun e =>
      let tt := readLong ptQ a.f a.G (fun j => (e j).q) 2048; let z := valV a.G e (88, g + 86); let d := (cs.getD 22 .nil).sum
      if ¬ KeyTie ⟨z.p, z.q.drop g⟩ d (tieOf (cs.getD 23 .nil).word) then refuse P
      else let ρ := rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p
        write o U { P with cs := some (cs ++ [bare c]), th := th } ⟨ρ, moveT (o.E.xa ρ) tt (dOf d)⟩ d
def batch (P : SP) (cs : List Common) (x : RReply) (sum : Bytes) (rc : List Y) : Res :=
  let a := P.at U; let g := groups a.f 3840; let gq := groups a.f (2048 * P.hd.K)
  if (U.par P.hd).k + 9 ≤ cs.length then still P else
  receive o U P x sum rc fun c th =>
  if cs.length = (U.par P.hd).k + 7 then
    spreadIn o U P P.th .load P.sent x fun e =>
      let v := valV a.G e (g, gq); let P' := { P with cs := some (cs ++ [c]), th := th, sent := v }
      emit o U P' ({ ent := v }, tagsFor o U P' th .loaded fun _ => v)
  else
    echoIn o U P P.th .loaded P.sent (g, gq) x fun e =>
      still { P with
        cs := some (cs ++ [bare c]), th := th, st := readLong ptP a.f a.G (fun j => (e j).p) 3840
        wh := readLong ptQ a.f a.G (fun j => (e j).q) (2048 * P.hd.K), unused := (U.par P.hd).codes cs, psk := [] }

/-- The request, with the masks ms. own: the call is an approval. M' does not start with 255; call refuses the empty M'. -/
def begin (P : SP) (cs : List Common) (k : Key) (own : Bool) (ms : Bytes) (I : List Nat) (M : Bytes) : Res :=
  if ¬ (M.head? ≠ some 255 ∧ (own ↔ P.i ∈ inMask ms 16) ∧ P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 9 ∧ Shape I ∧
    (∀ t ∈ I, t ∈ P.unused) ∧ Masks U P.hd P.i ms) then still P else
  let th := pubH o (.sign P.th I (ms ++ M)); let th' := pubH o (.view th .nil); let v := form o.E P.out P.share.sec (.psi I M)
  let sk := sumKey o P th none (bound U P.hd P.i ms); let m := plain ({ ent := v }, tagsFor o U P th' .wListed fun _ => v) []
  (.sealed ((mates U P.hd P.i).map fun j => (j, derive o (P.pk j) (.vtag P.i j th none))) []
      (xorB m ((o.ro (.key sk (.stream th P.i none))).take m.length)), { P with
    unused := P.unused.filter (· ∉ I), psk := P.psk ++ [sk]
    phases := P.phases ++ [{ I := I, ms := ms, M := M, μ := evalH o.H (muProg k M), th1 := th, th := th' }] }, none)
def opening (P : SP) (φ : RPhase) (tags : Place → Bytes) : Res :=
  let L := (mates U P.hd P.i).filter fun j => tags j = derive o (P.pk j) (.vtag j P.i φ.th1 none)
  if φ.r ≠ 1 then still P
  else (.said (maskOf L :: if Wide U P.hd P.i φ.ms L then [sumKey o P φ.th1 none (bound U P.hd P.i φ.ms)] else []), P, none)
/-- The two replies of a phase. A failed test, or the lack of a pair, changes nothing. -/
def online (P : SP) (cs : List Common) (k : Key) (t : Nat) (φ : RPhase) (x : RReply) (sum : Bytes) (lk : Nat) : Res :=
  let R := U.par P.hd; let e := x.x.com.ents; let fm := form o.E P.out P.share.sec
  let set := fun (ψ : RPhase) => { P with phases := P.phases.set t ψ }
  if φ.r = 1 then
    if ¬ (sum = P.psk.getD t [] ∧ Counted R P.i (fm (.psi φ.I φ.M)) 10 x.x.com (checks o P φ.th .wListed R.S e x.tags)) then still P else
    match evalH o.H (picksOf o.E (o.E.xa k.ρ) R cs P.wh φ.μ (valV R.S e (10, 0)).p φ.I) with
    | none => (.msg {} [] [], P, none)
    | some L => let v := fm (.v P.st φ.I (withKits φ.I (R.kits cs φ.I) L)); let th := pubH o (.view φ.th (bare x.x.com))
      (.msg { ent := v } (tagsFor o U P th (.gv L) fun _ => v) [], set { φ with th := th, r := 2, sent := v, picks := L }, none)
  else if φ.r = 2 then
    if ¬ Counted R P.i φ.sent (2 * (nonces φ.I).length) x.x.com (checks o P φ.th (.gv φ.picks) R.S e x.tags) then still P else
    let L := R.opens cs φ.I e
    (.msg { ent := fm (.row (R.partySlot P.i) φ.I L) } []
      ((shuts (R.partySlot P.i) φ.I L φ.picks).map fun y => sent lk y (evalH o.H (shut P.out P.share.sec φ.I y))), set { φ with r := 3 }, none)
  else still P
/-- Zeros for a true term, a ticket for a false one. -/
def check (P : SP) (rid : Y) (φ : RPhase) (j : Nat) (ys : List FP) : Res :=
  if ¬ (φ.r = 3 ∧ j < (nonces φ.I).length) then still P else
  (.said [(mates U P.hd P.i).zipIdx.flatMap fun x => if TermOk P.out (phNo φ.I) j x.1 (slot11 ys x.2) then List.replicate 32 0 else
    (o.ro (.key (P.pk x.1) (ticketCall rid P.i x.1 (phNo φ.I) j (slot11 ys x.2)))).take 32], P, none)
/-- The key x of challenge g returns the later nonces and ends the phase. A false key ends the process. -/
def free (P : SP) (t : Nat) (φ : RPhase) (g : Nat) (bit : Bool) (x : List FP) : Res :=
  let ph := P.phases.set t { φ with over := true }
  if 2 * (nonces φ.I).length ≤ g then still { P with phases := ph }
  else if φ.r ≠ 3 then still P
  else if x = keyOf P.out (phNo φ.I) g then
    (.msg {} [] (if bit then [evalH o.H (shut P.out P.share.sec φ.I (.encResp g (φ.picks.getD g 0)))] else []),
      { P with phases := ph, unused := returns (P.phases.flatMap (·.I)) P.unused φ.I g }, none)
  else refuse P

/-- All streams of place i in the run rid. -/
def fetch (R : Par) (i : Place) (rid : Y) (pk : Place → Bytes) (rk : List (Place × Bytes)) : Strm :=
  let calls : List (Bytes × Lab × Place × Place) :=
    rk.flatMap (fun x => (laneLabels.flatMap fun l => [(x.2, l, i, x.1), (x.2, l, x.1, i)]) ++
      padLabels.map fun l => (x.2, l, lo i x.1, hi i x.1)) ++
    if i ∈ R.S then (R.S.filter (· ≠ i)).map fun j => (pk j, .late, lo i j, hi i j) else []
  let one := fun (m : Bool) (l : Lab) (a b : Place) => (calls.find? fun c => c.2 = (l, a, b)).map fun c =>
    o.ro (.key c.1 (if l = .late then .late rid a b m else .strm l a b m))
  ⟨fun l a b n => match one false l a b with | some x => if h : n < 2 ^ 22 then x.2.1 ⟨n, h⟩ else 0 | none => 0,
   fun l a b n => match one true l a b with | some x => if h : n < 2 ^ 22 then x.2.2.1 ⟨n, h⟩ else 0 | none => 0⟩
/-- The pairwise key from the own secret a and the received secret b. -/
def pairKey (a b : Bytes) (i j : Place) (cx : Nat ⊕ Y) (l h : Bytes) : Bytes :=
  xorB ((o.ro (.key a (.pair i j cx l h))).take 64) ((o.ro (.key b (.pair j i cx l h))).take 64)
def first (P : SP) (ns : Place → Y) (cts : Place → Bytes) (rc : List Y) : Res :=
  let R := U.par P.hd; let nl := R.places.map ns
  if ¬ (rc.length = R.places.length ∧ rc[R.places.idxOf P.i]? = some (o.ro (.key [] (.rcpt (.cts (P.cts.map fun x => cts x.1)) []))).y ∧
    ns P.i = P.nonce) then refuse P else
  let rid := pubH o (.rid P.hd P.name nl); let th := pubH o (.first rid nl rc)
  let cx : Nat ⊕ Y := if P.hd.kind = .keygen then .inl P.hd.desc else .inr (pubH o (.task P.hd P.name))
  let new := P.cts.map fun x => (x.1, pairKey o x.2.2 (bytesOf (K.dec P.dk (cts x.1))) P.i x.1 cx
    (if P.i < x.1 then x.2.1 else cts x.1) (if P.i < x.1 then cts x.1 else x.2.1))
  let pk := fun j => ((new.find? fun x => x.1 = j).map (·.2)).getD (P.pk j)
  let rk := (partners R P.i).map fun j => (j, derive o (pk j) (.run rid (lo P.i j) (hi P.i j)))
  let seeds := (if P.hd.kind = .batch ∧ P.i ∈ R.D then List.range (nPairs R) else []).map fun c => derive o P.sv (.seed th P.i c)
  let hs := seeds.zipIdx.map (fun c => (o.ro (.key c.1 (.seedHash P.nonce P.i c.2))).take 192) ++
    (if P.hd.kind = .batch then rk else []).map fun x => (o.ro (.key x.2 (.rkHash rid (lo P.i x.1) (hi P.i x.1)))).take 192
  let r := (alone R P.i).step P.ω P.t (.join P.i ⟨fun _ => true, fetch o R P.i rid pk rk, P.share⟩)
  match r.1 with
  | .msg m => (.msg m [] hs, { P with pk := pk, rk := rk, seeds := seeds, rid := some rid, rc := rc, th := th, round := 2, t := r.2 }, none)
  | _ => still P
def newOm (P : SP) (rid th : Y) (r : Nat) (wd : Word) : Om :=
  if P.hd.kind = Kind.keygen ∧ r = 21 then omOf [o.ro (.key (derive o P.sv (.seed th P.i 0)) .wide)]
  else match wd with
    | .salt b => if P.hd.kind = Kind.batch ∧ r = 0 then omOf (P.seeds.zipIdx.map fun c => o.ro (.key c.1 (.dither rid b P.i c.2))) else P.ω
    | _ => P.ω
def innerWord (R : Par) (P : SP) (rid : Y) (r : Nat) : Word → Word
  | .salt b => if P.hd.kind = Kind.batch ∧ r = 1 then auditOf (nAud R) (nPairs R) b (o.ro (.pub (.audit rid b))).byte else .salt b
  | w => w
def runChecks (R : Par) (P : SP) (r : Nat) (x : RReply) : Place → Bool :=
  match R.lst r with
  | some ⟨some nm, snd, rcv, _⟩ => if P.i ∈ rcv then checks o P P.th nm snd x.x.com.ents x.tags else fun _ => false
  | _ => fun _ => false
def innerCom (P : SP) (r : Nat) (c : Common) (wd : Word) : Common :=
  { c with word := wd, aux := if r = 0 then P.rc :: c.aux else if P.hd.kind = .reshare ∧ r = 4 then [] else c.aux }
def run (P : SP) (rid : Y) (x : RReply) (sum : Bytes) (rc : List Y) : Res :=
  let R := U.par P.hd; let r := (P.t.tr P.i).length
  if P.t.dead P.i ∨ R.stop P.i ≤ r then still P else
  receive o U P x sum rc fun c th =>
  if ¬ (Word.outer c.word ∧ Clean (((R.lst r).map (·.snd)).getD []) c) then refuse P else
  let ω := newOm o P rid th r c.word
  let y := (alone R P.i).step ω P.t (.reply P.i ⟨innerCom P r c (innerWord o R P rid r c.word), { x.x.prv with ok := runChecks o R P r x }⟩)
  match y.1 with
  | .msg m => emit o U { P with th := th, ω := ω, t := y.2 } ({ m with seeds := [] },
      mkTags o P th ((y.2.tags.take (y.2.tags.length - P.t.tags.length)).map fun g : Tag => (g.nm, g.j, g.x)))
      (if m.seeds = [] then [] else (audOf R ((y.2.tr P.i).map Reply.com)).map fun c => P.seeds.getD c [])
  | .pass z cs first => passed o U { P with th := th, t := y.2, cs := some cs, out := z } cs first
  | .complaint j => (.complaint j, { P with t := y.2 }, none)
  | _ => still { P with t := y.2 }
def reply (P : SP) (x : RReply) (sum : Bytes) (rc : List Y) : Res :=
  match P.rid, P.cs with
  | some rid, none => run o U P rid x sum rc
  | some rid, some cs => (match P.hd.kind with
    | .keygen => keygen o U P rid cs x sum rc
    | .batch => batch o U P cs x sum rc
    | .reshare => last o U P x sum rc)
  | _, _ => still P
/-- The draw and round 1. eks gives the key of each place, and old the loaded stored share. -/
def hello (p : Party) (hd : Head) (name : Option Y) (per : Nat) (seed : Y) (ek dk hedge : Bytes) (eks : Place → Bytes)
    (old : Option File) : RAns K × SP :=
  let R := U.par hd; let nw := decide (hd.kind = .reshare ∧ p.1 = hd.newDesc); let i := if nw then newId p.2 else oldId p.2
  let dr := derive o hedge (.draw hd.byte nw per seed); let sv := derive o dr (.sv ek per)
  let cts := (keyPlaces R i).map fun j =>
    let x := encI (eks j) (coinsOf (o.ro (.key sv (.coins (hd, name) i j (eks j))))); (j, x.1, bytesOf x.2)
  let nonce := (o.ro (.key dr (.nonce ek per))).y
  (.hello nonce (cts.map fun x => (x.1, x.2.1)), {
    p := p, hd := hd, name := name, i := i, nonce := nonce, dk := dk, cts := cts, sv := sv
    share := if i ∈ R.S then (old.map (·.share)).getD .nil else .nil, pk := (old.map (·.pk)).getD fun _ => [] })
end
end Threshold.Moulin.Spec
