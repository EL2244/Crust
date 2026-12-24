import Model.RO.Hear
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel E2E
open MM.Share (groups)
variable {K : Kem1}

abbrev RP (K : Kem1) := BP K (RAns K × RWorld K)
def RWorld.put (s : RWorld K) (h : Nat) (P : RProc K) : RWorld K := { s with procs := s.procs.set h P }
def still (s : RWorld K) : RP K := .ret (.quiet, s)
def rrefuse (s : RWorld K) (h : Nat) (P : RProc K) (j : Option Id := none) : RP K :=
  .ret (match j with | some j => if P.hd.kind = .batch then .complaint j else .quiet | none => .quiet, s.put h { P with dead := true })
def ronOk (s : RWorld K) (h : Nat) (P : RProc K) (v : Verdict) (k : (Id → Vec) → RP K) : RP K :=
  match v with | .drop => rrefuse s h P none | .complain j => rrefuse s h P (some j) | .ok e => k e
/-- A common part holds entries of the senders only. -/
def Clean (snd : List Id) (c : Common) : Prop := ∀ j, j ∉ snd → c.ents j = .nil

section
variable (U : Setup) (cap : Caps) (E : Env)
/-- The round among S (or the new parties), with each verdict on a tag taken from the party's own test. -/
def RProc.at (P : RProc K) : At :=
  let R := U.par P.hd
  ⟨0, P.i, if P.hd.kind = .reshare then R.N else R.S, if P.hd.kind = .reshare then R.f' else R.f, fun _ => true, fun _ => true, ([], none)⟩
/-- Echo tags on x j for each other party of the round. -/
def tagsFor (P : RProc K) (th : Y) (nm : Tn) (x : Id → Vec) : BP K (List (Id × Bytes)) :=
  mkTags P.pk P.i th (((P.at U).G.filter (· ≠ P.i)).map fun j => (nm, j, x j))

/-- specs/moulin-majority-bytes.md, section 11: the list holds a hash for each place of the run by rising place (only the holders, after round 18 of a packed batch).
The echo locked of a batch is round k + 8. The reply to this round still lists all places (sum_j is formed also for a place that
has sent its last message). -/
def listed (hd : Head) (round : Nat) : List Id :=
  if hd.kind = .batch ∧ (U.par hd).k + 8 < round then (U.par hd).S else (U.par hd).places
/-- Let G be all places of the round. These are the holders alone after round 18 of a packed batch, and the new parties alone in
round 7 of a resharing, without i. -/
def peers (hd : Head) (i : Id) (round : Nat) : List Id :=
  (if hd.kind = .reshare ∧ round = 7 then (U.par hd).N else listed U hd round).filter (· ≠ i)
/-- Only in a last message, 64 bytes of XOF(sealed tag hash; th, num(j), num(i), a_ji) for each other j ∈ G. -/
def tagHashes (P : RProc K) (y : Y) (w : Wt) (G : List Id) : BP K (List Bytes) :=
  each (fun j => (getH (.derive (P.pk j) (.vtag j P.i y w))).bind fun a => (getBig (.eval a (.thash y j P.i))).map (·.take 64)) G
/-- The tags for G, the sum of the expected tags, and the message under its stream. -/
def wrap (P : RProc K) (y : Y) (w : Wt) (G : List Id) (m : Inner) (hs : List Nat) : BP K (List (Id × Bytes) × Nat × Bytes) :=
  (each (fun j => (getBig (.eval (P.pk j) (.vtag P.i j y w))).map fun b : Big => (j, b.take 64)) G).bind fun vt =>
  (getH (.vkey y P.i w (G.map fun j => (j, P.pk j)))).bind fun sk => (getBytes (.seal sk y P.i w m hs)).map fun c => (vt, sk, c)
/-- specs/moulin-majority-bytes.md, section 11, item 5: last messages are the echo locked of a party that is no holder, round 6 at an old party of a
resharing, and a disclosure. P is about to send such a message, other than a disclosure. -/
def Leaves (P : RProc K) : Prop :=
  (P.hd.kind = .reshare ∧ P.round = 5 ∧ P.i ∈ (U.par P.hd).S) ∨
    (P.hd.kind = .batch ∧ P.round = (U.par P.hd).k + 7 ∧ P.i ∉ (U.par P.hd).S)
/-- P, which holds th, sends the message of its next round (round 3 or later). -/
noncomputable def emit (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (m : Inner) (hs : List Nat := []) : RP K :=
  let G := peers U P.hd P.i (P.round + 1)
  (tagHashes P P.th false (if Leaves U P then G else [])).bind fun hh =>
  (wrap P P.th false G m hs).map fun r =>
    (.sealed r.1 hh r.2.2, { s.put h { P with sk := r.2.1, round := P.round + 1 } with
      log := .tagged P.hd rid P.i (P.round + 1) P.th :: s.log })
/-- A party tests its own hash, then the sum, and then the inner reply. k takes the common part with its list, and the next th. -/
noncomputable def receive (s : RWorld K) (h : Nat) (P : RProc K) (x : RReply) (sum : Bytes) (rc : List Y) (k : Common → Y → RP K) : RP K :=
  let pl := listed U P.hd P.round
  (getBig (.ro (.key [] (.rcpt (.later { x.x.prv with ok := fun _ => false } x.tags) sum)))).bind fun z =>
  Prog.bind (if P.round = 2 then Prog.ret (decide (sum = [])) else getBit (K := K) (.sum P.sk sum)) fun ok =>
  if ¬ (rc.length = pl.length ∧ rc[pl.idxOf P.i]? = some z.y ∧ ok) then rrefuse s h P else
  (hashP (.view P.th { x.x.com with aux := [rc] })).bind fun th => k { x.x.com with aux := [rc] } th
/-- End (item 4): tags on failed among all places of the task, and all seeds and run keys under the stream. -/
noncomputable def rfin (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) : RP K :=
  let G := (U.par P.hd).places.filter (· ≠ P.i)
  if ¬ (P.hd.kind = .batch ∧ ¬ P.t.dead P.i ∧ (P.t.tr P.i).length < (U.par P.hd).k + 6) then still s else
  (tagHashes P rid true G).bind fun hh => (wrap P rid true G ({}, []) (P.seeds ++ P.rk.map (·.2))).map fun r =>
    (.sealed r.1 hh r.2.2, { s.put h { P with dead := true } with log := .failed P.hd rid P.i :: s.log })
/-- Handed tags (item 5; specs/moulin-majority-bytes.md, section 11, item 6), in place of the reply to a wrapped message of a batch. -/
noncomputable def rhanded (s : RWorld K) (h : Nat) (P : RProc K) (tags : Id → Bytes) : RP K :=
  let G := peers U P.hd P.i P.round
  if ¬ (P.hd.kind = .batch ∧ 3 ≤ P.round ∧ ¬ P.t.dead P.i ∧ (P.cs.getD []).length < (U.par P.hd).k + 9 ∧
      (P.i ∈ (U.par P.hd).S ∨ P.round < (U.par P.hd).k + 8)) then still s else
  (each (fun j => getBit (.check (P.pk j) (.vtag j P.i P.th false) 64 (tags j))) G).bind fun bs =>
    rrefuse s h P (((G.zip bs).find? fun x => !x.2).map (·.1))

/-- Form, Own, Auth and Fit on an Echo or a Spread. k takes the entries and the private part with the verdicts on tags. -/
noncomputable def echoIn (s : RWorld K) (h : Nat) (P : RProc K) (th : Y) (nm : Tn) (sent : Vec) (len : Nat × Nat) (x : RReply)
    (k : (Id → Vec) → RP K) : RP K :=
  (checks P.pk P.i th nm (P.at U).G x.x.com.ents x.tags).bind fun ok =>
    if ¬ Clean (P.at U).G x.x.com then rrefuse s h P else
    ronOk s h P ((P.at U).echo [] nm sent len (· = .none) ⟨x.x.com, { x.x.prv with ok := ok }⟩) k
noncomputable def spreadIn (s : RWorld K) (h : Nat) (P : RProc K) (th : Y) (nm : Tn) (sent : Vec) (x : RReply)
    (k : (Id → Vec) → RP K) : RP K :=
  (checks P.pk P.i th nm (P.at U).G x.x.prv.sym x.tags).bind fun ok =>
    if ¬ Clean [] x.x.com then rrefuse s h P else
    ronOk s h P ((P.at U).spread [] nm sent ⟨x.x.com, { x.x.prv with ok := ok }⟩) k
/-- The last common part of a run as the process keeps it; its list lives on in th. -/
def bare (c : Common) : Common := { c with aux := [] }

/-- Write the stored share durably under the name th, and only then echo stored. -/
noncomputable def rwrite (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (k : Key) (d : Vec) : RP K :=
  (tagsFor U P P.th .stored fun _ => .nil).bind fun tg =>
  emit U { s with
    disk := upd s.disk P.p (⟨P.th, P.name, k, stored P.hd.kind P.out d,
      fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j⟩ :: s.disk P.p)
    log := .wrote P.hd P.p k :: s.log } h { P with sent := .nil, key := some k } rid ({}, tg)
/-- P holds its outputs, the common parts and the new th. -/
noncomputable def rpassed (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (first : Vec) : RP K :=
  match P.hd.kind with
  | .keygen =>
    if rid ∉ s.kgs ∧ cap.kg ≤ s.kgs.length then Prog.fail else
    emit U { s with kgs := if rid ∈ s.kgs then s.kgs else s.kgs ++ [rid] } h { P with sent := first } rid ({ sum := first }, [])
  | .batch =>
    if rid ∉ s.bats ∧ cap.blk < s.blocks + P.hd.K / 4 then Prog.fail else
    let v := form E P.out P.share.sec (.load (rhoAt P.hd.kh) P.hd.K)
    (tagsFor U P P.th .load (syms (U.par P.hd).f v)).bind fun tg => emit U { s with
      bats := if rid ∈ s.bats then s.bats else rid :: s.bats
      blocks := if rid ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4 } h { P with sent := v } rid ({ ent := v }, tg)
  | .reshare => match P.hd.kh with
    | some k => rwrite U s h P rid k (cs.getD 2 .nil).sum
    | none => Prog.fail
/-- The reply to the echo stored: after Auth, store the mark of section 11 and output the report. -/
noncomputable def rlast (s : RWorld K) (h : Nat) (P : RProc K) (x : RReply) (sum : Bytes) (rc : List Y) : RP K :=
  receive U s h P x sum rc fun _ _ => echoIn U s h P P.th .stored P.sent (0, 0) x fun _ =>
    match P.key with
    | some k => .ret (.report P.p.1 P.th k P.name, { s.put h { P with dead := true } with marks := (P.p, P.th) :: s.marks })
    | none => Prog.fail

noncomputable def rkeygen (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (x : RReply) (sum : Bytes) (rc : List Y) :
    RP K :=
  let a := P.at U; let g := groups a.f 2048; let fm := form E P.out P.share.sec
  if 26 ≤ cs.length then rlast U s h P x sum rc else
  receive U s h P x sum rc fun c th =>
  let go := fun (c : Common) (v : Vec) (nm : Tn) (y : Id → Vec) =>
    let P' := { P with cs := some (cs ++ [c]), th := th, sent := v }
    (tagsFor U P' th nm y).bind fun tg => emit U s h P' rid ({ ent := v }, tg)
  if cs.length = 22 then
    if ¬ (c.sum.Len (3926, 3926) ∧ c.word = .none ∧ Clean [] c) then rrefuse s h P else go c (fm .seed) .omega fun _ => fm .seed
  else if cs.length = 23 then
    echoIn U s h P P.th .omega P.sent (12, 0) x fun e =>
      let sd := (valV a.G e (12, 0)).p
      (each (fun l => getBig (.ro (.pub (.tie rid sd l)))) (List.range 86)).bind fun bs =>
        go { c with word := .tie (bs.map fun b : Big => tab 3840 fun n => ((b.byte n % 16 : Nat) : Int) - 8) }
          (fm (.tz (rhoOf sd) (cs.getD 22 .nil).sum)) .Tz (syms a.f (fm (.tz (rhoOf sd) (cs.getD 22 .nil).sum)))
  else if cs.length = 24 then
    spreadIn U s h P P.th .Tz P.sent x fun e =>
      let v := fm (.tee (tieOf (cs.getD 23 .nil).word)); let v' : Vec := ⟨v.p, (valV a.G e (0, g)).q ++ v.q⟩
      go c v' .T fun _ => v'
  else
    echoIn U s h P P.th .T P.sent (88, g + 86) x fun e =>
      let tt := readLong ptQ a.f a.G (fun j => (e j).q) 2048; let o := valV a.G e (88, g + 86); let d := (cs.getD 22 .nil).sum
      if ¬ KeyTie ⟨o.p, o.q.drop g⟩ d (tieOf (cs.getD 23 .nil).word) then rrefuse s h P
      else rwrite U s h { P with cs := some (cs ++ [bare c]), th := th } rid
        ⟨rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p,
          moveT (E.xa (rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p)) tt (dOf d)⟩ d

noncomputable def rbatch (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (x : RReply) (sum : Bytes) (rc : List Y) :
    RP K :=
  let a := P.at U; let g := groups a.f 3840; let gq := groups a.f (2048 * P.hd.K)
  if (U.par P.hd).k + 9 ≤ cs.length then still s else
  receive U s h P x sum rc fun c th =>
  if cs.length = (U.par P.hd).k + 7 then
    spreadIn U s h P P.th .load P.sent x fun e =>
      let v := valV a.G e (g, gq); let P' := { P with cs := some (cs ++ [c]), th := th, sent := v }
      (tagsFor U P' th .loaded fun _ => v).bind fun tg => emit U s h P' rid ({ ent := v }, tg)
  else
    echoIn U s h P P.th .loaded P.sent (g, gq) x fun e =>
      still (s.put h { P with
        cs := some (cs ++ [bare c]), th := th, st := readLong ptP a.f a.G (fun j => (e j).p) 3840
        wh := readLong ptQ a.f a.G (fun j => (e j).q) (2048 * P.hd.K), unused := (U.par P.hd).codes cs, phases := [], psk := [] })

/-- The parties in the mask of 16 bytes at place o, and the mask of a list. U stands at 0 and A at 16. -/
def inMask (b : Bytes) (o : Nat) : List Id := (List.finRange 256).filter fun j => j.val < 128 ∧ (b.getD (o + j.val / 8) 0).testBit (j.val % 8)
def maskOf (l : List Id) : Bytes := tab 16 fun n => ((l.filter (·.val / 8 = n)).map fun j => 2 ^ (j.val % 8)).sum
/-- The other holders, and those whose tags seal the first message. -/
def mates (hd : Head) (i : Id) : List Id := (U.par hd).S.filter (· ≠ i)
def bound (hd : Head) (i : Id) (ms : Bytes) : List Id := (mates U hd i).filter (· ∈ inMask ms 0)
/-- The holders in L, with i, bind a request: they are enough, and t of them are in A. -/
def Wide (hd : Head) (i : Id) (ms : Bytes) (L : List Id) : Prop :=
  let X := (U.par hd).S.filter fun j => j = i ∨ j ∈ L
  (U.com hd.desc).need (U.par hd).S.length ≤ X.length ∧ (U.com hd.desc).t ≤ (X.filter (· ∈ inMask ms 16)).length
def Masks (hd : Head) (i : Id) (ms : Bytes) : Prop :=
  ms.length = 32 ∧ inMask ms 0 ⊆ (U.par hd).S ∧ inMask ms 16 ⊆ (U.par hd).S ∧ Wide U hd i ms (inMask ms 0)
def vtags (P : RProc K) (y : Y) (out : Bool) (G : List Id) : BP K (List (Id × Bytes)) :=
  each (fun j => (getBig (.eval (P.pk j) (if out then .vtag P.i j y none else .vtag j P.i y none))).map fun b : Big => (j, b.take 64)) G
noncomputable def rbegin (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (k : Key) (ms : Bytes) (I : List Nat)
    (M : Bytes) : RP K :=
  if ¬ (P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 9 ∧ Shape I ∧ (∀ t ∈ I, t ∈ P.unused) ∧ Masks U P.hd P.i ms) then still s else
  (liftB (muProg k M)).bind fun μ => (hashP (.sign P.th I (ms ++ M))).bind fun th => (hashP (.view th .nil)).bind fun th' =>
  let v := form E P.out P.share.sec (.psi I M)
  (tagsFor U P th' .wListed fun _ => v).bind fun tg => (vtags P th true (mates U P.hd P.i)).bind fun vt =>
  (getH (.vkey th P.i none ((bound U P.hd P.i ms).map fun j => (j, P.pk j)))).bind fun sk =>
  (getBytes (.seal sk th P.i none ({ ent := v }, tg) [])).map fun c =>
    (.sealed vt [] c, { s.put h { P with
        unused := P.unused.filter (· ∉ I), psk := P.psk ++ [sk]
        phases := P.phases ++ [{ I := I, ms := ms, M := M, μ := μ, th1 := th, th := th' }] } with
      log := .begun P.hd rid P.i P.th I (ms ++ M) :: I.map (fun a => .started rid P.i a th) ++ s.log })
/-- The holders whose tags are valid, and the seal key if they form a quorum for A. -/
noncomputable def runseal (s : RWorld K) (P : RProc K) (φ : RPhase) (tags : Id → Bytes) : RP K :=
  let G := mates U P.hd P.i
  if φ.r ≠ 1 then still s else
  (each (fun j => getBit (.check (P.pk j) (.vtag j P.i φ.th1 none) 64 (tags j))) G).bind fun bs =>
  let L := ((G.zip bs).filter (·.2)).map (·.1)
  if ¬ Wide U P.hd P.i φ.ms L then .ret (.said [maskOf L], s) else
  (vtags P φ.th1 false (bound U P.hd P.i φ.ms)).map fun t => (.said [maskOf L, sumOf (t.map (·.2))], s)
/-- The counted opening: Form, Own, 2f valid tags, Fit. -/
def Counted (R : Par) (i : Id) (sent : Vec) (len : Nat) (c : Common) (ok : Id → Bool) : Prop :=
  Clean R.S c ∧ c.sum.Len (0, 0) ∧ c.word = .none ∧ (∀ j ∈ R.S, (c.ents j).Len (len, 0)) ∧ c.ents i = sent ∧
    2 * R.f ≤ (R.S.filter ok).length ∧ FitV R.f R.S c.ents (len, 0)
/-- The strings of message 3, and the part of each that is sent: an encrypted share of the response is cut to its head unless lk asks for it. -/
def shuts (G : PartySlot) (I : List Nat) (L : List (Nat × FP)) (cs : List (Sig.NP Int)) : List Shut :=
  tab ((nonces I).length - 1) (fun j => .part G L (j + 1)) ++ cs.zipIdx.map fun x => .encResp x.2 x.1
def sent (lk : Nat) : Shut → Bytes → Bytes
  | .encResp g _, b => if lk.testBit g then b else b.take 64
  | _, b => b
/-- The two replies of a phase. A failed test, or the lack of a pair, changes nothing. -/
noncomputable def ronline (s : RWorld K) (h : Nat) (P : RProc K) (cs : List Common) (k : Key) (t : Nat) (φ : RPhase)
    (x : RReply) (sum : Bytes) (lk : Nat) : RP K :=
  let R := U.par P.hd; let e := x.x.com.ents; let fm := form E P.out P.share.sec
  let set := fun (ψ : RPhase) => s.put h { P with phases := P.phases.set t ψ }
  if φ.r = 1 then
    (getBit (.sum (P.psk.getD t 0) sum)).bind fun ok => if ¬ ok then still s else
    (checks P.pk P.i φ.th .wListed R.S e x.tags).bind fun tg =>
    if ¬ Counted R P.i (fm (.psi φ.I φ.M)) 10 x.x.com tg then still s else
    (liftB (picksOf E (E.xa k.ρ) R cs P.wh φ.μ (valV R.S e (10, 0)).p φ.I)).bind fun o => match o with
      | none => .ret (.msg {} [] [], s)
      | some L => let v := fm (.v P.st φ.I (withKits φ.I (R.kits cs φ.I) L))
        (hashP (.view φ.th (bare x.x.com))).bind fun th => (tagsFor U P th (.gv L) fun _ => v).map fun tags =>
          (.msg { ent := v } tags [], set { φ with th := th, r := 2, sent := v, picks := L })
  else if φ.r = 2 then
    (checks P.pk P.i φ.th (.gv φ.picks) R.S e x.tags).bind fun tg =>
    if ¬ Counted R P.i φ.sent (2 * (nonces φ.I).length) x.x.com tg then still s else
    let L := R.opens cs φ.I e
    (each (fun y => (liftB (shut P.out P.share.sec φ.I y)).map (sent lk y)) (shuts (R.partySlot P.i) φ.I L φ.picks)).map fun l =>
      (.msg { ent := fm (.row (R.partySlot P.i) φ.I L) } [] l, set { φ with r := 3 })
  else still s
/-- Zeros for a true term, a ticket for a false one. -/
noncomputable def rcheck (s : RWorld K) (P : RProc K) (rid : Y) (φ : RPhase) (j : Nat) (ys : List FP) : RP K :=
  if ¬ (φ.r = 3 ∧ j < (nonces φ.I).length ∧ ys.length = 11 * (mates U P.hd P.i).length) then still s else
  (each (fun x : Id × Nat => if TermOk P.out (phNo φ.I) j x.1 (slot11 ys x.2) then Prog.ret (List.replicate 32 0) else
    (getBig (.eval (P.pk x.1) (ticketCall rid P.i x.1 (phNo φ.I) j (slot11 ys x.2)))).map (·.take 32)) (mates U P.hd P.i).zipIdx).map fun l =>
    (.said [l.flatten], s)
/-- A false key ends the process. -/
noncomputable def rfree (s : RWorld K) (h : Nat) (P : RProc K) (t : Nat) (φ : RPhase) (g : Nat) (bit : Bool) (x : List FP) : RP K :=
  let ph := P.phases.set t { φ with over := true }
  if 2 * (nonces φ.I).length ≤ g then still (s.put h { P with phases := ph })
  else if φ.r ≠ 3 then still s
  else if x = keyOf P.out (phNo φ.I) g then
    (each (fun y => liftB (shut P.out P.share.sec φ.I y)) (if bit then [.encResp g (φ.picks.getD g 0)] else [])).map fun l =>
      (.msg {} [] l, s.put h { P with phases := ph, unused := returns (P.phases.flatMap (·.I)) P.unused φ.I g })
  else rrefuse s h P
/-- A call on phase number t of a live process. -/
noncomputable def inPhase (s : RWorld K) (h t : Nat) (f : RProc K → Y → List Common → Key → RPhase → RP K) : RP K :=
  match s.procs[h]? with
  | some P => (match P.dead, P.rid, P.cs, P.hd.kh, P.phases[t]? with
    | false, some rid, some cs, some k, some φ => if φ.over then still s else f P rid cs k φ
    | _, _, _, _, _ => still s)
  | none => still s

/-- What the reply to round 1 fixes: rid, th, pairwise keys and run keys. none if the own hash or Own fails. -/
noncomputable def keysUp (s : RWorld K) (P : RProc K) (ns : Id → Y) (cts : Id → K.CT) (rc : List Y) :
    BP K (Option (Y × Y × (Id → Nat) × List (Id × Nat))) :=
  let R := U.par P.hd; let nl := R.places.map ns
  (each note nl).bind fun _ => (getBig (.ro (.key [] (.rcpt (.cts (P.cts.map fun x => cts x.1)) [])))).bind fun z =>
  if ¬ (rc.length = R.places.length ∧ rc[R.places.idxOf P.i]? = some z.y ∧ ns P.i = P.nonce) then .ret none else
  (hashP (.rid P.hd P.name nl)).bind fun rid =>
  if rid ∉ s.rids ∧ cap.run ≤ s.rids.length then Prog.fail else
  (hashP (.first rid nl rc)).bind fun th => (hashP (.task P.hd P.name)).bind fun tk =>
  let cx : Nat ⊕ Y := if P.hd.kind = .keygen then .inl P.hd.desc else .inr tk
  (each (fun x : Id × K.CT × Nat => (getH (.dec P.p (cts x.1))).bind fun b =>
    (getH (.pair x.2.2 b P.i x.1 cx (if P.i < x.1 then x.2.1 else cts x.1) (if P.i < x.1 then cts x.1 else x.2.1))).map fun k =>
      (x.1, k)) P.cts).bind fun new =>
  let pk := fun j => ((new.find? fun x => x.1 = j).map (·.2)).getD (P.pk j)
  (each (fun j => (getH (.derive (pk j) (.run rid (lo P.i j) (hi P.i j)))).map fun k => (j, k)) (partners R P.i)).map fun rk =>
    some (rid, th, pk, rk)
/-- The seeds of a rounder on th after round 1, with their hashes and those of the run keys (specs/moulin-majority-bytes.md, section 11: in round 2). -/
noncomputable def binds (P : RProc K) (rid th : Y) (rk : List (Id × Nat)) : BP K (List Nat × List Bytes) :=
  (each (fun c => getH (.derive P.sv (.seed th P.i c)))
    (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else [])).bind fun seeds =>
  (each (fun c : Nat × Nat => (getBig (.eval c.1 (.seedHash P.nonce P.i c.2))).map (·.take 192)) seeds.zipIdx).bind fun hs =>
  (each (fun x : Id × Nat => (getBig (.eval x.2 (.rkHash rid (lo P.i x.1) (hi P.i x.1)))).map (·.take 192))
    (if P.hd.kind = .batch then rk else [])).map fun hr => (seeds, hs ++ hr)
/-- The reply to round 1, and round 2, which is clear. -/
noncomputable def rfirst (s : RWorld K) (h : Nat) (P : RProc K) (ns : Id → Y) (cts : Id → K.CT) (rc : List Y) : RP K :=
  let R := U.par P.hd
  (keysUp U cap s P ns cts rc).bind fun u => match u with
  | none => rrefuse s h P
  | some (rid, th, pk, rk) => (binds U P rid th rk).bind fun b => (fetch R P.i rid pk rk).bind fun known =>
    let r := (alone R P.i).step P.ω P.t (.join P.i ⟨fun _ => true, known, P.share⟩)
    match r.1 with
    | .msg m => .ret (.msg m [] b.2, { s.put h { P with
          pk := pk, rk := rk, seeds := b.1, rid := some rid, rc := rc, th := th, round := 2, t := r.2 } with
        rids := if rid ∈ s.rids then s.rids else s.rids ++ [rid] })
    | _ => Prog.fail

def omOf (bs : List Big) : Om := (zeroOm.1, zeroOm.2.1, fun y => ((bs[y.2.1.val]?).map fun z : Big => z.2.2.2 y.2.2).getD 0)
/-- The dithers on the first salt (specs/moulin-majority-bytes.md, section 6.4), and the wide integers from seed_2 on th after round 23 (sections 5 and 11 there). -/
noncomputable def newOm (P : RProc K) (rid th : Y) (r : Nat) (wd : Word) : BP K Om :=
  if P.hd.kind = Kind.keygen ∧ r = 21 then (getH (.derive P.sv (.seed th P.i 0))).bind fun wk => (getBig (.eval wk .wide)).map fun b => omOf [b]
  else match wd with
    | .salt b => if P.hd.kind = Kind.batch ∧ r = 0 then
        (each (fun c : Nat × Nat => getBig (.eval c.1 (.dither rid b P.i c.2))) P.seeds.zipIdx).map omOf else .ret P.ω
    | _ => .ret P.ω
/-- The draw of the audit, on the second salt. -/
def innerWord (R : Par) (P : RProc K) (rid : Y) (r : Nat) : Word → BP K Word
  | .salt b => if P.hd.kind = Kind.batch ∧ r = 1 then (getBig (.ro (.pub (.audit rid b)))).map fun z : Big => auditOf (nAud R) (nPairs R) b z.byte
    else .ret (.salt b)
  | w => .ret w
noncomputable def runChecks (R : Par) (P : RProc K) (r : Nat) (x : RReply) : BP K (Id → Bool) :=
  match R.lst r with
  | some ⟨some nm, snd, rcv, _⟩ => if P.i ∈ rcv then checks P.pk P.i P.th nm snd x.x.com.ents x.tags else .ret fun _ => false
  | _ => .ret fun _ => false
def Word.outer : Word → Bool | .draw .. => false | .tie _ => false | _ => true
/-- The common part as the process keeps it: with the draw, with the list of round 1 in the first one, and bare in the last one of a
resharing. -/
def innerCom (P : RProc K) (r : Nat) (c : Common) (wd : Word) : Common :=
  { c with word := wd, aux := if r = 0 then P.rc :: c.aux else if P.hd.kind = .reshare ∧ r = 4 then [] else c.aux }
/-- The audited seeds that go with a message. -/
noncomputable def audited (R : Par) (P : RProc K) (m : Msg) (tr : List Reply) : List Nat :=
  if m.seeds = [] then [] else (audOf R (tr.map Reply.com)).map fun c => P.seeds.getD c 0
/-- A reply before the outputs are fixed. -/
noncomputable def rrun (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (x : RReply) (sum : Bytes) (rc : List Y) : RP K :=
  let R := U.par P.hd; let r := (P.t.tr P.i).length
  if P.t.dead P.i ∨ R.stop P.i ≤ r then still s else
  receive U s h P x sum rc fun c th =>
  if ¬ (Word.outer c.word ∧ Clean (((R.lst r).map (·.snd)).getD []) c) then rrefuse s h P else
  (newOm P rid th r c.word).bind fun ω => (innerWord R P rid r c.word).bind fun wd => (runChecks R P r x).bind fun ok =>
  let y := (alone R P.i).step ω P.t (.reply P.i ⟨innerCom P r c wd, { x.x.prv with ok := ok }⟩)
  match y.1 with
  | .msg m =>
      (mkTags P.pk P.i th ((y.2.tags.take (y.2.tags.length - P.t.tags.length)).map fun g : Tag => (g.nm, g.j, g.x))).bind fun tg =>
      emit U s h { P with th := th, ω := ω, t := y.2 } rid ({ m with seeds := [] }, tg) (audited R P m (y.2.tr P.i))
  | .pass o cs first => rpassed U cap E s h { P with th := th, t := y.2, cs := some cs, out := o } rid cs first
  | .complaint j => .ret (.complaint j, s.put h { P with t := y.2 })
  | _ => still (s.put h { P with t := y.2 })

noncomputable def rloads (s : RWorld K) (p : Party) (hd : Head) (name : Option Y) : Option RDisk :=
  if p.1 = hd.desc ∧ p.2 ∈ hd.S then (s.disk p).find? fun d => some d.name = name ∧ hd.kh = some d.key else none
def RGrants (p : Party) (hd : Head) (name : Option Y) (a : RRAp) : Prop :=
  if hd.kind = .keygen then a.name = none ∧ a.new = hd.desc
  else a.name = name ∧ a.new = hd.newDesc ∧ (p.1 = hd.newDesc → a.old = hd.desc ∧ a.key = hd.kh ∧ hd.kh.isSome)
/-- Admit. The last test of a new party stands for the key file (specs/moulin-majority.md, section 14: a new party starts only on a sharing that an
honest party stored). -/
def RAdmit (s : RWorld K) (p : Party) (hd : Head) (name : Option Y) : Prop :=
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ Sizes (U.com hd.desc) hd ∧
  match hd.kind with
  | .keygen => p.1 = hd.desc ∧ hd.S = (U.com hd.desc).parties ∧ hd.K = 0 ∧ name = none ∧ hd.kh = none
  | .batch => (rloads s p hd name).isSome ∧ hd.K = 32 ∧ hd.kap ≠ 0 ∧ (hd.kap ≠ 0 → 1 ≤ hd.kap ∧
      2 * ((U.com hd.desc).f + hd.kap - 1) + 1 ≤ hd.S.length ∧ (U.com hd.desc).T ≤ hd.w ∧ hd.w ≤ hd.S.length)
  | .reshare => hd.K = 0 ∧ (U.com hd.desc).order < (U.com hd.newDesc).order ∧
      ((rloads s p hd name).isSome ∨ (p.1 = hd.newDesc ∧ ∃ p', ∃ d ∈ s.disk p', some d.name = name))
/-- The draw and round 1 (specs/moulin-majority.md, section 15, item 1; specs/moulin-majority-bytes.md, section 11, item 2). -/
noncomputable def rhello (s : RWorld K) (p : Party) (hd : Head) (name : Option Y) (per : Nat) (seed : Y) : RP K :=
  let R := U.par hd; let nw := decide (hd.kind = .reshare ∧ p.1 = hd.newDesc); let i := if nw then newId p.2 else oldId p.2
  let old := if hd.kind = .keygen then none else rloads s p hd name
  (getEk p).bind fun e => (getH (.hedge p)).bind fun h0 => (getH (.derive h0 (.draw hd.byte nw per seed))).bind fun dr =>
  (getH (.derive dr (.sv e per))).bind fun sv =>
  (each (fun j => (if R.C j then (match s.eks (partyAt hd j) with | some e' => getCt (.encTo sv (hd, name) i j e') | none => Prog.fail)
    else getCt (.enc sv (hd, name) i j (partyAt hd j))).map fun c => (j, c)) (keyPlaces R i)).bind fun cts : List (Id × K.CT × Nat) =>
  (getBig (.eval dr (.nonce e per))).map fun z : Big =>
    (RAns.hello z.y (cts.map fun x => (x.1, x.2.1)), { s with procs := s.procs ++ [
      { p := p, hd := hd, name := name, i := i, nonce := z.y, cts := cts, sv := sv
        share := if i ∈ R.S then (old.map (·.share)).getD .nil else .nil
        old := old.bind (·.old), pk := (old.map (·.pk)).getD fun _ => 0 }] })

/-- All honest parties. np caps the number of processes, clones included. Each honest place (description, index) has an ML-KEM key
and a hedge of its own. Approvals of messages are logged and not read. -/
noncomputable def rstep (np : Nat) (named : Bool) (s : RWorld K) : RCmd K → RP K
  | .hash x => (getY (.hash x)).map fun y => (.y y, s)
  | .ro c => (getBig (.ro c)).map fun b => (.big b, s)
  | .ek p => (getEk p).map fun e => (.ek e, s)
  | .setEk p e => still (if K.ok e ∧ s.eks p = none then { s with eks := upd s.eks p (some e) } else s)
  | .okRun p a => still { s with okRun := (p, a) :: s.okRun }
  | .approve p a =>
    if a.M.head? = some 255 ∨ (named ∧ a.set = none) then still s
    else still { s with appr := (p, a) :: s.appr, log := .approved p a :: s.log }
  | .withdraw p a => still { s with appr := s.appr.filter (· ≠ (p, a)) }
  | .task p hd name per seed =>
    let i := if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2
    if ¬ (p.2.val < (U.com p.1).N ∧ (U.com p.1).cor p.2 = false ∧ RAdmit U s p hd name ∧
        ∀ j ∈ keyPlaces (U.par hd) i, (U.par hd).C j → s.eks (partyAt hd j) ≠ none) then still s
    else if np ≤ s.procs.length then Prog.fail
    else if hd.kind = .batch then rhello U s p hd name per seed
    else match s.okRun.find? fun x => x.1 = p ∧ RGrants p hd name x.2 with
      | some x => rhello U { s with okRun := s.okRun.erase x } p hd name per seed
      | none => still s
  | .drop h => match s.procs[h]? with | some P => still (s.put h { P with dead := true }) | none => still s
  | .copy h => match s.procs[h]? with
    | some P => if np ≤ s.procs.length then Prog.fail else still { s with procs := s.procs ++ [P], idle := s.procs.length :: s.idle }
    | none => still s
  | .first h ns cts rc => match s.procs[h]? with
    | some P => if P.dead ∨ P.rid.isSome then still s else rfirst U cap s h P ns cts rc
    | none => still s
  | .fin h => match s.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs with
      | false, some rid, none => rfin U s h P rid
      | _, _, _ => still s)
    | none => still s
  | .handed h tags => match s.procs[h]? with
    | some P => if P.dead then still s else rhanded U s h P tags
    | none => still s
  | .reply h x sum rc => match s.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs with
      | false, some rid, none => rrun U cap E s h P rid x sum rc
      | false, some rid, some cs => (match P.hd.kind with
        | .keygen => rkeygen U E s h P rid cs x sum rc
        | .batch => rbatch U s h P rid cs x sum rc
        | .reshare => rlast U s h P x sum rc)
      | _, _, _ => still s)
    | none => still s
  | .request h ms I M => match s.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs, P.hd.kh with
      | false, some rid, some cs, some k => rbegin U E s h P rid cs k ms I M
      | _, _, _, _ => still s)
    | none => still s
  | .unseal h t tags => inPhase s h t fun P _ _ _ φ => runseal U s P φ tags
  | .phase h t x sum lk => inPhase s h t fun P _ cs k φ => ronline U E s h P cs k t φ x sum lk
  | .check h t j ys => inPhase s h t fun P rid _ _ φ => rcheck U s P rid φ j ys
  | .free h t g bit x => inPhase s h t fun P _ _ _ φ => rfree s h P t φ g bit x
  | .hear p name x => (rhear U s p name x).map (·, s)
/-- An input wakes a clone. -/
def RWorld.wake (s : RWorld K) : RCmd K → RWorld K
  | .first h .. | .reply h .. | .handed h _ | .fin h | .request h .. | .unseal h .. | .phase h .. | .check h .. | .free h .. =>
    { s with idle := s.idle.filter (· ≠ h) }
  | _ => s
noncomputable def rctrl (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) : RP K := rstep U cap E np named (s.wake q) q
end

end E2E.RO
