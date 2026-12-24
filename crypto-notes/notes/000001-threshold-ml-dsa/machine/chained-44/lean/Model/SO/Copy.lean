import Model.RO.RGame
namespace E2E.RO.Open
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1}

/-- Descriptions by number, and the setting of a run that a task gives. Nothing is asked of them. -/
structure Pre where
  com : Nat → Cmt
  par : Head → Par
/-- The body of Setup.par (Ctrl.lean) on any descriptions W. -/
def parOf (W : Nat → Cmt) (hd : Head) : Par where
  kind := hd.kind
  K := hd.K
  f := (W hd.desc).f
  f' := (W hd.newDesc).f
  S := hd.W.map oldId
  N := if hd.kind = .reshare then (W hd.newDesc).parties.map newId else (hd.S.drop hd.W.length).map oldId
  kap := hd.kap
  C j := if h : j.val < 128 then (W hd.desc).bad ⟨j.val, h⟩ else (W hd.newDesc).bad ⟨j.val - 128, by omega⟩
def ofW (W : Nat → Cmt) : Pre := ⟨W, parOf W⟩
/-- Quorum of Game.lean. -/
def Quorum0 (U : Pre) (d : Nat) (L : List (Fin 128)) : Prop := L.Nodup ∧ L ⊆ (U.com d).parties ∧ (U.com d).T ≤ L.length

section
variable (U : Pre) (cap : Caps) (E : Env)
def _root_.E2E.RO.RProc.at0 (P : RProc K) : At :=
  let R := U.par P.hd
  ⟨0, P.i, if P.hd.kind = .reshare then R.N else R.S, if P.hd.kind = .reshare then R.f' else R.f, fun _ => true, fun _ => true, ([], none)⟩
def tagsFor0 (P : RProc K) (th : Y) (nm : Tn) (x : Id → Vec) : BP K (List (Id × Bytes)) :=
  mkTags P.pk P.i th (((P.at0 U).G.filter (· ≠ P.i)).map fun j => (nm, j, x j))
def listed0 (hd : Head) (round : Nat) : List Id :=
  if hd.kind = .batch ∧ (U.par hd).k + 8 < round then (U.par hd).S else (U.par hd).places
def peers0 (hd : Head) (i : Id) (round : Nat) : List Id :=
  (if hd.kind = .reshare ∧ round = 7 then (U.par hd).N else listed0 U hd round).filter (· ≠ i)
def Leaves0 (P : RProc K) : Prop :=
  (P.hd.kind = .reshare ∧ P.round = 5 ∧ P.i ∈ (U.par P.hd).S) ∨
    (P.hd.kind = .batch ∧ P.round = (U.par P.hd).k + 7 ∧ P.i ∉ (U.par P.hd).S)
noncomputable def emit0 (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (m : Inner) (hs : List Nat := []) : RP K :=
  let G := peers0 U P.hd P.i (P.round + 1)
  (tagHashes P P.th false (if Leaves0 U P then G else [])).bind fun hh =>
  (wrap P P.th false G m hs).map fun r =>
    (.sealed r.1 hh r.2.2, { s.put h { P with sk := r.2.1, round := P.round + 1 } with
      log := .tagged P.hd rid P.i (P.round + 1) P.th :: s.log })
noncomputable def receive0 (s : RWorld K) (h : Nat) (P : RProc K) (x : RReply) (sum : Bytes) (rc : List Y) (k : Common → Y → RP K) : RP K :=
  let pl := listed0 U P.hd P.round
  (getBig (.ro (.key [] (.rcpt (.later { x.x.prv with ok := fun _ => false } x.tags) sum)))).bind fun z =>
  Prog.bind (if P.round = 2 then Prog.ret (decide (sum = [])) else getBit (K := K) (.sum P.sk sum)) fun ok =>
  if ¬ (rc.length = pl.length ∧ rc[pl.idxOf P.i]? = some z.y ∧ ok) then rrefuse s h P else
  (hashP (.view P.th { x.x.com with aux := [rc] })).bind fun th => k { x.x.com with aux := [rc] } th
noncomputable def rfin0 (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) : RP K :=
  let G := (U.par P.hd).places.filter (· ≠ P.i)
  if ¬ (P.hd.kind = .batch ∧ ¬ P.t.dead P.i ∧ (P.t.tr P.i).length < (U.par P.hd).k + 6) then still s else
  (tagHashes P rid true G).bind fun hh => (wrap P rid true G ({}, []) (P.seeds ++ P.rk.map (·.2))).map fun r =>
    (.sealed r.1 hh r.2.2, { s.put h { P with dead := true } with log := .failed P.hd rid P.i :: s.log })
noncomputable def rhanded0 (s : RWorld K) (h : Nat) (P : RProc K) (tags : Id → Bytes) : RP K :=
  let G := peers0 U P.hd P.i P.round
  if ¬ (P.hd.kind = .batch ∧ 3 ≤ P.round ∧ ¬ P.t.dead P.i ∧ (P.cs.getD []).length < (U.par P.hd).k + 9 ∧
      (P.i ∈ (U.par P.hd).S ∨ P.round < (U.par P.hd).k + 8)) then still s else
  (each (fun j => getBit (.check (P.pk j) (.vtag j P.i P.th false) 48 (tags j))) G).bind fun bs =>
    rrefuse s h P (((G.zip bs).find? fun x => !x.2).map (·.1))
noncomputable def echoIn0 (s : RWorld K) (h : Nat) (P : RProc K) (th : Y) (nm : Tn) (sent : Vec) (len : Nat × Nat) (x : RReply)
    (k : (Id → Vec) → RP K) : RP K :=
  (checks P.pk P.i th nm (P.at0 U).G x.x.com.ents x.tags).bind fun ok =>
    if ¬ Clean (P.at0 U).G x.x.com then rrefuse s h P else
    ronOk s h P ((P.at0 U).echo [] nm sent len (· = .none) ⟨x.x.com, { x.x.prv with ok := ok }⟩) k
noncomputable def spreadIn0 (s : RWorld K) (h : Nat) (P : RProc K) (th : Y) (nm : Tn) (sent : Vec) (x : RReply)
    (k : (Id → Vec) → RP K) : RP K :=
  (checks P.pk P.i th nm (P.at0 U).G x.x.prv.sym x.tags).bind fun ok =>
    if ¬ Clean [] x.x.com then rrefuse s h P else
    ronOk s h P ((P.at0 U).spread [] nm sent ⟨x.x.com, { x.x.prv with ok := ok }⟩) k
noncomputable def rwrite0 (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (k : Key) (d : Vec) : RP K :=
  (tagsFor0 U P P.th .stored fun _ => .nil).bind fun tg =>
  emit0 U { s with
    disk := upd s.disk P.p (⟨P.th, P.name, k, stored P.hd.kind P.out d,
      fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j⟩ :: s.disk P.p)
    log := .wrote P.hd P.p k :: s.log } h { P with sent := .nil, key := some k } rid ({}, tg)
noncomputable def rpassed0 (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (first : Vec) : RP K :=
  match P.hd.kind with
  | .keygen =>
    if rid ∉ s.kgs ∧ cap.kg ≤ s.kgs.length then Prog.fail else
    emit0 U { s with kgs := if rid ∈ s.kgs then s.kgs else s.kgs ++ [rid] } h { P with sent := first } rid ({ sum := first }, [])
  | .batch =>
    if rid ∉ s.bats ∧ cap.blk < s.blocks + P.hd.K / 4 then Prog.fail else
    let v := form E P.out P.share.sec (.load (rhoAt P.hd.kh) P.hd.K)
    (tagsFor0 U P P.th .load (syms (U.par P.hd).f v)).bind fun tg => emit0 U { s with
      bats := if rid ∈ s.bats then s.bats else rid :: s.bats
      blocks := if rid ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4 } h { P with sent := v } rid ({ ent := v }, tg)
  | .reshare => match P.hd.kh with
    | some k => rwrite0 U s h P rid k (cs.getD 2 .nil).sum
    | none => Prog.fail
noncomputable def rlast0 (s : RWorld K) (h : Nat) (P : RProc K) (x : RReply) (sum : Bytes) (rc : List Y) : RP K :=
  receive0 U s h P x sum rc fun _ _ => echoIn0 U s h P P.th .stored P.sent (0, 0) x fun _ =>
    match P.key with
    | some k => .ret (.report P.p.1 P.th k P.name, { s.put h { P with dead := true } with marks := (P.p, P.th) :: s.marks })
    | none => Prog.fail
noncomputable def rkeygen0 (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (x : RReply) (sum : Bytes) (rc : List Y) :
    RP K :=
  let a := P.at0 U; let g := groups a.f 1024; let fm := form E P.out P.share.sec
  if 26 ≤ cs.length then rlast0 U s h P x sum rc else
  receive0 U s h P x sum rc fun c th =>
  let go := fun (c : Common) (v : Vec) (nm : Tn) (y : Id → Vec) =>
    let P' := { P with cs := some (cs ++ [c]), th := th, sent := v }
    (tagsFor0 U P' th nm y).bind fun tg => emit0 U s h P' rid ({ ent := v }, tg)
  if cs.length = 22 then
    if ¬ (c.sum.Len (2097, 2097) ∧ c.word = .none ∧ Clean [] c) then rrefuse s h P else go c (fm .seed) .omega fun _ => fm .seed
  else if cs.length = 23 then
    echoIn0 U s h P P.th .omega P.sent (12, 0) x fun e =>
      let sd := (valV a.G e (12, 0)).p
      (each (fun l => getBig (.ro (.pub (.tie rid sd l)))) (List.range 49)).bind fun bs =>
        go { c with word := .tie (bs.map fun b : Big => tab 2048 fun n => ((b.byte n % 16 : Nat) : Int) - 8) }
          (fm (.tz (rhoOf sd) (cs.getD 22 .nil).sum)) .Tz (syms a.f (fm (.tz (rhoOf sd) (cs.getD 22 .nil).sum)))
  else if cs.length = 24 then
    spreadIn0 U s h P P.th .Tz P.sent x fun e =>
      let v := fm (.tee (tieOf (cs.getD 23 .nil).word)); let v' : Vec := ⟨v.p, (valV a.G e (0, g)).q ++ v.q⟩
      go c v' .T fun _ => v'
  else
    echoIn0 U s h P P.th .T P.sent (51, g + 49) x fun e =>
      let tt := readLong ptQ a.f a.G (fun j => (e j).q) 1024; let o := valV a.G e (51, g + 49); let d := (cs.getD 22 .nil).sum
      if ¬ KeyTie ⟨o.p, o.q.drop g⟩ d (tieOf (cs.getD 23 .nil).word) then rrefuse s h P
      else rwrite0 U s h { P with cs := some (cs ++ [bare c]), th := th } rid
        ⟨rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p,
          moveT (E.xa (rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p)) tt (dOf d)⟩ d
noncomputable def rbatch0 (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (x : RReply) (sum : Bytes) (rc : List Y) :
    RP K :=
  let a := P.at0 U; let g := groups a.f 2048; let gq := groups a.f (1024 * P.hd.K)
  if (U.par P.hd).k + 9 ≤ cs.length then still s else
  receive0 U s h P x sum rc fun c th =>
  if cs.length = (U.par P.hd).k + 7 then
    spreadIn0 U s h P P.th .load P.sent x fun e =>
      let v := valV a.G e (g, gq); let P' := { P with cs := some (cs ++ [c]), th := th, sent := v }
      (tagsFor0 U P' th .loaded fun _ => v).bind fun tg => emit0 U s h P' rid ({ ent := v }, tg)
  else
    echoIn0 U s h P P.th .loaded P.sent (g, gq) x fun e =>
      still (s.put h { P with
        cs := some (cs ++ [bare c]), th := th, st := readLong ptP a.f a.G (fun j => (e j).p) 2048
        wh := readLong ptQ a.f a.G (fun j => (e j).q) (1024 * P.hd.K), unused := (U.par P.hd).codes cs, psk := [], phases := [] })
noncomputable def rbegin0 (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (k : Key) (nm : Y) (I : List Nat)
    (M : Bytes) : RP K :=
  (radmits s P k nm M).bind fun ad =>
  if ¬ (P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 9 ∧ ad ∧ Shape I ∧ ∀ t ∈ I, t ∈ P.unused) then still s else
  (liftB (muProg k M)).bind fun μ => (hashP (.sign P.th I M)).bind fun th => (hashP (.view th .nil)).bind fun th' =>
    let v := form E P.out P.share.sec (.psi I M)
    (tagsFor0 U P th' .wListed fun _ => v).bind fun tg => (wrap P th none ((P.at0 U).G.filter (· ≠ P.i)) ({ ent := v }, tg) []).map fun r =>
      (.sealed r.1 [] r.2.2, { s.put h { P with
          unused := P.unused.filter (· ∉ I), phases := P.phases ++ [{ I := I, M := M, μ := μ, th := th' }], psk := P.psk ++ [r.2.1] } with
        log := .begun P.hd rid P.i P.th I M :: (if M.head? = some 255 then [.approved P.p ⟨nm, M, some P.hd.W⟩] else []) ++
          I.map (fun a => .started rid P.i a th) ++ s.log })
noncomputable def ronline0 (s : RWorld K) (h : Nat) (P : RProc K) (cs : List Common) (k : Key) (nm : Y) (t : Nat) (φ : RPhase)
    (x : RReply) (sum : Bytes) : RP K :=
  let a := P.at0 U; let fm := form E P.out P.share.sec; let m := φ.picks.length; let R := U.par P.hd; let ts := R.kits cs φ.I
  let set := fun (ψ : RPhase) => s.put h { P with phases := P.phases.set t ψ }
  let go := fun (v : Vec) (L : List (Sig.NP Int)) (tn : Tn) => (hashP (.view φ.th (bare x.x.com))).bind fun th =>
    (tagsFor0 U P th tn fun _ => v).map fun tg =>
      ((.msg { ent := v } tg [], set { φ with th := th, r := φ.r + 1, sent := v, picks := L }) : RAns K × RWorld K)
  if 3 ≤ φ.r then still s else
  (radmits s P k nm φ.M).bind fun ad =>
  if ¬ ad then still (set { φ with over := true })
  else if φ.r = 1 then
    (getBit (.sum (P.psk.getD t 0) sum)).bind fun ok => if ¬ ok then rrefuse s h P else
    echoIn0 U s h P φ.th .wListed (fm (.psi φ.I φ.M)) (10, 0) x fun e =>
    (liftB (picksOf E (E.xa k.ρ) R cs P.wh φ.μ (valV a.G e (10, 0)).p φ.I)).bind fun o => match o with
      | none => still (set { φ with over := true })
      | some L => go (fm (.v P.st φ.I (withKits φ.I ts L))) L (.gv L)
  else
    echoIn0 U s h P φ.th (.gv φ.picks) φ.sent (m, 0) x fun e =>
    (rlocks P φ.I (locked a.f (a.G.idxOf P.i) a.G.length φ.I φ.picks)).map fun l =>
      (.msg { sum := fm (.gate φ.I (lag ptP a.G P.i 0) (a.G.idxOf P.i) a.G.length ((sides ts).zip (valV a.G e (m, 0)).p)), encResps := l } [] [],
        set { φ with r := 3, sent := .nil })
noncomputable def keysUp0 (s : RWorld K) (P : RProc K) (ns : Id → Y) (cts : Id → K.CT) (rc : List Y) :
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
noncomputable def binds0 (P : RProc K) (rid th : Y) (rk : List (Id × Nat)) : BP K (List Nat × List Bytes) :=
  (each (fun c => getH (.derive P.sv (.seed th P.i c)))
    (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else [])).bind fun seeds =>
  (each (fun c : Nat × Nat => (getBig (.eval c.1 (.seedHash P.nonce P.i c.2))).map (·.take 192)) seeds.zipIdx).bind fun hs =>
  (each (fun x : Id × Nat => (getBig (.eval x.2 (.rkHash rid (lo P.i x.1) (hi P.i x.1)))).map (·.take 192))
    (if P.hd.kind = .batch then rk else [])).map fun hr => (seeds, hs ++ hr)
noncomputable def rfirst0 (s : RWorld K) (h : Nat) (P : RProc K) (ns : Id → Y) (cts : Id → K.CT) (rc : List Y) : RP K :=
  let R := U.par P.hd
  (keysUp0 U cap s P ns cts rc).bind fun u => match u with
  | none => rrefuse s h P
  | some (rid, th, pk, rk) => (binds0 U P rid th rk).bind fun b => (fetch R P.i rid pk rk).bind fun known =>
    let r := (alone R P.i).step P.ω P.t (.join P.i ⟨fun _ => true, known, P.share⟩)
    match r.1 with
    | .msg m => .ret (.msg m [] b.2, { s.put h { P with
          pk := pk, rk := rk, seeds := b.1, rid := some rid, rc := rc, th := th, round := 2, t := r.2 } with
        rids := if rid ∈ s.rids then s.rids else s.rids ++ [rid] })
    | _ => Prog.fail
noncomputable def rrun0 (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (x : RReply) (sum : Bytes) (rc : List Y) : RP K :=
  let R := U.par P.hd; let r := (P.t.tr P.i).length
  if P.t.dead P.i ∨ R.stop P.i ≤ r then still s else
  receive0 U s h P x sum rc fun c th =>
  if ¬ (Word.outer c.word ∧ Clean (((R.lst r).map (·.snd)).getD []) c) then rrefuse s h P else
  (newOm P rid th r c.word).bind fun ω => (innerWord R P rid r c.word).bind fun wd => (runChecks R P r x).bind fun ok =>
  let y := (alone R P.i).step ω P.t (.reply P.i ⟨innerCom P r c wd, { x.x.prv with ok := ok }⟩)
  match y.1 with
  | .msg m =>
      (mkTags P.pk P.i th ((y.2.tags.take (y.2.tags.length - P.t.tags.length)).map fun g : Tag => (g.nm, g.j, g.x))).bind fun tg =>
      emit0 U s h { P with th := th, ω := ω, t := y.2 } rid ({ m with seeds := [] }, tg) (audited R P m (y.2.tr P.i))
  | .pass o cs first => rpassed0 U cap E s h { P with th := th, t := y.2, cs := some cs, out := o } rid cs first
  | .complaint j => .ret (.complaint j, s.put h { P with t := y.2 })
  | _ => still (s.put h { P with t := y.2 })
def RAdmit0 (s : RWorld K) (p : Party) (hd : Head) (name : Option Y) : Prop :=
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ (U.com hd.desc).T ≤ hd.S.length ∧
  match hd.kind with
  | .keygen => p.1 = hd.desc ∧ hd.S = (U.com hd.desc).parties ∧ hd.K = 0 ∧ name = none ∧ hd.kh = none
  | .batch => (rloads s p hd name).isSome ∧ hd.K = 32 ∧ hd.kap ≠ 0 ∧ (hd.kap ≠ 0 → 2 ≤ hd.kap ∧
      2 * ((U.com hd.desc).f + hd.kap - 1) + 1 ≤ hd.S.length ∧ (U.com hd.desc).T ≤ hd.w ∧ hd.w ≤ hd.S.length)
  | .reshare => hd.K = 0 ∧ (U.com hd.desc).order < (U.com hd.newDesc).order ∧
      ((rloads s p hd name).isSome ∨ (p.1 = hd.newDesc ∧ ∃ p', ∃ d ∈ s.disk p', some d.name = name))
noncomputable def rhello0 (s : RWorld K) (p : Party) (hd : Head) (name : Option Y) (per : Nat) (seed : Y) : RP K :=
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
noncomputable def rstep0 (np : Nat) (named : Bool) (s : RWorld K) : RCmd K → RP K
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
    if ¬ (p.2.val < (U.com p.1).N ∧ (U.com p.1).cor p.2 = false ∧ RAdmit0 U s p hd name ∧
        ∀ j ∈ keyPlaces (U.par hd) i, (U.par hd).C j → s.eks (partyAt hd j) ≠ none) then still s
    else if np ≤ s.procs.length then Prog.fail
    else if hd.kind = .batch then rhello0 U s p hd name per seed
    else match s.okRun.find? fun x => x.1 = p ∧ RGrants p hd name x.2 with
      | some x => rhello0 U { s with okRun := s.okRun.erase x } p hd name per seed
      | none => still s
  | .drop h => match s.procs[h]? with | some P => still (s.put h { P with dead := true }) | none => still s
  | .copy h => match s.procs[h]? with
    | some P => if np ≤ s.procs.length then Prog.fail else still { s with procs := s.procs ++ [P], idle := s.procs.length :: s.idle }
    | none => still s
  | .first h ns cts rc => match s.procs[h]? with
    | some P => if P.dead ∨ P.rid.isSome then still s else rfirst0 U cap s h P ns cts rc
    | none => still s
  | .fin h => match s.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs with
      | false, some rid, none => rfin0 U s h P rid
      | _, _, _ => still s)
    | none => still s
  | .handed h tags => match s.procs[h]? with
    | some P => if P.dead then still s else rhanded0 U s h P tags
    | none => still s
  | .reply h x sum rc => match s.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs with
      | false, some rid, none => rrun0 U cap E s h P rid x sum rc
      | false, some rid, some cs => (match P.hd.kind with
        | .keygen => rkeygen0 U E s h P rid cs x sum rc
        | .batch => rbatch0 U s h P rid cs x sum rc
        | .reshare => rlast0 U s h P x sum rc)
      | _, _, _ => still s)
    | none => still s
  | .request h I M => match s.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs, P.hd.kh, P.name with
      | false, some rid, some cs, some k, some nm => rbegin0 U E s h P rid cs k nm I M
      | _, _, _, _, _ => still s)
    | none => still s
  | .phase h t x sum => match s.procs[h]? with
    | some P => (match P.dead, P.cs, P.hd.kh, P.name, P.phases[t]? with
      | false, some cs, some k, some nm, some φ => if φ.over then still s else ronline0 U E s h P cs k nm t φ x sum
      | _, _, _, _, _ => still s)
    | none => still s
  | .free h t j x => match (s.procs[h]?).bind fun P => (P.phases[t]?).map (P, ·) with
    | some (P, φ) => if P.dead ∨ φ.over ∨ P.cs = none then still s else rfree s h P t φ j x
    | none => still s
end
attribute [local irreducible] Par.step in
theorem copy_step (U : Setup) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) (q : RCmd K) :
    rstep0 (ofW U.com) cap E np named s q = rstep U cap E np named s q := by cases q <;> rfl
end E2E.RO.Open
