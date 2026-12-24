import Model.Ctrl
namespace E2E
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev CP := Prog VQ VA (Ans × World)
def liftV {α : Type} : Prog Bytes Y α → Prog VQ VA α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .y y => liftV (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftV (k b)
def askVec {α : Type} (q : VQ) (k : Vec → Prog VQ VA α) : Prog VQ VA α :=
  .ask q fun a => match a with | .vec v => k v | _ => Prog.fail
def askOut {α : Type} (q : VQ) (k : RunOut → Prog VQ VA α) : Prog VQ VA α :=
  .ask q fun a => match a with | .out o => k o | _ => Prog.fail
def askEncResps (n : Nat) (i : Id) (I : List Nat) : List (Sig.NP Int × Nat) → Prog VQ VA (List Bytes)
  | [] => .ret []
  | x :: l => .ask (.encResp n i I x.2 x.1) fun a => match a with | .bytes b => (askEncResps n i I l).map (b :: ·) | _ => Prog.fail
def quiet (s : World) : CP := .ret (.out .quiet, s)
def World.put (s : World) (h : Nat) (P : Proc) (tags : List PTag := []) : World :=
  { s with procs := s.procs.set h P, tags := tags ++ s.tags }
def say (s : World) (m : Msg) : CP := .ret (.out (.msg m), s)
/-- After a failed test the run is dropped; in a batch or an online phase a failed Auth gives a complaint (specs/moulin-majority-bytes.md, section 10). -/
def refuse (s : World) (h : Nat) (P : Proc) (j : Option Id) : CP :=
  .ret (.out (match j with | some j => if P.hd.kind = .batch then .complaint j else .quiet | none => .quiet),
    s.put h { P with dead := true })
def onOk (s : World) (h : Nat) (P : Proc) (v : Verdict) (k : (Id → Vec) → CP) : CP :=
  match v with | .drop => refuse s h P none | .complain j => refuse s h P (some j) | .ok e => k e

section
variable (U : Setup) (cap : Caps) (E : Env)

/-- The parties of the rounds after the outputs are fixed: S, or the new parties of a resharing. -/
def Proc.at (P : Proc) (n : Nat) (th : Th) : At :=
  let R := U.par P.hd
  ⟨n, P.i, if P.hd.kind = .reshare then R.N else R.S, if P.hd.kind = .reshare then R.f' else R.f, R.C, P.link, th⟩

/-- Write the stored share durably under the name th, and only then echo stored. A disk never replaces a share. -/
noncomputable def write (s : World) (h : Nat) (P : Proc) (n : Nat) (ns : Id → Nat) (cs : List Common) (k : Key) (d : Vec) : CP :=
  if s.disk P.p ≠ none then refuse s h P none else
  .ask (.store n P.i P.p k d) fun _ =>
    let link := fun j : Id => if P.hd.kind = .reshare then P.link (j + 128) else P.link j
    say { s.put h { P with cs := some cs, sent := .nil } ((P.at U n (cs, none)).mkTags .stored fun _ => .nil) with
      disk := upd s.disk P.p (some ⟨.at P.hd P.name ns cs, P.name, k, link⟩), log := .wrote n P.p k :: s.log } {}

/-- ρ of the key of a batch. -/
def rhoAt (k : Option Key) : Rho := (k.map (·.ρ)).getD 0
/-- The step that passes the commit point (or step 6 of Algorithm 14) on the common parts cs. -/
noncomputable def passed (s : World) (h : Nat) (P : Proc) (n : Nat) (ns : Id → Nat) (cs : List Common) (first : Vec) : CP :=
  match P.hd.kind with
  | .keygen =>
    if n ∉ s.kgs ∧ cap.kg ≤ s.kgs.length then Prog.fail else
    say { s.put h { P with cs := some cs, sent := first } with kgs := if n ∈ s.kgs then s.kgs else s.kgs ++ [n] } { sum := first }
  | .batch =>
    if n ∉ s.bats ∧ cap.blk < s.blocks + P.hd.K / 4 then Prog.fail else
    askVec (.form n P.i (.load (rhoAt P.key) P.hd.K)) fun v =>
      say { s.put h { P with cs := some cs, sent := v } ((P.at U n (cs, none)).mkTags .load (syms (U.par P.hd).f v)) with
        bats := if n ∈ s.bats then s.bats else n :: s.bats
        blocks := if n ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4 } { ent := v }
  | .reshare => match P.key with
    | some k => write U s h P n ns cs k (cs.getD 2 .nil).sum
    | none => Prog.fail

/-- The reply to the echo stored: after Auth, store the mark of section 11 and output the report. -/
noncomputable def lastEcho (s : World) (h : Nat) (P : Proc) (n : Nat) (cs : List Common) (x : Reply) : CP :=
  onOk s h P ((P.at U n (cs, none)).echo s.tags .stored P.sent (0, 0) (· = .none) x) fun _ =>
    match s.disk P.p with
    | some d => .ret (.report ⟨P.p.1, d.name, d.key, d.old⟩, { s.put h { P with dead := true } with mark := upd s.mark P.p true })
    | none => Prog.fail

/-- The replies to rounds 24 to 28 of a key generation; cs holds 22 common parts at the commit point. -/
noncomputable def keygenPost (s : World) (h : Nat) (P : Proc) (n : Nat) (ns : Id → Nat) (cs : List Common) (x : Reply) : CP :=
  let a := P.at U n (cs, none); let cs' := cs ++ [x.com]; let a' := P.at U n (cs', none); let g := groups a.f 1024
  let ρ := fun c : Common => rhoOf (valV a.G c.ents (12, 0)).p
  if cs.length = 22 then
    if ¬ (x.com.sum.Len (2097, 2097) ∧ x.com.word = .none) then refuse s h P none else
    askVec (.form n P.i .seed) fun v => say (s.put h { P with cs := some cs', sent := v } (a'.mkTags .omega fun _ => v)) { ent := v }
  else if cs.length = 23 then
    onOk s h P (a.echo s.tags .omega P.sent (12, 0) TieOk x) fun _ =>
    askVec (.form n P.i (.tz (ρ x.com) (cs.getD 22 .nil).sum)) fun v =>
      say (s.put h { P with cs := some cs', sent := v } (a'.mkTags .Tz (syms a.f v))) { ent := v }
  else if cs.length = 24 then
    onOk s h P (a.spread s.tags .Tz P.sent x) fun e =>
    askVec (.form n P.i (.tee (tieOf (cs.getD 23 .nil).word))) fun v =>
      let v' : Vec := ⟨v.p, (valV a.G e (0, g)).q ++ v.q⟩
      say (s.put h { P with cs := some cs', sent := v' } (a'.mkTags .T fun _ => v')) { ent := v' }
  else if cs.length = 25 then
    onOk s h P (a.echo s.tags .T P.sent (51, g + 49) (· = .none) x) fun e =>
      let tt := readLong ptQ a.f a.G (fun j => (e j).q) 1024; let o := valV a.G e (51, g + 49); let d := (cs.getD 22 .nil).sum
      if ¬ KeyTie ⟨o.p, o.q.drop g⟩ d (tieOf (cs.getD 23 .nil).word) then refuse s h P none
      else write U s h P n ns cs' ⟨ρ (cs.getD 23 .nil), moveT (E.xa (ρ (cs.getD 23 .nil))) tt (dOf d)⟩ d
  else lastEcho U s h P n cs x

/-- The replies to the last two rounds of a batch. cs holds k + 7 common parts at the commit point (16, or 17 if packed), and two
more when the batch is ready. -/
noncomputable def batchPost (s : World) (h : Nat) (P : Proc) (n : Nat) (cs : List Common) (x : Reply) : CP :=
  let a := P.at U n (cs, none); let cs' := cs ++ [x.com]; let g := groups a.f 2048; let gq := groups a.f (1024 * P.hd.K)
  if cs.length = (U.par P.hd).k + 7 then
    onOk s h P (a.spread s.tags .load P.sent x) fun e =>
      let v := valV a.G e (g, gq)
      say (s.put h { P with cs := some cs', sent := v } ((P.at U n (cs', none)).mkTags .loaded fun _ => v)) { ent := v }
  else if cs.length = (U.par P.hd).k + 8 then
    onOk s h P (a.echo s.tags .loaded P.sent (g, gq) (· = .none) x) fun e =>
      quiet (s.put h { P with
        cs := some cs', st := readLong ptP a.f a.G (fun j => (e j).p) 2048
        wh := readLong ptQ a.f a.G (fun j => (e j).q) (1024 * P.hd.K), unused := (U.par P.hd).codes cs })
  else quiet s

/-- What a step of the run gives to the process. -/
noncomputable def coordinator (s : World) (h : Nat) (P : Proc) (n : Nat) (ns : Id → Nat) : RunOut → CP
  | .pass _ cs first => passed U cap s h P n ns cs first
  | o => .ret (.out o, s)

/-- Fresh and round 1 of Algorithm 7 of specs/moulin-majority.md. A refused request changes nothing. -/
noncomputable def begin (s : World) (h : Nat) (P : Proc) (n : Nat) (cs : List Common) (k : Key) (I : List Nat) (M : Bytes) : CP :=
  if ¬ (P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 9 ∧ Admits s P M ∧ Shape I ∧ ∀ t ∈ I, t ∈ P.unused) then quiet s else
  (liftV (muProg k M)).bind fun μ =>
    say { s.put h { P with unused := P.unused.filter (· ∉ I), phases := P.phases ++ [{ I := I, M := M, μ := μ }] }
        ((P.at U n (cs, some (I, M, []))).mkTags .sign fun _ => .nil) with
      log := .begun n P.i cs I M :: (if M.head? = some 255 then [.approved P.p ⟨P.name, M, some P.hd.W⟩] else []) ++ s.log } {}

/-- The three steps of phase number t. A live phase ends once no approval that admits it stands. -/
noncomputable def online (s : World) (h : Nat) (P : Proc) (n : Nat) (cs : List Common) (k : Key) (t : Nat) (φ : Phase)
    (x : Reply) : CP :=
  let a := P.at U n (cs, some (φ.I, φ.M, φ.cs)); let cs' := φ.cs ++ [x.com]; let a' := P.at U n (cs, some (φ.I, φ.M, cs'))
  let set := fun (ψ : Phase) (tags : List PTag) => s.put h { P with phases := P.phases.set t ψ } tags
  let R := U.par P.hd; let ts := R.kits cs φ.I; let m := φ.picks.length
  if 3 ≤ φ.cs.length then quiet s
  else if ¬ Admits s P φ.M then quiet (set { φ with over := true } [])
  else if φ.cs.length = 0 then
    onOk s h P (a.echo s.tags .sign φ.sent (0, 0) (· = .none) x) fun _ =>
    askVec (.form n P.i (.psi φ.I φ.M)) fun v => say (set { φ with cs := cs', sent := v } (a'.mkTags .wListed fun _ => v)) { ent := v }
  else if φ.cs.length = 1 then
    onOk s h P (a.echo s.tags .wListed φ.sent (10, 0) (· = .none) x) fun e =>
    (liftV (picksOf E (E.xa k.ρ) R cs P.wh φ.μ (valV a.G e (10, 0)).p φ.I)).bind fun o => match o with
      | none => quiet (set { φ with over := true } [])
      | some L => askVec (.form n P.i (.v P.st φ.I (withKits φ.I ts L))) fun v =>
        say (set { φ with cs := cs', sent := v, picks := L } (a'.mkTags (.gv L) fun _ => v)) { ent := v }
  else
    onOk s h P (a.echo s.tags (.gv φ.picks) φ.sent (m, 0) (· = .none) x) fun e =>
    askVec (.form n P.i (.gate φ.I (lag ptP a.G P.i 0) (a.G.idxOf P.i) a.G.length ((sides ts).zip (valV a.G e (m, 0)).p))) fun v =>
    (askEncResps n P.i φ.I (locked a.f (a.G.idxOf P.i) a.G.length φ.I φ.picks)).bind fun l =>
      say (set { φ with cs := cs', sent := .nil } []) { sum := v, encResps := l }
/-- A key is shown after the challenge. If it is the true one, the later nonces return. -/
noncomputable def keyed (s : World) (h t j : Nat) (x : List FP) : CP :=
  match s.procs[h]? with
  | some P => (match P.run, P.phases[t]? with
    | some (n, _), some φ => if ¬ (φ.cs.length = 3 ∧ j < φ.picks.length) then quiet s else askVec (.form n P.i (.key φ.I j x)) fun v =>
        if v.p = [] then quiet s else say (s.put h { P with unused := returns (P.phases.flatMap (·.I)) P.unused φ.I j }) {}
    | _, _ => quiet s)
  | none => quiet s

/-- Place i of the run rid has its process. -/
def Taken (s : World) (rid : Rid) (i : Id) : Prop := ∃ Q ∈ s.procs, Q.i = i ∧ ∃ n ns, Q.run = some (n, ns) ∧ s.runs[n]? = some rid
/-- The reply to round 1: rid and the pairwise keys. In place of Own on the nonce, no other process holds the place. Two old parties
keep their stored key (specs/moulin-majority-bytes.md, section 9). -/
noncomputable def firstReply (s : World) (h : Nat) (P : Proc) (ns : Id → Nat) (intact : Id → Bool) (known : Strm) : CP :=
  let old := P.hd.kind ≠ .keygen ∧ P.i.val < 128
  let link := fun j : Id => if old ∧ j.val < 128 then (match s.disk P.p with | some d => d.link j | none => false) else intact j
  let rid : Rid := ⟨P.hd, P.name, ns⟩
  let go := fun (s : World) (n : Nat) => askOut (.join n P.i link known (if old ∧ P.i ∈ (U.par P.hd).S then some P.p else none)) fun o =>
    (.ret (.out o, s.put h { P with run := some (n, ns), link := link }) : CP)
  if Taken s rid P.i then refuse s h P none else
  match s.runs.idxOf? rid with
  | some n => go s n
  | none => if cap.run ≤ s.runs.length then Prog.fail else
      .ask (.new (U.par P.hd)) fun _ => go { s with runs := s.runs ++ [rid] } s.runs.length

/-- The forms of a task. -/
def HeadForm (hd : Head) : Prop :=
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ (U.com hd.desc).T ≤ hd.S.length ∧
  (hd.kind = .keygen → hd.S = (U.com hd.desc).parties) ∧ (hd.kind = .batch → hd.K = 32 ∧ hd.kap ≠ 0 ∧ (hd.kap ≠ 0 → 2 ≤ hd.kap ∧
    2 * ((U.com hd.desc).f + hd.kap - 1) + 1 ≤ hd.S.length ∧ (U.com hd.desc).T ≤ hd.w ∧ hd.w ≤ hd.S.length)) ∧
  (hd.kind = .reshare → hd.desc ≠ hd.newDesc)
/-- A look at round 2. It opens the run if it is new. -/
noncomputable def preview (s : World) (rid : Rid) (i : Id) (link : Id → Bool) (known : Strm) : CP :=
  let go := fun (s : World) (n : Nat) => askOut (.peek n i link known) fun o => (.ret (.out o, s) : CP)
  if ¬ HeadForm U rid.hd then quiet s else
  match s.runs.idxOf? rid with
  | some n => go s n
  | none => if cap.run ≤ s.runs.length then Prog.fail else
      .ask (.new (U.par rid.hd)) fun _ => go { s with runs := s.runs ++ [rid] } s.runs.length

/-- All honest parties. named: applications give only approvals that name the signer set (level 4). -/
noncomputable def ctrl (named : Bool) (s : World) : Cmd → CP
  | .hash x => (liftV (askH x)).map fun y => (.y y, s)
  | .okRun p a => quiet { s with okRun := (p, a) :: s.okRun }
  | .approve p a =>
    if a.M.head? = some 255 ∨ (named ∧ a.set = none) then quiet s
    else quiet { s with appr := (p, a) :: s.appr, log := .approved p a :: s.log }
  | .withdraw p a => quiet { s with appr := s.appr.filter (· ≠ (p, a)) }
  | .holds r b => quiet { s with holds := (r, b) :: s.holds }
  | .peek hd name ns i link known => preview U cap s ⟨hd, name, ns⟩ i link known
  | .task p hd name =>
    let new := hd.kind = .reshare ∧ p.1 = hd.newDesc
    let P : Proc := { p := p, hd := hd, name := name, i := if new then newId p.2 else oldId p.2, key := hd.kh }
    if ¬ (p.2.val < (U.com p.1).N ∧ (U.com p.1).cor p.2 = false ∧ Admit U s p hd name) then quiet s
    else if hd.kind = .batch then .ret (.nonce s.procs.length, { s with procs := s.procs ++ [P] })
    else match s.okRun.find? fun x => x.1 = p ∧ Grants p hd name x.2 with
      | some x => .ret (.nonce s.procs.length, { s with procs := s.procs ++ [P], okRun := s.okRun.erase x })
      | none => quiet s
  | .drop h => match s.procs[h]? with | some P => quiet (s.put h { P with dead := true }) | none => quiet s
  | .first h ns intact known => match s.procs[h]? with
    | some P => if P.dead ∨ P.run.isSome then quiet s else firstReply U cap s h P ns intact known
    | none => quiet s
  | .fin h => match s.procs[h]? with
    | some P => (match P.dead, P.run, P.cs with
      | false, some (n, ns), none => askOut (.fin n P.i) (coordinator U cap s h P n ns)
      | _, _, _ => quiet s)
    | none => quiet s
  | .reply h x => match s.procs[h]? with
    | some P => (match P.dead, P.run, P.cs with
      | false, some (n, ns), none => askOut (.reply n P.i x) (coordinator U cap s h P n ns)
      | false, some (n, ns), some cs => (match P.hd.kind with
        | .keygen => keygenPost U E s h P n ns cs x
        | .batch => batchPost U s h P n cs x
        | .reshare => lastEcho U s h P n cs x)
      | _, _, _ => quiet s)
    | none => quiet s
  | .request h I M => match s.procs[h]? with
    | some P => (match P.dead, P.run, P.cs, P.key with
      | false, some (n, _), some cs, some k => begin U s h P n cs k I M
      | _, _, _, _ => quiet s)
    | none => quiet s
  | .phase h t x => match s.procs[h]? with
    | some P => (match P.dead, P.run, P.cs, P.key, P.phases[t]? with
      | false, some (n, _), some cs, some k, some φ => if φ.over then quiet s else online U E s h P n cs k t φ x
      | _, _, _, _, _ => quiet s)
    | none => quiet s
  | .free h t j x => keyed s h t j x
end

end E2E
