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
  let a := P.at U n (cs, none); let cs' := cs ++ [x.com]; let a' := P.at U n (cs', none); let g := groups a.f 2048
  let ρ := fun c : Common => rhoOf (valV a.G c.ents (12, 0)).p
  if cs.length = 22 then
    if ¬ (x.com.sum.Len (3926, 3926) ∧ x.com.word = .none) then refuse s h P none else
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
    onOk s h P (a.echo s.tags .T P.sent (88, g + 86) (· = .none) x) fun e =>
      let tt := readLong ptQ a.f a.G (fun j => (e j).q) 2048; let o := valV a.G e (88, g + 86); let d := (cs.getD 22 .nil).sum
      if ¬ KeyTie ⟨o.p, o.q.drop g⟩ d (tieOf (cs.getD 23 .nil).word) then refuse s h P none
      else write U s h P n ns cs' ⟨ρ (cs.getD 23 .nil), moveT (E.xa (ρ (cs.getD 23 .nil))) tt (dOf d)⟩ d
  else lastEcho U s h P n cs x

/-- The replies to the last two rounds of a batch. cs holds k + 7 common parts at the commit point (16, or 17 if packed), and two
more when the batch is ready. -/
noncomputable def batchPost (s : World) (h : Nat) (P : Proc) (n : Nat) (cs : List Common) (x : Reply) : CP :=
  let a := P.at U n (cs, none); let cs' := cs ++ [x.com]; let g := groups a.f 3840; let gq := groups a.f (2048 * P.hd.K)
  if cs.length = (U.par P.hd).k + 7 then
    onOk s h P (a.spread s.tags .load P.sent x) fun e =>
      let v := valV a.G e (g, gq)
      say (s.put h { P with cs := some cs', sent := v } ((P.at U n (cs', none)).mkTags .loaded fun _ => v)) { ent := v }
  else if cs.length = (U.par P.hd).k + 8 then
    onOk s h P (a.echo s.tags .loaded P.sent (g, gq) (· = .none) x) fun e =>
      quiet (s.put h { P with
        cs := some cs', st := readLong ptP a.f a.G (fun j => (e j).p) 3840
        wh := readLong ptQ a.f a.G (fun j => (e j).q) (2048 * P.hd.K) })
  else quiet s

/-- What a step of the run gives to the process. -/
noncomputable def coordinator (s : World) (h : Nat) (P : Proc) (n : Nat) (ns : Id → Nat) : RunOut → CP
  | .pass _ cs first => passed U cap s h P n ns cs first
  | o => .ret (.out o, s)

def World.Said (s : World) (n : Nat) (j : Id) (w : What) (v : Vec) : Prop := (n, j, w, v) ∈ s.said
/-- The entries e fit degree f, and more than f of them were said by honest holders, for forms with ok. -/
def Seen (s : World) (R : Par) (n : Nat) (ok : What → Prop) (e : Id → Vec) (len : Nat) : Prop :=
  (∀ j ∈ R.S, (e j).Len (len, 0)) ∧ FitV R.f R.S e (len, 0) ∧
    ∃ H : List Id, H.Nodup ∧ H ⊆ R.hon R.S ∧ R.f < H.length ∧ ∀ j ∈ H, ∃ w, ok w ∧ s.Said n j w (e j)
/-- A step of a phase at the ready process P of run n. A failed test is quiet. -/
noncomputable def online (s : World) (P : Proc) (n : Nat) (cs : List Common) (k : Key) (x : Say) : CP :=
  let R := U.par P.hd
  let go := fun (c : Prop) (w : What) => if ¬ c then quiet s else
    askVec (.form n P.i w) fun v => say { s with said := (n, P.i, w, v) :: s.said } { ent := v }
  match x with
  | .psi I M => go (Shape I ∧ phNo I < R.nph cs ∧ Fresh (s.Said n) I M) (.psi I M)
  | .v I M e => if ¬ (Shape I ∧ Seen s R n (· = .psi I M) e 10) then quiet s else
    (liftV ((muProg k M).bind fun μ => picksOf E (E.xa k.ρ) R cs P.wh μ (valV R.S e (10, 0)).p I)).bind fun o => match o with
      | none => quiet s
      | some L => go True (.v P.st I (withKits I (R.kits cs I) L))
  | .row I e => go (Seen s R n (What.isV I) e (2 * (nonces I).length)) (.row (R.partySlot P.i) I (R.opens cs I e))
  | .shut I y => if ¬ ShutOk (s.Said n) P.i I y then quiet s else
    .ask (.encResp n P.i I y) fun a => match a with | .bytes b => say s { encResps := [b] } | _ => Prog.fail
  | .key I g y => go (g < 2 * (nonces I).length ∧ Tested (s.Said n) I) (.key I g y)
  | .chk I j ys => go (j < (nonces I).length ∧ Tested (s.Said n) I) (.chk (R.partySlot P.i) I j ys)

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
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ Sizes (U.com hd.desc) hd ∧
  (hd.kind = .keygen → hd.S = (U.com hd.desc).parties) ∧ (hd.kind = .batch → hd.K = 32 ∧ hd.kap ≠ 0 ∧ (hd.kap ≠ 0 → 1 ≤ hd.kap ∧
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

/-- All honest parties. Approvals of messages are logged and not read. -/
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
  | .say h x => match s.procs[h]? with
    | some P => (match P.run, P.cs, P.key with
      | some (n, _), some cs, some k => if P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 9 then online U E s P n cs k x else quiet s
      | _, _, _ => quiet s)
    | none => quiet s
end

end E2E
