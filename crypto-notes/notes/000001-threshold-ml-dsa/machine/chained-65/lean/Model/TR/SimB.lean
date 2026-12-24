import Model.TR.SimA
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1} [Tb K]

section
variable (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat)
/-- A program over the store, on the simulator's own store. -/
noncomputable def loc (σ : Sh K) {α : Type} (T : BP K α) : M K α := fun x => T.via (locImpl cd nk cm σ.shown) x
/-- A step of the real code that reads public parts only. -/
noncomputable def asIs (σ : Sh K) (T : RP K) : SP K := (loc cd nk cm σ T).bind fun r => .ret (r.1, { σ with w := r.2 })
/-- Echo tags on th for the entry v, and their keys. -/
noncomputable def sTags (P : RProc K) (th : Y) (tl : List (Tn × Id)) (v : Vec) : M K (List (Id × Bytes) × List (GK K)) :=
  .get fun b => let ks := tl.map fun x => ((b.name (P.pk x.2), .echo x.1 P.i x.2 th (tval (P.at U).f x.1 v x.2)) : GK K)
    (eachM gam ks).bind fun zs => .ret ((tl.zip zs).map fun x => (x.1.2, x.2.take 32), ks)

/-- The ideal process for the place of P, with its approval just in time, joins its run. -/
noncomputable def join (σ : Sh K) (P : RProc K) (rid : Y) : M K (Sh K) :=
  if (look σ.hs (rid, P.i)).isSome then .ret σ else .get fun b =>
  let r := σ.rid cap P.hd P.name rid; let p := partyAt r.hd P.i
  M.bind (if P.hd.kind = .batch then .ret (.out .quiet)
    else idl (.okRun p ⟨r.name, r.hd.desc, if P.hd.kind = .keygen then r.hd.desc else r.hd.newDesc, r.hd.kh⟩)) fun _ =>
  (idl (.task p r.hd r.name)).bind fun a => match a with
    | .nonce h => (fetchK U b P rid).bind fun kn =>
        (idl (.first h r.ns (fun _ => true) kn)).bind fun _ => .ret { σ with hs := ((rid, P.i), h) :: σ.hs }
    | _ => .fail
/-- Enter the planned answers l, whose missing parts the view v shows. -/
noncomputable def teach (σ : Sh K) (v : View) (l : List (GK K × Sl)) : M K Unit :=
  (eachM (fun e : GK K × Sl => match look σ.rest e.1 with | some z => learn e.1 (fill v e.2 z) | none => .fail) l).bind fun _ => .ret ()
/-- All planned streams but the late ones, which no disclosure shows. -/
def notLate (e : GK K × Sl) : Bool := match e.1.2 with | .late .. => false | _ => true
/-- End at the ideal process of place j. -/
noncomputable def burn1 (rid : Y) (σ : Sh K) (j : Id) : M K (Sh K) :=
  match σ.two.find? fun P => P.rid = some rid ∧ P.i = j with
  | none => .fail
  | some P => (join U cap σ P rid).bind fun σ => (idl (.fin (σ.proc rid j))).bind fun a => match a with
    | .out (.disclose v) => .get fun b => (teach σ v ((planS U σ.alts b P rid).filter notLate ++ (look σ.blk (rid, j)).getD [])).bind fun _ => .ret σ
    | _ => .fail
noncomputable def burnAll (rid : Y) : List Id → Sh K → M K (Sh K)
  | [], σ => .ret σ
  | j :: l, σ => (burn1 U cap rid σ j).bind (burnAll rid l)
/-- The disclosures of a batch open. After the echo committed has opened this ends the simulation. -/
noncomputable def burn (σ : Sh K) (rid : Y) (hd : Head) : M K (Sh K) :=
  if rid ∈ σ.burnt then .ret σ else if (look σ.line (rid, (U.par hd).k + 8)).isSome then .fail else
  (burnAll U cap rid ((U.par hd).hon (U.par hd).places) σ).bind fun σ => .ret { σ with burnt := rid :: σ.burnt }
/-- The message of P in a batch whose disclosures have opened. -/
noncomputable def byHand (P : RProc K) (rid : Y) : M K Msg := .get fun b =>
  (readS b rid ((fcalls (U.par P.hd) P.i P.pk P.rk).filter (·.2.1 ≠ .late))).bind fun kn => (eachM (fun e => look' e.1) (planD b P rid)).bind fun bs =>
    .ret ((U.par P.hd).send (view (alone (U.par P.hd) P.i).C (omOf bs) P.i ⟨fun _ => true, kn, .nil⟩) .nil P.i (P.t.tr P.i))
/-- The audited dithers, which the message m shows. -/
noncomputable def audit (σ : Sh K) (P : RProc K) (rid : Y) (m : Msg) : M K Unit :=
  let aud := audOf (U.par P.hd) ((P.t.tr P.i).map Reply.com)
  if m.seeds = [] then .ret () else
  teach σ ⟨S0, fun c => (look (aud.zip m.seeds) c).getD fun _ _ => 0⟩
    (((look σ.blk (rid, P.i)).getD []).filter fun e => match e.2 with | .b _ c => c.val ∈ aud | _ => false)
/-- The message that answers the reply x, from the ideal process. -/
noncomputable def pass (σ : Sh K) (ρ : Rec K) (x : Reply) : M K (Msg × Sh K) :=
  (join U cap σ ρ.P ρ.rid).bind fun σ => .get fun b => (idlMsg (planB b ρ) (.reply (σ.proc ρ.rid ρ.P.i) x)).bind fun u =>
    let σ := { σ with rest := u.2 ++ σ.rest, blk := if ρ.P.round = 3 then ((ρ.rid, ρ.P.i), planB b ρ) :: σ.blk else σ.blk }
    (audit U σ ρ.P ρ.rid u.1).bind fun _ => .ret (u.1, σ)
/-- The seal with the name n opens. Two th in one round of a run end the simulation, and so does the echo committed after
disclosures. -/
noncomputable def advance (σ : Sh K) (n : KN K) (ρ : Rec K) : M K (Inner × Sh K) :=
  let P := ρ.P
  M.bind (match ρ.x with
    | none => .ret ({}, σ)
    | some x =>
      if ∃ t, look σ.line (ρ.rid, P.round) = some t ∧ t ≠ P.th then .fail else
      let σ := { σ with line := ((ρ.rid, P.round), P.th) :: σ.line }
      if ρ.rid ∈ σ.burnt then (if (U.par P.hd).k + 8 ≤ P.round then .fail else (byHand U P ρ.rid).bind fun m => .ret (m, σ))
      else pass U cap σ ρ x) fun u =>
  (sTags U P P.th ρ.tl u.1.ent).bind fun tg => let m : Inner := ({ u.1 with seeds := [] }, tg.1)
    (patch n m).bind fun _ => .ret (m, { u.2 with msgs := (n, m) :: u.2.msgs, shown := tg.2 ++ u.2.shown })
/-- The names that the tag k makes due. -/
noncomputable def dueAt (b : ISt K) (k : GK K) : List (KN K) :=
  if isVal k.1 = false ∧ look b.priv k = none then
    ISt.due { b with priv := (k, (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)) :: b.priv } else []
/-- Make the ideal process at place j admit M': an approval, or the hash of its report. -/
noncomputable def grant (σ : Sh K) (hd : Head) (k : Key) (nm : Y) (rid : Y) (j : Id) (m : Bytes) : M K Ans :=
  let r := σ.rid cap hd (some nm) rid
  match m, r.name with
  | 255 :: b, .at _ old _ _ => idl (.holds ⟨r.hd.desc, r.name, k, old⟩ b)
  | _, _ => idl (.approve (partyAt r.hd j) ⟨r.name, m, none⟩)
/-- A phase has passed round 1 somewhere: pass the request on for all honest places. Two such phases on one attempt end the
simulation. -/
noncomputable def launch (σ : Sh K) (hd : Head) (k : Key) (nm : Y) (κ : Kap) : M K (Sh K) :=
  if κ ∈ σ.lau then .ret σ
  else if ∃ κ' ∈ σ.lau, κ'.1 = κ.1 ∧ ∃ a ∈ κ.2.2.1, a ∈ κ'.2.2.1 then .fail
  else (eachM (fun j => (grant cap σ hd k nm κ.1 j κ.2.2.2).bind fun _ => idl (.request (σ.proc κ.1 j) κ.2.2.1 κ.2.2.2))
      ((U.par hd).hon (U.par hd).S)).bind fun _ => .ret { σ with lau := σ.lau ++ [κ] }
/-- The message of place i on the reply x to round r + 1 of the phase κ: from the ideal process, once. The approval still stands
there. -/
noncomputable def phaseMsg (σ : Sh K) (i : Id) (κ : Kap) (r : Nat) (x : Reply) : M K (Msg × Sh K) :=
  match look σ.pm (κ, i, r) with
  | some m => .ret (m, σ)
  | none => (idlMsg [] (.phase (σ.proc κ.1 i) ((σ.lau.filter (·.1 = κ.1)).idxOf κ) x)).bind fun u =>
      .ret (u.1, { σ with pm := ((κ, i, r), u.1) :: σ.pm })
def toG (P : RProc K) (nm : Tn) : List (Tn × Id) := ((P.at U).G.filter (· ≠ P.i)).map fun j => (nm, j)
/-- The reply to the echo sign that the ideal process gets. -/
def signed : Reply := ⟨.nil, { Reply.nil.prv with ok := fun _ => true }⟩
/-- The sum n of a phase is about to open. -/
noncomputable def padvance (σ : Sh K) (n : KN K) (ρ : PRec K) : M K (Inner × Sh K) :=
  (launch U cap σ ρ.P.hd ρ.k ρ.nm ρ.κ).bind fun σ => (phaseMsg σ ρ.P.i ρ.κ 0 signed).bind fun u =>
  (sTags U ρ.P ρ.th (toG U ρ.P .wListed) u.1.ent).bind fun tg =>
  (patch n ({ ent := u.1.ent }, tg.1)).bind fun _ => .ret (({ ent := u.1.ent }, tg.1), u.2)
/-- What must happen before the sum n opens. -/
noncomputable def before (σ : Sh K) (w : Wt) (n : KN K) : M K (Sh K) :=
  match w with
  | some true => (match look σ.frecs n with | some e => burn U cap σ e.1 e.2 | none => .fail)
  | some false => (match look σ.recs n with | some ρ => (advance U cap σ n ρ).bind fun r => .ret r.2 | none => .fail)
  | none => match look σ.precs n with | some ρ => (padvance U cap σ n ρ).bind fun r => .ret r.2 | none => .fail
/-- The tags, one after the other; before each, the seal that it opens. -/
noncomputable def sVtags (P : RProc K) (y : Y) (w : Wt) : List Id → Sh K → M K (List (Id × Bytes) × Sh K)
  | [], σ => .ret ([], σ)
  | j :: l, σ => .get fun b =>
    M.bind (match dueAt b (b.name (P.pk j), .vtag P.i j y w) with
      | [] => .ret σ
      | [n] => before U cap σ w n
      | _ => .fail) fun σ =>
    (loc cd nk cm σ (getBig (.eval (P.pk j) (.vtag P.i j y w)))).bind fun z =>
    (sVtags P y w l σ).bind fun r => .ret ((j, z.take 48) :: r.1, r.2)
/-- emit. ρ holds the shadow before the send, ph a message of the right shape, and hs the audited seeds. -/
noncomputable def sEmit (σ : Sh K) (h : Nat) (ρ : Rec K) (ph : Msg) (hs : List Nat := []) : SP K :=
  let P := ρ.P; let G := peers U P.hd P.i (P.round + 1)
  (loc cd nk cm σ (tagHashes P P.th false (if Leaves U P then G else []))).bind fun hh =>
  (sVtags cd U cap nk cm P P.th false G σ).bind fun r => let σ := r.2
  (loc cd nk cm σ (getH (.vkey P.th P.i false (G.map fun j => (j, P.pk j))))).bind fun sk => .get fun b =>
  let n := b.name sk; let P' := { P with sk := sk, round := P.round + 1 }; let ρ' := { ρ with P := P' }
  let σ := if (look σ.recs n).isSome then σ else { σ with recs := (n, ρ') :: σ.recs }
  M.bind (if b.bytes n = none then .ret (((b.pend.find? (·.sk = n)).map (·.m)).getD (holder ph ρ.tl), σ)
    else match look σ.msgs n with | some m => .ret (m, σ) | none => advance U cap σ n ρ') fun u =>
  (loc cd nk cm u.2 (getBytes (.seal sk P.th P.i false u.1 hs))).bind fun c =>
    .ret (.sealed r.1 hh c, { u.2 with w := { u.2.w.put h P' with log := .tagged P.hd ρ.rid P.i P'.round P.th :: u.2.w.log } })
/-- rfin. -/
noncomputable def sFin (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) : SP K :=
  let G := (U.par P.hd).places.filter (· ≠ P.i)
  if ¬ (P.hd.kind = .batch ∧ ¬ P.t.dead P.i ∧ (P.t.tr P.i).length < (U.par P.hd).k + 6) then .ret (.quiet, σ) else
  (loc cd nk cm σ (tagHashes P rid true G)).bind fun hh => (sVtags cd U cap nk cm P rid true G σ).bind fun r => let σ := r.2
  (loc cd nk cm σ (getH (.vkey rid P.i true (G.map fun j => (j, P.pk j))))).bind fun sk => .get fun b =>
  let σ := { σ with frecs := (b.name sk, rid, P.hd) :: σ.frecs }
  M.bind (if b.bytes (b.name sk) = none then .ret σ else burn U cap σ rid P.hd) fun σ =>
  (loc cd nk cm σ (getBytes (.seal sk rid P.i true ({}, []) (P.seeds ++ P.rk.map (·.2))))).bind fun c =>
    .ret (.sealed r.1 hh c, { σ with w := { σ.w.put h { P with dead := true } with log := .failed P.hd rid P.i :: σ.w.log } })

def sNo (σ : Sh K) (h : Nat) (P : RProc K) (j : Option Id := none) : SP K :=
  .ret (match j with | some j => if P.hd.kind = .batch then .complaint j else .quiet | none => .quiet,
    { σ with w := σ.w.put h { P with dead := true } })
def sOk (σ : Sh K) (h : Nat) (P : RProc K) (v : Verdict) (k : (Id → Vec) → SP K) : SP K :=
  match v with | .drop => sNo σ h P none | .complain j => sNo σ h P (some j) | .ok e => k e
/-- The entry of the last message, which has opened if the sum has passed. -/
noncomputable def lastEnt (σ : Sh K) (b : ISt K) (P : RProc K) : Vec := ((look σ.msgs (b.name P.sk)).map (·.1.ent)).getD .nil
noncomputable def sReceive (σ : Sh K) (h : Nat) (P : RProc K) (x : RReply) (sum : Bytes) (rc : List Y) (k : Common → Y → Vec → SP K) :
    SP K :=
  let pl := listed U P.hd P.round
  (loc cd nk cm σ (getBig (.ro (.key [] (.rcpt (.later { x.x.prv with ok := fun _ => false } x.tags) sum))))).bind fun z =>
  (loc cd nk cm σ (if P.round = 2 then Prog.ret (decide (sum = [])) else getBit (K := K) (.sum P.sk sum))).bind fun ok =>
  if ¬ (rc.length = pl.length ∧ rc[pl.idxOf P.i]? = some z.y ∧ ok) then sNo σ h P else
  (loc cd nk cm σ (hashP (.view P.th { x.x.com with aux := [rc] }))).bind fun th => .get fun b =>
    k { x.x.com with aux := [rc] } th (lastEnt σ b P)
noncomputable def sEcho (σ : Sh K) (h : Nat) (P : RProc K) (th : Y) (nm : Tn) (sent : Vec) (len : Nat × Nat) (x : RReply)
    (k : (Id → Vec) → Priv → SP K) : SP K :=
  (loc cd nk cm σ (checks P.pk P.i th nm (P.at U).G x.x.com.ents x.tags)).bind fun ok =>
    if ¬ Clean (P.at U).G x.x.com then sNo σ h P else
    sOk σ h P ((P.at U).echo [] nm sent len (· = .none) ⟨x.x.com, { x.x.prv with ok := ok }⟩) fun e => k e { x.x.prv with ok := ok }
noncomputable def sSpread (σ : Sh K) (h : Nat) (P : RProc K) (th : Y) (nm : Tn) (sent : Vec) (x : RReply)
    (k : (Id → Vec) → Priv → SP K) : SP K :=
  (loc cd nk cm σ (checks P.pk P.i th nm (P.at U).G x.x.prv.sym x.tags)).bind fun ok =>
    if ¬ Clean [] x.x.com then sNo σ h P else
    sOk σ h P ((P.at U).spread [] nm sent ⟨x.x.com, { x.x.prv with ok := ok }⟩) fun e => k e { x.x.prv with ok := ok }
/-- A last reply is passed on once. -/
noncomputable def once (σ : Sh K) (rid : Y) (i : Id) (x : Reply) : M K (Sh K) :=
  if (rid, i) ∈ σ.fin then .ret σ else (idl (.reply (σ.proc rid i) x)).bind fun _ => .ret { σ with fin := (rid, i) :: σ.fin }
def zeros (a b : Nat) : Vec := ⟨List.replicate a 0, List.replicate b 0⟩
/-- The write under the name P.th, on the last reply x; then the echo stored. -/
noncomputable def sWrite (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (k : Key) (x : Reply) : SP K :=
  (once σ rid P.i x).bind fun σ =>
  let r := σ.rid cap P.hd P.name rid
  sEmit cd U cap nk cm { σ with
    names := σ.names ++ [(P.th, .at r.hd r.name r.ns cs, σ.num rid)]
    w := { σ.w with
      disk := upd σ.w.disk P.p (⟨P.th, P.name, k, .nil, fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j⟩ :: σ.w.disk P.p)
      log := .wrote P.hd P.p k :: σ.w.log } } h { P := { P with key := some k }, rid := rid, tl := toG U P .stored } {}
/-- The reply to the echo stored is passed on once, for the mark. -/
noncomputable def sLast (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (x : RReply) (sum : Bytes) (rc : List Y) : SP K :=
  sReceive cd U nk cm σ h P x sum rc fun c _ _ => sEcho cd U nk cm σ h P P.th .stored .nil (0, 0) x fun _ prv =>
    match P.key with
    | some k => M.bind (if (rid, P.i) ∈ σ.marked then .ret σ else (idl (.reply (σ.proc rid P.i) ⟨bare c, prv⟩)).bind fun _ =>
        .ret { σ with marked := (rid, P.i) :: σ.marked }) fun σ =>
      .ret (.report P.p.1 P.th k P.name, { σ with w := { σ.w.put h { P with dead := true } with marks := (P.p, P.th) :: σ.w.marks } })
    | none => .fail

noncomputable def sKeygen (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (x : RReply) (sum : Bytes) (rc : List Y) : SP K :=
  let a := P.at U; let g := groups a.f 1536
  if 26 ≤ cs.length then sLast cd U nk cm σ h P rid x sum rc else
  sReceive cd U nk cm σ h P x sum rc fun c th last =>
  let go := fun (c : Common) (prv : Priv) (v : Vec) (nm : Tn) => sEmit cd U cap nk cm σ h
    { P := { P with cs := some (cs ++ [c]), th := th }, rid := rid, x := some ⟨c, prv⟩, tl := toG U P nm } { ent := v }
  if cs.length = 22 then
    if ¬ (c.sum.Len (2865, 2865) ∧ c.word = .none ∧ Clean [] c) then sNo σ h P
    else go c { x.x.prv with ok := fun _ => false } (zeros 12 0) .omega
  else if cs.length = 23 then
    sEcho cd U nk cm σ h P P.th .omega last (12, 0) x fun e prv =>
      (loc cd nk cm σ (each (fun l => getBig (.ro (.pub (.tie rid (valV a.G e (12, 0)).p l)))) (List.range 49))).bind fun bs =>
        go { c with word := .tie (bs.map fun b : Big => tab 2816 fun n => ((b.byte n % 16 : Nat) : Int) - 8) } prv (zeros 0 1536) .Tz
  else if cs.length = 24 then sSpread cd U nk cm σ h P P.th .Tz last x fun _ prv => go c prv (zeros 51 (g + 49)) .T
  else
    sEcho cd U nk cm σ h P P.th .T last (51, g + 49) x fun e prv =>
      let tt := readLong ptQ a.f a.G (fun j => (e j).q) 1536; let o := valV a.G e (51, g + 49); let d := (cs.getD 22 .nil).sum
      if ¬ KeyTie ⟨o.p, o.q.drop g⟩ d (tieOf (cs.getD 23 .nil).word) then sNo σ h P
      else sWrite cd U cap nk cm σ h { P with cs := some (cs ++ [bare c]), th := th } rid (cs ++ [bare c])
        ⟨rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p,
          moveT (E.xa (rhoOf (valV a.G (cs.getD 23 .nil).ents (12, 0)).p)) tt (dOf d)⟩ ⟨bare c, prv⟩
noncomputable def sBatch (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (x : RReply) (sum : Bytes) (rc : List Y) : SP K :=
  let a := P.at U; let g := groups a.f 2816; let gq := groups a.f (1536 * P.hd.K)
  if (U.par P.hd).k + 9 ≤ cs.length then .ret (.quiet, σ) else
  sReceive cd U nk cm σ h P x sum rc fun c th last =>
  if cs.length = (U.par P.hd).k + 7 then sSpread cd U nk cm σ h P P.th .load last x fun _ prv => sEmit cd U cap nk cm σ h
    { P := { P with cs := some (cs ++ [c]), th := th }, rid := rid, x := some ⟨c, prv⟩, tl := toG U P .loaded } { ent := zeros g gq }
  else sEcho cd U nk cm σ h P P.th .loaded last (g, gq) x fun e prv =>
    (once σ rid P.i ⟨bare c, prv⟩).bind fun σ => .ret (.quiet, { σ with w := σ.w.put h { P with
      cs := some (cs ++ [bare c]), th := th, st := readLong ptP a.f a.G (fun j => (e j).p) 2816
      wh := readLong ptQ a.f a.G (fun j => (e j).q) (1536 * P.hd.K), unused := (U.par P.hd).codes cs, phases := [], psk := [] } })

/-- Form, Own on the last entry, Auth on the bits of the reply, and the tests. -/
noncomputable def verdict (R : Par) (i : Id) (tr : List Reply) (last : Vec) (x : Reply) : Verdict :=
  if ¬ (R.Form i tr.length x ∧ ∀ L, R.lst tr.length = some L → i ∈ L.snd → x.com.ents i = last) then .drop else
  match (alone R i).falseTags [] J0 i tr x with
  | j :: _ => .complain j
  | [] => if R.test (tr.map (·.com)) x.com then .ok x.com.ents else .drop
/-- The seed of the wide integers, as a handle. -/
noncomputable def newSeed (P : RProc K) (th : Y) (r : Nat) : BP K (Option Nat) :=
  if P.hd.kind = Kind.keygen ∧ r = 21 then (getH (.derive P.sv (.seed th P.i 0))).map some else .ret none
/-- The echo of round 3 has no entry, and one of these messages can open without the others: its tags count as shown at once. -/
def early (b : ISt K) (P : RProc K) (th : Y) (r : Nat) (tl : List (Tn × Id)) : List (GK K) :=
  if r = 0 then tl.map fun e => (b.name (P.pk e.2), .echo e.1 P.i e.2 th .nil) else []
noncomputable def sRun (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (x : RReply) (sum : Bytes) (rc : List Y) : SP K :=
  let R := U.par P.hd; let tr := P.t.tr P.i; let r := tr.length
  if P.t.dead P.i ∨ R.stop P.i ≤ r then .ret (.quiet, σ) else
  sReceive cd U nk cm σ h P x sum rc fun c th last =>
  if ¬ (Word.outer c.word ∧ Clean (((R.lst r).map (·.snd)).getD []) c) then sNo σ h P else
  (loc cd nk cm σ (newSeed P th r)).bind fun sd => (loc cd nk cm σ (innerWord R P rid r c.word)).bind fun wd =>
  (loc cd nk cm σ (runChecks R P r x)).bind fun ok =>
  let x' : Reply := ⟨innerCom P r c wd, { x.x.prv with ok := ok }⟩
  let tr' := tr ++ [x']; let cs := tr'.map Reply.com; let s := σ.w
  let P' := { P with th := th, t := { P.t with tr := upd P.t.tr P.i tr' } }
  let no := fun (a : RAns K) => (.ret (a, { σ with w := s.put h { P with t := { P.t with dead := upd P.t.dead P.i true } } }) : SP K)
  match verdict R P.i tr last x' with
  | .drop => no .quiet
  | .complain j => no (if R.kind = .batch then .complaint j else .quiet)
  | .ok _ =>
    if ¬ (r + 1 = R.stop P.i ∧ R.keeps P.i) then
      let tl := ((alone R P.i).newTags J0 P.i tr' {}).map fun g : Tag => (g.nm, g.j)
      .get fun b => sEmit cd U cap nk cm { σ with shown := early b P th r tl ++ σ.shown } h
        { P := P', rid := rid, x := some x', seed := sd, tl := tl } (R.send V0 .nil P.i tr') (audited R P (R.send V0 .nil P.i tr') tr')
    else match P.hd.kind, P.hd.kh with
      | .keygen, _ => if rid ∉ s.kgs ∧ cap.kg ≤ s.kgs.length then .fail else
          sEmit cd U cap nk cm { σ with w := { s with kgs := if rid ∈ s.kgs then s.kgs else s.kgs ++ [rid] } } h
            { P := { P' with cs := some cs }, rid := rid, x := some x', seed := sd } { sum := zeros 2865 2865 }
      | .batch, _ => if rid ∉ s.bats ∧ cap.blk < s.blocks + P.hd.K / 4 then .fail else
          sEmit cd U cap nk cm { σ with w := { s with
              bats := if rid ∈ s.bats then s.bats else rid :: s.bats
              blocks := if rid ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4 } } h
            { P := { P' with cs := some cs }, rid := rid, x := some x', seed := sd, tl := toG U P .load } { ent := zeros 2816 (1536 * P.hd.K) }
      | .reshare, some k => sWrite cd U cap nk cm σ h { P' with cs := some cs } rid cs k x'
      | .reshare, none => .fail
end

end E2E.TR
