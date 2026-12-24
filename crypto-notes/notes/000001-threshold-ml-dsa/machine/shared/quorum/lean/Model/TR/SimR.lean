import Model.TR.SimH
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1} [Tb K]

section
variable (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat)
/-- The new pairwise keys of P toward honest places whose ciphertext is not the partner's, if they are not yet listed. -/
noncomputable def newAlts (alts : List (Y × KN K)) (b : ISt K) (P : RProc K) (rid : Y) (ns : Id → Y) (cts : Id → K.CT) :
    List (Y × KN K) :=
  (((keyPlaces (U.par P.hd) P.i).filter fun j => (U.par P.hd).C j = false ∧ ¬ TrueCt b (P.hd, P.name) (ns j) j P.i P.p (cts j)).map
    fun j => (rid, b.name (P.pk j))).filter (· ∉ alts)
/-- The known streams, with the numbers of the keys that P holds alone. -/
noncomputable def withAlt (alts : List (Y × KN K)) (b : ISt K) (P : RProc K) (kn : Strm) : Strm :=
  ⟨fun l u j n => if l = .late ∧ u = P.i ∧ (U.par P.hd).C j = false then
      (match kix alts b P j with | .inr e => if h : n < 4 then e.2 ⟨n, h⟩ else 0 | .inl _ => 0) else kn.p l u j n, kn.q⟩
/-- Round 2 comes from a look at the ideal run. -/
noncomputable def sFirst (σ : Sh K) (h : Nat) (P : RProc K) (ns : Id → Y) (cts : Id → K.CT) (rc : List Y) : SP K :=
  let s := σ.w
  (loc cd nk cm σ (keysUp U cap s P ns cts rc)).bind fun u => match u with
  | none => sNo σ h P
  | some (rid, th, pk, rk) => (loc cd nk cm σ (binds U P rid th rk)).bind fun bd => .get fun b =>
    let P' := { P with pk := pk, rk := rk, seeds := bd.1, rid := some rid, rc := rc, th := th, round := 2 }
    let σ := { σ with
      w := { s.put h P' with rids := if rid ∈ s.rids then s.rids else s.rids ++ [rid] }
      two := P' :: σ.two, alts := σ.alts ++ newAlts U σ.alts b P' rid ns cts }
    let r := σ.rid cap P.hd P.name rid
    (fetchK U b P' rid).bind fun kn =>
    (idlMsg (planS U σ.alts b P' rid) (.peek r.hd r.name r.ns P.i (fun j => (kix σ.alts b P' j).isLeft) (withAlt U σ.alts b P' kn))).bind
      fun m => .ret (.msg m.1 [] bd.2, { σ with rest := m.2 ++ σ.rest })

noncomputable def pregSh (σ : Sh K) (n : KN K) (ρ : PRec K) : Sh K :=
  if (look σ.precs n).isSome then σ else { σ with precs := (n, ρ) :: σ.precs }
/-- vtags; before each tag, the seal that it opens. -/
noncomputable def pVtags (P : RProc K) (y : Y) (out : Bool) : List Id → Sh K → M K (List (Id × Bytes) × Sh K)
  | [], σ => .ret ([], σ)
  | j :: l, σ => .get fun b =>
    M.bind (match dueAt b (b.name (P.pk j), if out then .vtag P.i j y none else .vtag j P.i y none) with
      | [] => .ret σ
      | [n] => before U cap σ none n
      | _ => .fail) fun σ =>
    (loc cd nk cm σ (getBig (.eval (P.pk j) (if out then .vtag P.i j y none else .vtag j P.i y none)))).bind fun z =>
    (pVtags P y out l σ).bind fun r => .ret ((j, z.take 64) :: r.1, r.2)
/-- The first message, on th, under the sum over G. Q is the shadow after it, given its sum. -/
noncomputable def sSeal (σ : Sh K) (h : Nat) (ρ : PRec K) (th : Y) (G : List Id) (Q : Nat → RProc K) : SP K :=
  let P := ρ.P
  (pVtags cd U cap nk cm P th true (mates U P.hd P.i) σ).bind fun r =>
  (loc cd nk cm r.2 (getH (.vkey th P.i none (G.map fun j => (j, P.pk j))))).bind fun sk => .get fun b =>
  M.bind (if b.bytes (b.name sk) = none then .ret (((b.pend.find? (·.sk = b.name sk)).map (·.m)).getD
      (holder { ent := zeros 10 0 } (toG U P .wListed)), pregSh r.2 (b.name sk) ρ)
    else padvance U (pregSh r.2 (b.name sk) ρ) (b.name sk) ρ) fun u =>
  (loc cd nk cm u.2 (getBytes (.seal sk th P.i none u.1 []))).bind fun c => .ret (.sealed r.1 [] c, { u.2 with w := u.2.w.put h (Q sk) })
noncomputable def sBegin (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (k : Key) (ms : Bytes) (I : List Nat)
    (m : Bytes) : SP K :=
  if ¬ (P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 9 ∧ Shape I ∧ (∀ t ∈ I, t ∈ P.unused) ∧ Masks U P.hd P.i ms) then
    .ret (.quiet, σ) else
  (loc cd nk cm σ (liftB (muProg k m))).bind fun μ => (loc cd nk cm σ (hashP (.sign P.th I (ms ++ m)))).bind fun th =>
  (loc cd nk cm σ (hashP (.view th .nil))).bind fun th' =>
  let lg := .begun P.hd rid P.i P.th I (ms ++ m) :: I.map (fun a => .started rid P.i a th) ++ σ.w.log
  sSeal cd U cap nk cm { σ with w := { σ.w with log := lg } } h ⟨P, (rid, P.th, I, ms ++ m), th'⟩ th
    (bound U P.hd P.i ms) fun sk => { P with
      unused := P.unused.filter (· ∉ I), psk := P.psk ++ [sk]
      phases := P.phases ++ [{ I := I, ms := ms, M := m, μ := μ, th1 := th, th := th' }] }
noncomputable def sUnseal (σ : Sh K) (P : RProc K) (φ : RPhase) (tags : Id → Bytes) : SP K :=
  let G := mates U P.hd P.i
  if φ.r ≠ 1 then .ret (.quiet, σ) else
  (loc cd nk cm σ (each (fun j => getBit (.check (P.pk j) (.vtag j P.i φ.th1 none) 64 (tags j))) G)).bind fun bs =>
  let L := ((G.zip bs).filter (·.2)).map (·.1)
  if ¬ Wide U P.hd P.i φ.ms L then .ret (.said [maskOf L], σ) else
  (pVtags cd U cap nk cm P φ.th1 false (bound U P.hd P.i φ.ms) σ).bind fun t => .ret (.said [maskOf L, sumOf (t.1.map (·.2))], t.2)
/-- The places l say their shares of the seed. -/
noncomputable def seedsOf (κ : Kap) : List Id → Sh K → M K (Sh K)
  | [], σ => .ret σ
  | j :: l, σ => (seedOf σ κ j).bind fun u => seedsOf κ l u.2
/-- A string under a key, from the ideal process. -/
noncomputable def sShut (σ : Sh K) (rid : Y) (i : Id) (I : List Nat) (y : Shut) : M K Bytes :=
  (idlMsg [] (.say (σ.proc rid i) (.shut I y))).bind fun u => .ret (u.1.encResps.headD [])
/-- Once the sum has passed, the request is launched. -/
noncomputable def sOne (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (k : Key) (t : Nat) (φ : RPhase)
    (x : RReply) (sum : Bytes) : SP K :=
  let R := U.par P.hd; let e := x.x.com.ents; let κ : Kap := (rid, P.th, φ.I, φ.ms ++ φ.M)
  (loc cd nk cm σ (getBit (.sum (P.psk.getD t 0) sum))).bind fun ok => if ¬ ok then .ret (.quiet, σ) else
  (loc cd nk cm σ (checks P.pk P.i φ.th .wListed R.S e x.tags)).bind fun tg => (seedOf σ κ P.i).bind fun u =>
  if ¬ Counted R P.i u.1 10 x.x.com tg then .ret (.quiet, u.2) else
  (seedsOf κ ((R.hon R.S).filter tg) u.2).bind fun σ =>
  (loc cd nk cm σ (liftB (picksOf E (E.xa k.ρ) R cs P.wh φ.μ (valV R.S e (10, 0)).p φ.I))).bind fun o => match o with
    | none => .ret (.msg {} [] [], σ)
    | some L => (loc cd nk cm σ (hashP (.view φ.th (bare x.x.com)))).bind fun th =>
      (speak σ rid P.i (.v φ.I φ.M e) (.v P.st φ.I (withKits φ.I (R.kits cs φ.I) L))).bind fun v =>
      (sTags U P th (toG U P (.gv L)) v.1).bind fun tags => .ret (.msg { ent := v.1 } tags.1 [], { v.2 with
        w := v.2.w.put h { P with phases := P.phases.set t { φ with th := th, r := 2, sent := v.1, picks := L } } })
noncomputable def sTwo (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (t : Nat) (φ : RPhase) (x : RReply) (lk : Nat) :
    SP K :=
  let R := U.par P.hd; let e := x.x.com.ents; let L := R.opens cs φ.I e
  (loc cd nk cm σ (checks P.pk P.i φ.th (.gv φ.picks) R.S e x.tags)).bind fun tg =>
  if ¬ Counted R P.i φ.sent (2 * (nonces φ.I).length) x.x.com tg then .ret (.quiet, σ) else
  (speak σ rid P.i (.row φ.I e) (.row (R.partySlot P.i) φ.I L)).bind fun v =>
  (eachM (fun y => (sShut v.2 rid P.i φ.I y).bind fun b => .ret (sent lk y b)) (shuts (R.partySlot P.i) φ.I L φ.picks)).bind fun l =>
    .ret (.msg { ent := v.1 } [] l, { v.2 with w := v.2.w.put h { P with phases := P.phases.set t { φ with r := 3 } } })
noncomputable def sCheck (σ : Sh K) (P : RProc K) (rid : Y) (φ : RPhase) (j : Nat) (ys : List FP) : SP K :=
  if ¬ (φ.r = 3 ∧ j < (nonces φ.I).length ∧ ys.length = 11 * (mates U P.hd P.i).length) then .ret (.quiet, σ) else
  (speak σ rid P.i (.chk φ.I j ys) (.chk ((U.par P.hd).partySlot P.i) φ.I j ys)).bind fun v => .get fun b =>
  (eachM (fun x : Id × Nat => if v.1.p.getD x.2 0 = 0 then .ret (List.replicate 32 0) else
    (gam (b.name (P.pk x.1), ticketCall rid P.i x.1 (phNo φ.I) j (slot11 ys x.2))).bind fun z => .ret (z.take 32))
    (mates U P.hd P.i).zipIdx).bind fun l => .ret (.said [l.flatten], v.2)
noncomputable def sFree (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (t : Nat) (φ : RPhase) (g : Nat) (bit : Bool) (x : List FP) : SP K :=
  let ph := P.phases.set t { φ with over := true }
  if 2 * (nonces φ.I).length ≤ g then .ret (.quiet, { σ with w := σ.w.put h { P with phases := ph } })
  else if φ.r ≠ 3 then .ret (.quiet, σ) else
  (speak σ rid P.i (.key φ.I g x) (.key φ.I g x)).bind fun v => if v.1.p = [] then sNo v.2 h P else
  (eachM (sShut v.2 rid P.i φ.I) (if bit then [.encResp g (φ.picks.getD g 0)] else [])).bind fun l => .ret (.msg {} [] l,
    { v.2 with w := v.2.w.put h { P with phases := ph, unused := returns (P.phases.flatMap (·.I)) P.unused φ.I g } })
noncomputable def sPhase (σ : Sh K) (h t : Nat) (f : RProc K → Y → List Common → Key → RPhase → SP K) : SP K :=
  match σ.w.procs[h]? with
  | some P => (match P.dead, P.rid, P.cs, P.hd.kh, P.phases[t]? with
    | false, some rid, some cs, some k, some φ => if φ.over then .ret (.quiet, σ) else f P rid cs k φ
    | _, _, _, _, _ => .ret (.quiet, σ))
  | none => .ret (.quiet, σ)

noncomputable def sstep0 (named : Bool) (σ : Sh K) : RCmd K → SP K
  | .first h ns cts rc => match σ.w.procs[h]? with
    | some P => if P.dead ∨ P.rid.isSome then .ret (.quiet, σ) else sFirst cd U cap nk cm σ h P ns cts rc
    | none => .ret (.quiet, σ)
  | .fin h => match σ.w.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs with
      | false, some rid, none => sFin cd U cap nk cm σ h P rid
      | _, _, _ => .ret (.quiet, σ))
    | none => .ret (.quiet, σ)
  | .reply h x sum rc => match σ.w.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs with
      | false, some rid, none => sRun cd U cap nk cm σ h P rid x sum rc
      | false, some rid, some cs => (match P.hd.kind with
        | .keygen => sKeygen cd U cap E nk cm σ h P rid cs x sum rc
        | .batch => sBatch cd U cap nk cm σ h P rid cs x sum rc
        | .reshare => sLast cd U nk cm σ h P rid x sum rc)
      | _, _, _ => .ret (.quiet, σ))
    | none => .ret (.quiet, σ)
  | .request h ms I m => match σ.w.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs, P.hd.kh with
      | false, some rid, some cs, some k => sBegin cd U cap nk cm σ h P rid cs k ms I m
      | _, _, _, _ => .ret (.quiet, σ))
    | none => .ret (.quiet, σ)
  | .unseal h t tags => sPhase σ h t fun P _ _ _ φ => sUnseal cd U cap nk cm σ P φ tags
  | .phase h t x sum lk => sPhase σ h t fun P rid cs k φ => if φ.r = 1 then sOne cd U E nk cm σ h P rid cs k t φ x sum
      else if φ.r = 2 then sTwo cd U nk cm σ h P rid cs t φ x lk else .ret (.quiet, σ)
  | .check h t j ys => sPhase σ h t fun P rid _ _ φ => sCheck U σ P rid φ j ys
  | .free h t g bit x => sPhase σ h t fun P rid _ _ φ => sFree σ h P rid t φ g bit x
  | .hear p name x => sHear cd U nk cm σ p name x
  | q => asIs cd nk cm σ (rstep U cap E np named σ.w q)
noncomputable def sctrl (named : Bool) (σ : Sh K) (q : RCmd K) : SP K := sstep0 cd U cap E np nk cm named { σ with w := σ.w.wake q } q
/-- One command, with shadow and store as state. -/
noncomputable def sstep (named : Bool) (z : Sh K × SB K) (q : RCmd K) : Prog (SQ K) (SA K) (RAns K × (Sh K × SB K)) :=
  (sctrl cd U cap E np nk cm named z.1 q z.2).map fun r => (r.1.1, (r.1.2, r.2))
end

/-- The new keys of a plan. -/
noncomputable def fresh (used : List (GK K)) (plan : List (GK K × Sl)) : List (GK K × Sl) := plan.filter fun e => decide (e.1 ∉ used)
/-- A lazy table with a law for each point. -/
noncomputable def lz {X A : Type} [DecidableEq X] (D : X → Dist A) : Step (Table X A) X A := fun τ x =>
  match look τ x with | some y => .pure (y, τ) | none => (D x).map fun y => (y, (x, y) :: τ)
theorem lz_some {X A : Type} [DecidableEq X] {D : X → Dist A} {τ : Table X A} {x : X} {y : A} (h : look τ x = some y)
    (f : A × Table X A → Rat) : (lz D τ x).E f = f (y, τ) := by unfold lz; rw [h]; exact Dist.E_pure _ _
theorem lz_none {X A : Type} [DecidableEq X] {D : X → Dist A} {τ : Table X A} {x : X} (h : look τ x = none)
    (f : A × Table X A → Rat) : (lz D τ x).E f = (D x).E fun y => f (y, (x, y) :: τ) := by unfold lz; rw [h]; exact Dist.E_map _ _ _
/-- Under known bytes the answer is that of the oracle. Other answers are uniform. -/
noncomputable def lawG (k : GK K) : Dist Big := match k.1 with | .val v => .pure (Tb.g (.key v k.2)) | _ => unifT Big
noncomputable abbrev lzG : Step (Table (GK K) Big) (GK K) Big := lz lawG
noncomputable def implS (g : Table (GK K) Big × List (GK K)) : SQ K → Prog Cmd Ans (SA K × (Table (GK K) Big × List (GK K)))
  | .gam k => .coin (lzG g.1 k) fun r => .ret (.big r.1, r.2, g.2)
  | .free _ => .ret (.ok, g)
  | .learn k v => .ret (.ok, (k, v) :: g.1, g.2)
  | .idl plan c => let pl := fresh g.2 plan
    .coin (iid (unifT Big) pl.length) fun zs => .ask c fun a =>
      .ret (.ans a ((pl.zip zs).map fun e => (e.1.1, blank e.1.2 e.2)), g.1, pl.map (·.1) ++ g.2)
noncomputable def simRun (K : Kem1) [Tb K] (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) {α : Type} (A : RAdv K α)
    (E : Env) : Prog (SQ K) (SA K) (α × (Sh K × SB K)) := (A E).via (sstep cd U cap E np nk cm named) ({}, ({}, {}))
/-- **The adversary against the game over ideal channels.** -/
noncomputable def simR (K : Kem1) [Tb K] (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) {α : Type} (A : RAdv K α) :
    Adv α := fun E => ((simRun K cd U cap np nk cm named A E).via implS ([], [])).map (·.1.1)
/-- The ideal party that holds a stored share. -/
noncomputable def place (cap : Caps) (σ : Sh K) (o : (Party × Nat) × Vec) : Party × Vec :=
  ((code cap o.1.1.1 (idxOf σ.names (((σ.w.disk o.1.1)[o.1.2]?).map (·.name))), o.1.1.2), o.2)
noncomputable def simS (K : Kem1) [Tb K] (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (A : RAdv K ((Party × Nat) × Vec)) :
    Adv (Party × Vec) := fun E => ((simRun K cd U cap np nk cm false A E).via implS ([], [])).map fun r => place cap r.1.2.1 r.1.1

end E2E.TR
