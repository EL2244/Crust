import Model.TR.SimB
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

noncomputable def sBegin (σ : Sh K) (h : Nat) (P : RProc K) (rid : Y) (cs : List Common) (k : Key) (nm : Y) (I : List Nat)
    (m : Bytes) : SP K :=
  (loc cd nk cm σ (radmits σ.w P k nm m)).bind fun ad =>
  if ¬ (P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 9 ∧ ad ∧ Shape I ∧ ∀ t ∈ I, t ∈ P.unused) then .ret (.quiet, σ) else
  (loc cd nk cm σ (liftB (muProg k m))).bind fun μ => (loc cd nk cm σ (hashP (.sign P.th I m))).bind fun th =>
  (loc cd nk cm σ (hashP (.view th .nil))).bind fun th' =>
  let G := (P.at U).G.filter (· ≠ P.i); let κ : Kap := (rid, P.th, I, m)
  let lg := .begun P.hd rid P.i P.th I m :: (if m.head? = some 255 then [.approved P.p ⟨nm, m, some P.hd.W⟩] else []) ++
    I.map (fun a => .started rid P.i a th) ++ σ.w.log
  (sVtags cd U cap nk cm P th none G { σ with
    beg := (κ, P.i) :: σ.beg, w := { σ.w.put h { P with unused := P.unused.filter (· ∉ I) } with log := lg } }).bind fun r =>
  (loc cd nk cm r.2 (getH (.vkey th P.i none (G.map fun j => (j, P.pk j))))).bind fun sk => .get fun b =>
  let n := b.name sk; let ρ : PRec K := ⟨P, κ, k, nm, th'⟩
  let σ' : Sh K := if (look r.2.precs n).isSome then r.2 else { r.2 with precs := (n, ρ) :: r.2.precs }
  M.bind (if b.bytes n = none then
      .ret (((b.pend.find? (·.sk = n)).map (·.m)).getD (holder { ent := zeros 10 0 } (toG U P .wListed)), σ')
    else padvance U cap σ' n ρ) fun u =>
  (loc cd nk cm u.2 (getBytes (.seal sk th P.i none u.1 []))).bind fun c =>
    .ret (.sealed r.1 [] c, { u.2 with w := u.2.w.put h { P with
      unused := P.unused.filter (· ∉ I), phases := P.phases ++ [{ I := I, M := m, μ := μ, th := th' }], psk := P.psk ++ [sk] } })
/-- The shares of the late coin of the places l, and their tags for P. -/
noncomputable def seedsOf (P : RProc K) (κ : Kap) (th : Y) : List Id → Sh K → M K (Sh K)
  | [], σ => .ret σ
  | j :: l, σ => (phaseMsg σ j κ 0 signed).bind fun u => .get fun b => seedsOf P κ th l
      { u.2 with shown := (if j = P.i then [] else [(b.name (P.pk j), .echo .wListed j P.i th u.1.ent)]) ++ u.2.shown }
noncomputable def sOnline (σ : Sh K) (h : Nat) (P : RProc K) (cs : List Common) (k : Key) (nm : Y) (t : Nat) (φ : RPhase)
    (x : RReply) (sum : Bytes) : SP K :=
  let a := P.at U; let m := φ.picks.length; let κ : Kap := (P.rid.getD fun _ => 0, P.th, φ.I, φ.M); let c := bare x.x.com
  let set := fun (σ : Sh K) (ψ : RPhase) => ({ σ with w := σ.w.put h { P with phases := P.phases.set t ψ } } : Sh K)
  let stop : SP K := .ret (.quiet, set σ { φ with over := true })
  let go := fun (σ : Sh K) (prv : Priv) (L : List (Sig.NP Int)) (tn : Tn) => (phaseMsg σ P.i κ φ.r ⟨c, prv⟩).bind fun u =>
    (loc cd nk cm u.2 (hashP (.view φ.th c))).bind fun th => (sTags U P th (toG U P tn) u.1.ent).bind fun tg =>
      (.ret (.msg { ent := u.1.ent } tg.1 [],
        set { u.2 with shown := tg.2 ++ u.2.shown } { φ with th := th, r := φ.r + 1, sent := u.1.ent, picks := L }) : SP K)
  if 3 ≤ φ.r then .ret (.quiet, σ) else
  (loc cd nk cm σ (radmits σ.w P k nm φ.M)).bind fun ad =>
  if ¬ ad then stop
  else if φ.r = 1 then
    (loc cd nk cm σ (getBit (.sum (P.psk.getD t 0) sum))).bind fun ok => if ¬ ok then sNo σ h P else
    (launch U cap σ P.hd k nm κ).bind fun σ => (seedsOf P κ φ.th ((U.par P.hd).hon (U.par P.hd).S) σ).bind fun σ =>
    sEcho cd U nk cm σ h P φ.th .wListed ((look σ.pm (κ, P.i, 0)).getD {}).ent (10, 0) x fun e prv =>
    (loc cd nk cm σ (liftB (picksOf E (E.xa k.ρ) (U.par P.hd) cs P.wh φ.μ (valV a.G e (10, 0)).p φ.I))).bind fun o => match o with
      | none => .ret (.quiet, set σ { φ with over := true })
      | some L => go σ prv L (.gv L)
  else
    sEcho cd U nk cm σ h P φ.th (.gv φ.picks) φ.sent (m, 0) x fun _ prv => (phaseMsg σ P.i κ 2 ⟨c, prv⟩).bind fun u =>
      .ret (.msg { sum := u.1.sum, encResps := u.1.encResps } [] [], set u.2 { φ with r := 3, sent := .nil })
/-- The ideal process tests the key, and takes the nonces back too. -/
noncomputable def sFree (σ : Sh K) (h : Nat) (P : RProc K) (t : Nat) (φ : RPhase) (j : Nat) (x : List FP) : SP K :=
  let κ : Kap := (P.rid.getD fun _ => 0, P.th, φ.I, φ.M); let ph := P.phases.set t { φ with over := true }
  if 2 * (nonces φ.I).length ≤ j then .ret (.quiet, { σ with w := σ.w.put h { P with phases := ph } })
  else if φ.r ≠ 3 then .ret (.quiet, σ) else
  (idl (.free (σ.proc κ.1 P.i) ((σ.lau.filter (·.1 = κ.1)).idxOf κ) j x)).bind fun a => match a with
    | .out (.msg _) => .ret (.msg {} [] [],
        { σ with w := σ.w.put h { P with phases := ph, unused := returns (P.phases.flatMap (·.I)) P.unused φ.I j }
                 ret := (back φ.I j).map (κ.1, P.i, ·) ++ σ.ret })
    | _ => sNo σ h P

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
  | .request h I m => match σ.w.procs[h]? with
    | some P => (match P.dead, P.rid, P.cs, P.hd.kh, P.name with
      | false, some rid, some cs, some k, some nm => sBegin cd U cap nk cm σ h P rid cs k nm I m
      | _, _, _, _, _ => .ret (.quiet, σ))
    | none => .ret (.quiet, σ)
  | .phase h t x sum => match σ.w.procs[h]? with
    | some P => (match P.dead, P.cs, P.hd.kh, P.name, P.phases[t]? with
      | false, some cs, some k, some nm, some φ => if φ.over then .ret (.quiet, σ) else sOnline cd U cap E nk cm σ h P cs k nm t φ x sum
      | _, _, _, _, _ => .ret (.quiet, σ))
    | none => .ret (.quiet, σ)
  | .free h t j x => match (σ.w.procs[h]?).bind fun P => (P.phases[t]?).map (P, ·) with
    | some (P, φ) => if P.dead ∨ φ.over ∨ P.cs = none then .ret (.quiet, σ) else sFree σ h P t φ j x
    | none => .ret (.quiet, σ)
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
