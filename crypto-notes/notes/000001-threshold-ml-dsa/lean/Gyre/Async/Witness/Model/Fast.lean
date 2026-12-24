import Gyre.Async.Statement.Model.Step
import Gyre.Async.Witness.Model.Force

namespace Gyre.Async

namespace Wit

variable {α : Type}

abbrev St := State ℕ Z
abbrev Ac := Act ℕ Z

def fDealAct : Copy (DealAct ℕ Z) := fun x k => match x with
  | .deal s b a N => fSid s fun s => fN b fun b => fL fZs a fun a => fNs N fun N => k (.deal s b a N)
  | .good s i H => fSid s fun s => fN i fun i => fHdTop H fun H => k (.good s i H)
  | .state s b l u => fSid s fun s => fN b fun b => fNs l fun l => fNs u fun u => k (.state s b l u)
  | .ask s b i => fSid s fun s => fN b fun b => fN i fun i => k (.ask s b i)
  | .answer s b h => fSid s fun s => fN b fun b => fN h fun h => k (.answer s b h)
  | .forward s b i l => fSid s fun s => fN b fun b => fN i fun i => fN l fun l => k (.forward s b i l)
  | .rebuild s b i hs => fSid s fun s => fN b fun b => fN i fun i => fNs hs fun hs => k (.rebuild s b i hs)
  | .confirm s b i l => fSid s fun s => fN b fun b => fN i fun i => fN l fun l => k (.confirm s b i l)
  | .help s b i => fSid s fun s => fN b fun b => fN i fun i => k (.help s b i)
  | .relay s b i l hs => fSid s fun s => fN b fun b => fN i fun i => fN l fun l => fNs hs fun hs => k (.relay s b i l hs)
  | .helped s b i hs => fSid s fun s => fN b fun b => fN i fun i => fNs hs fun hs => k (.helped s b i hs)

def fCalc : Copy (Calc ℕ Z) := fun x k => match x with
  | .toKings s st => fSid s fun s => fStep st fun st => k (.toKings s st)
  | .king s st l m => fSid s fun s => fStep st fun st => fNs l fun l => fN m fun m => k (.king s st l m)
  | .opened s st l a => fSid s fun s => fStep st fun st => fNs l fun l => fL fZs a fun a => k (.opened s st l a)
  | .showPts s st => fSid s fun s => fStep st fun st => k (.showPts s st)
  | .showDec s st l m => fSid s fun s => fStep st fun st => fNs l fun l => fN m fun m => k (.showDec s st l m)
  | .part s st => fSid s fun s => fStep st fun st => k (.part s st)
  | .kingSum s st => fSid s fun s => fStep st fun st => k (.kingSum s st)
  | .digestEcho s st => fSid s fun s => fStep st fun st => k (.digestEcho s st)
  | .digestHold s st => fSid s fun s => fStep st fun st => k (.digestHold s st)
  | .check s st => fSid s fun s => fStep st fun st => k (.check s st)
  | .take s st l => fSid s fun s => fStep st fun st => fNs l fun l => k (.take s st l)
  | .fallback s => fSid s fun s => k (.fallback s)
  | .mulSend s st l => fSid s fun s => fStep st fun st => fNs l fun l => k (.mulSend s st l)
  | .proofEcho s st r j => fSid s fun s => fStep st fun st => fN r fun r => fN j fun j => k (.proofEcho s st r j)
  | .proofHold s st r j => fSid s fun s => fStep st fun st => fN r fun r => fN j fun j => k (.proofHold s st r j)
  | .endsShow s st r j => fSid s fun s => fStep st fun st => fN r fun r => fN j fun j => k (.endsShow s st r j)
  | .endsDec s st r j l => fSid s fun s => fStep st fun st => fN r fun r => fN j fun j => fNs l fun l =>
      k (.endsDec s st r j l)
  | .mulKing s st l m => fSid s fun s => fStep st fun st => fNs l fun l => fN m fun m => k (.mulKing s st l m)
  | .mulTake s st l a => fSid s fun s => fStep st fun st => fNs l fun l => fL fZs a fun a => k (.mulTake s st l a)

def fAttempt : Copy (AttemptAct ℕ Z) := fun x k => match x with
  | .result s r => fSid s fun s => fN r fun r => k (.result s r)

def fOutAct : Copy (OutAct ℕ Z) := fun x k => match x with
  | .give s j => fSid s fun s => fN j fun j => k (.give s j)
  | .decode s l => fSid s fun s => fNs l fun l => k (.decode s l)
  | .ack s => fSid s fun s => k (.ack s)
  | .endorse s => fSid s fun s => k (.endorse s)
  | .holdOut o r l => fOut fSid o fun o => fCommittee r fun r => fNs l fun l => k (.holdOut o r l)

def fLocal : Copy (Local ℕ Z) := fun x k => match x with
  | .deal a => fDealAct a fun a => k (.deal a)
  | .arith a => fCalc a fun a => k (.arith a)
  | .attempts a => fAttempt a fun a => k (.attempts a)
  | .out a => fOutAct a fun a => k (.out a)
  | .join s => fSid s fun s => k (.join s)
  | .echo s d => fSid s fun s => fDec d fun d => k (.echo s d)
  | .hold s d => fSid s fun s => fDec d fun d => k (.hold s d)
  | .send s l p => fSidTop s fun s => fN l fun l => fPayTop p fun p => k (.send s l p)

theorem fDealAct_eq : fDealAct = fI := by
  funext x k; cases x <;> simp only [fDealAct, fSid_eq, fHdTop_eq, fN_eq, fNs_eq, fZs_eq, fL_eq, fI]
theorem fCalc_eq : fCalc = fI := by
  funext x k; cases x <;> simp only [fCalc, fSid_eq, fN_eq, fNs_eq, fZs_eq, fL_eq, fStep_eq, fI]
theorem fAttempt_eq : fAttempt = fI := by funext x k; cases x; simp only [fAttempt, fSid_eq, fN_eq, fI]
theorem fOutAct_eq : fOutAct = fI := by
  funext x k; cases x <;> simp only [fOutAct, fSid_eq, fN_eq, fNs_eq, fOut_eq, fCommittee_eq, fI]
theorem fLocal_eq : fLocal = fI := by
  funext x k
  cases x <;> simp only [fLocal, fDealAct_eq, fCalc_eq, fAttempt_eq, fOutAct_eq, fSid_eq, fSidTop_eq, fN_eq, fDec_eq,
    fPayTop_eq, fI]

def hdFor : Local ℕ Z → Copy (Header ℕ Z)
  | .deal (.deal ..) => fHd fSidTop
  | _ => fHdTop

def fEv (f : Copy α) : Copy (Ev ℕ α) := fun y k => match y with
  | ⟨a, b, x⟩ => f x fun x => k ⟨a, b, x⟩

def snocK (l m : List α) (k : List α → Bool) : Bool := List.rec (k l) (fun _ _ _ => appK l m k) m

def addK (fh : Copy (Header ℕ Z)) (fp : Copy (Pay ℕ Z)) (fd : Copy (Digest ℕ Z)) (σ : St) (pid : ℕ)
    (x : Proc ℕ Z) (r : Res ℕ Z) (k : St → Bool) : Bool :=
  match σ, x, r with
  | ⟨procs, net, sigs⟩, ⟨p, life, up, logs, mem⟩, ⟨fs, ps, sg⟩ =>
    fL (fFact fh fp fd) fs fun fs => appK fs mem fun mem => setK procs ⟨p, life, up, logs, mem⟩ pid fun procs =>
      fL (fEv (fP fN fMsgNew)) (ps.map fun y => ⟨pid, p, y⟩) fun ps => snocK net ps fun net =>
        fL (fEv (fSigned fSidTop fHdTop)) (sg.map fun y => ⟨pid, p, y⟩) fun sg => appK sg sigs fun sigs =>
          k ⟨procs, net, sigs⟩

def authOf (c : Ctx Z Z ℕ) (sigs : List (Ev ℕ (Signed ℕ Z))) : ℕ → Signed ℕ Z → Bool :=
  c.auth ⟨[], [], sigs⟩

def frameKey (s : Sd) (l : ℕ) (p : Pay ℕ Z) : ℕ :=
  l + 8 * (p.name.1 + 32 * (p.name.2.2.2 + 8 * (p.name.2.1.elim 0 (fun st => st.rank 0 + 1) +
    16 * (p.name.2.2.1 + 4 * s.src.length))))

def factKey : Fact ℕ Z → ℕ
  | .made s l p => 1 + 4 * frameKey s l p
  | .sent s l p => 2 + 4 * frameKey s l p
  | .got s l p => 3 + 4 * frameKey s l p
  | y => 4 * y.ctorIdx

def hasK (x : Proc ℕ Z) (y : Fact ℕ Z) : Bool :=
  fN (factKey y) fun n => x.mem.any fun z => Nat.beq (factKey z) n && decide (z = y)

def sendK (c : Ctx Z Z ℕ) (F : Faults) (x : Proc ℕ Z) (s : Sd) (l : ℕ) (pay : Pay ℕ Z) : Option (Res ℕ Z) :=
  (c.live x s).bind fun y =>
    if hasK x (.made s l pay) && !hasK x (.sent s l pay) && (F .sendUngreeted || !(x.frames s l).isEmpty) then
      some { facts := [.sent s l pay]
             posts := (framed s y.1 l pay).toList ++
               if F .sendAnyParty then (framed s y.1 l pay).toList.flatMap fun z => toParties s s.positions z.2 else [] }
    else none

def holdK (c : Ctx Z Z ℕ) (F : Faults) (x : Proc ℕ Z) (s : Sd) (k : Dec) : Option (Res ℕ Z) :=
  (c.live x s).bind fun _ => ((x.lg s).decision s k).bind fun e =>
    if (F .holdUnechoed || hasK x (.echoed e)) && (x.heldDec s k).isNone &&
        decide ((if F .holdShort then s.t - 1 else s.t) ≤
          ((if F .holdAnyPosition then s.positions else s.members).filter fun h =>
            if F .echoAnyHash then (x.frame s h (Pay.echo e).name).isSome else hasK x (.got s h (.echo e))).length) then
      some { facts := [.held e] }
    else none

def digestHoldK (c : Ctx Z Z ℕ) (F : Faults) (x : Proc ℕ Z) (s : Sd) (st : Step) : Option (Res ℕ Z) :=
  (c.live x s).bind fun _ => (x.echoedDigest s st).bind fun dg =>
    if (x.heldDigest s st).isNone && decide ((if F .digestHoldShort then s.f + 1 else s.t) ≤
        (s.members.filter fun h => if F .digestAnyEcho then (x.frame s h (21, some st, 1, 0)).isSome
          else hasK x (.got s h (.digest dg))).length) then
      some { facts := [.digestHeld dg] }
    else none

def proofHoldK (c : Ctx Z Z ℕ) (F : Faults) (x : Proc ℕ Z) (s : Sd) (st : Step) (run j : ℕ) :
    Option (Res ℕ Z) :=
  (c.live x s).bind fun _ => (x.firstProof s st run j).bind fun pf =>
    if (F .holdUnechoed || hasK x (.proofEchoed s st run j pf)) && (F .actAgain || (x.heldProof s st run j).isNone) &&
        decide ((if F .proofHoldShort then s.f + 1 else s.t) ≤
          (s.members.filter fun h => F .proofHoldPart && x.echoesPart s st run j h pf ||
            hasK x (.got s h (.proofEcho st run j pf))).length) then
      some { facts := [.proofHeld s st run j pf] }
    else none

def calcK (c : Ctx Z Z ℕ) (F : Faults) (au : ℕ → Signed ℕ Z → Bool) (x : Proc ℕ Z) : Calc ℕ Z → Option (Res ℕ Z)
  | .digestHold s st => digestHoldK c F x s st
  | .proofHold s st run j => proofHoldK c F x s st run j
  | a => c.actCalc F au x a

def actK (c : Ctx Z Z ℕ) (F : Faults) (au : ℕ → Signed ℕ Z → Bool) (x : Proc ℕ Z) : Local ℕ Z → Option (Res ℕ Z)
  | .send s l pay => sendK c F x s l pay
  | .hold s k => holdK c F x s k
  | .arith a => calcK c F au x a
  | b => c.act F au x b

def stepK (c : Ctx Z Z ℕ) (F : Faults) (a : Ac) (σ : St) (k : St → Bool) : Bool :=
  match σ with
  | ⟨procs, net, sigs⟩ =>
    match a with
    | .start p life => fN p fun p => fN (if F .lifeNotFresh then life else procs.length) fun life =>
        !c.cor p && appK procs [⟨p, life, true, fun _ => [], []⟩] fun procs => k ⟨procs, net, sigs⟩
    | .stop pid => fN pid fun pid => (σ.running pid).any fun x => match x with
        | ⟨p, life, _, logs, mem⟩ => setK procs ⟨p, life, false, logs, mem⟩ pid fun procs => k ⟨procs, net, sigs⟩
    | .approve pid y => fN pid fun pid => fTask y fun y => (σ.running pid).any fun x =>
        (F .approveAnyCommittee || c.looseCommittee F y || c.mayApprove y) &&
          addK fHdTop fPayTop fDigestTop σ pid x { facts := [.ok y] } k
    | .loc pid b => fN pid fun pid => fLocal b fun b => (σ.running pid).any fun x =>
        (actK c F (authOf c sigs) x b).any fun r => addK (hdFor b) (fPayNew (hdFor b)) fDigestNew σ pid x r k
    | .arrive pid idx => fN pid fun pid => fN idx fun idx => (σ.running pid).any fun x => (net[idx]?).any fun y =>
        match y with
        | ⟨_, q, p, m⟩ => decide (p = x.party) &&
          addK fHdTop fPayTop fDigestTop σ pid x { facts := c.take F (authOf c sigs) x q m } k
    | .inject pid q m => fN pid fun pid => fN q fun q => fMsg m fun m => (σ.running pid).any fun x =>
        (F .injectAny || c.cor q) &&
          addK fHdTop fPayTop fDigestTop σ pid x { facts := c.take F (authOf c sigs) x q m } k
    | .read pid w e => fN pid fun pid => fN w fun w => fEntry e fun e => (σ.running pid).any fun x => match x with
        | ⟨p, life, up, logs, mem⟩ => fC (logs w) fun lg =>
          (F .readUntested || c.valid F (authOf c sigs) w lg e) &&
          appK lg [e] fun lg => setK procs ⟨p, life, up, fun w' => if w' = w then lg else logs w', mem⟩ pid
            fun procs => k ⟨procs, net, sigs⟩

def runK (c : Ctx Z Z ℕ) (F : Faults) (acts : List Ac) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun a _ ih σ k => stepK c F a σ fun τ => ih τ k) acts

def sendsNew (σ : St) : List Ac :=
  σ.procs.zipIdx.flatMap fun x => (x.1.mem.takeWhile fun y => match y with
    | .sent .. => false
    | _ => true).filterMap fun y => match y with
    | .made s l pay => if (x.1.frames s l).isEmpty then none else some (.loc x.2 (.send s l pay))
    | _ => none

def arrivalsAll (k : ℕ) (σ : St) : List Ac :=
  (σ.net.zipIdx.drop k).flatMap fun y => σ.procs.zipIdx.filterMap fun x =>
    if x.1.up && decide (x.1.party = y.1.x.1) then some (.arrive x.2 y.2) else none

/-- The phases in turn. The later phases are evaluated as a value of their own. -/
def playK (c : Ctx Z Z ℕ) (F : Faults) (ps : List (St → List Ac)) : St → (St → Bool) → Bool :=
  List.rec (fun σ k => k σ) (fun p _ ih σ k => fN σ.net.length fun n => runK c F (p σ) σ fun σ1 =>
    runK c F (sendsNew σ1) σ1 fun σ2 => runK c F (arrivalsAll n σ2) σ2 fun τ => ih τ k && true) ps

theorem hdFor_eq (b : Local ℕ Z) : hdFor b = fI := by
  rcases b with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [hdFor, fSidTop_eq, fHd_eq, fHdTop_eq]

theorem fEv_eq : (fEv fI : Copy (Ev ℕ α)) = fI := rfl

theorem snocK_eq (l m : List α) (k : List α → Bool) : snocK l m k = k (l ++ m) := by
  cases m with
  | nil => simp [snocK]
  | cons a t => exact appK_eq _ _ _

theorem addK_eq (σ : St) (pid : ℕ) (x : Proc ℕ Z) (r : Res ℕ Z) (k : St → Bool) :
    addK fI fI fI σ pid x r k = k (σ.add pid x r) := by
  cases σ; cases x; cases r
  simp only [addK, fFact_eq, fN_eq, fMsgNew_eq, fP_eq, fEv_eq, fSidTop_eq, fHdTop_eq, fSigned_eq, fL_eq, fI,
    appK_eq, setK_eq, snocK_eq, State.add]

theorem hasK_eq : hasK = Proc.has := by
  funext x y
  rw [Bool.eq_iff_iff]
  simp only [hasK, fN_eq, fI, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, Proc.has]
  exact ⟨fun ⟨z, hz, _, h⟩ => h ▸ hz, fun h => ⟨y, h, rfl, rfl⟩⟩

theorem actK_eq : actK = Ctx.act := by
  funext c F au x b
  cases b
  case arith a =>
    cases a <;> simp only [actK, calcK, digestHoldK, proofHoldK, hasK_eq, Ctx.act, Ctx.actCalc,
      Ctx.actDigestHold, Ctx.actProofHold]
  all_goals simp only [actK, sendK, holdK, hasK_eq, Ctx.act, Ctx.actSend, Ctx.actHold]

theorem stepK_eq (c : Ctx Z Z ℕ) (F : Faults) (a : Ac) (σ : St) (k : St → Bool) :
    stepK c F a σ k = (c.step F a σ).any k := by
  obtain ⟨procs, net, sigs⟩ := σ
  have hau : authOf c sigs = c.auth ⟨procs, net, sigs⟩ := rfl
  cases a <;> simp only [stepK, Ctx.step, fN_eq, fTask_eq, fLocal_eq, fMsg_eq, fEntry_eq, fC_eq, hdFor_eq,
    fHdTop_eq, fPayTop_eq, fPayNew_eq, fDigestTop_eq, fDigestNew_eq, actK_eq, addK_eq, appK_eq, setK_eq, fI, hau]
  case start p life => cases c.cor p <;> simp
  case arrive pid idx =>
    cases State.running _ _ with
    | none => rfl
    | some x =>
      cases net[idx]? with
      | none => rfl
      | some y => simp only [Option.any_some, Option.bind_some]; split <;> simp_all
  all_goals
    cases State.running _ _ with
    | none => rfl
    | some x =>
      simp only [Option.any_some, Option.bind_some, Option.map_some]
      all_goals first
        | rfl
        | (split <;> simp_all [State.add])
        | (cases c.act _ _ _ _ <;> rfl)

theorem runK_inv {c : Ctx Z Z ℕ} {F : Faults} {R : St → Prop} (hR : ∀ a τ τ', R τ → c.step F a τ = some τ' → R τ')
    {acts : List Ac} {σ : St} {k : St → Bool} (hs : R σ) (h : runK c F acts σ k = true) : ∃ τ, R τ ∧ k τ = true := by
  induction acts generalizing σ with
  | nil => exact ⟨σ, hs, h⟩
  | cons a t ih =>
    have h' : stepK c F a σ (fun τ => runK c F t τ k) = true := h
    rw [stepK_eq] at h'
    obtain ⟨τ, hτ, hk⟩ := (Option.any_eq_true _ _).1 h'
    exact ih (hR a σ τ hs hτ) hk

theorem playK_inv {c : Ctx Z Z ℕ} {F : Faults} {R : St → Prop} (hR : ∀ a τ τ', R τ → c.step F a τ = some τ' → R τ')
    {ps : List (St → List Ac)} {σ : St} {k : St → Bool} (hs : R σ) (h : playK c F ps σ k = true) :
    ∃ τ, R τ ∧ k τ = true := by
  induction ps generalizing σ with
  | nil => exact ⟨σ, hs, h⟩
  | cons p t ih =>
    obtain ⟨σ1, h1, h⟩ := runK_inv hR hs h
    obtain ⟨σ2, h2, h⟩ := runK_inv hR h1 h
    obtain ⟨τ, h3, h⟩ := runK_inv hR h2 h
    exact ih h3 ((Bool.and_true _).symm.trans h)

theorem playK_reach {c : Ctx Z Z ℕ} {F : Faults} {ps : List (St → List Ac)} {σ : St} {k : St → Bool}
    (hs : c.Reachable F σ) (h : playK c F ps σ k = true) : ∃ τ, c.Reachable F τ ∧ k τ = true :=
  playK_inv (fun a _ _ h1 h2 => Relation.ReflTransGen.tail h1 ⟨a, h2⟩) hs h

theorem play_reach {c : Ctx Z Z ℕ} {F : Faults} {ps : List (St → List Ac)} {k : St → Bool}
    (h : playK c F ps State.init k = true) : ∃ σ, c.Reachable F σ ∧ k σ = true :=
  playK_reach Relation.ReflTransGen.refl h

end Wit

end Gyre.Async
