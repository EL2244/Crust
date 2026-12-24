import Gyre.Async.Witness.Model.Def

namespace Gyre.Async

namespace Wit

variable {α γ : Type}

abbrev Copy (α : Type) := α → (α → Bool) → Bool

def fI : Copy α := fun x k => k x
def fN : Copy ℕ := fun n k => Nat.rec (motive := fun _ => Bool) (k n) (fun m _ => k m) n.succ
def fB : Copy Bool := fun b k => Bool.rec (k false) (k true) b
def val (n : ℕ) : Z := (⟨Nat.mod n 101, Nat.mod_lt _ (by decide)⟩ : Fin 101)
def fZ : Copy Z := fun x k => fN (Fin.val (n := 101) x) fun m => k (val m)
def fL (f : Copy α) (l : List α) : (List α → Bool) → Bool :=
  List.rec (fun k => k []) (fun a _ ih k => f a fun a' => ih fun t => k (a' :: t)) l
def fC : Copy (List α) := fun l k => List.rec (k []) (fun a t _ => k (a :: t)) l
def fO (f : Copy α) : Copy (Option α) := fun o k => Option.rec (k none) (fun a => f a fun a' => k (some a')) o
def fP (f : Copy α) (g : Copy γ) : Copy (α × γ) := fun x k =>
  Prod.rec (fun a b => f a fun a' => g b fun b' => k (a', b')) x
def appK (l m : List α) : (List α → Bool) → Bool :=
  List.rec (fun k => k m) (fun a _ ih k => ih fun t => k (a :: t)) l
def setK (l : List α) (a : α) : ℕ → (List α → Bool) → Bool :=
  List.rec (fun _ k => k [])
    (fun b t ih i k => Nat.rec (motive := fun _ => Bool) (k (a :: t)) (fun j _ => ih j fun t' => k (b :: t')) i) l

theorem fN_eq : fN = fI := rfl
theorem fB_eq : fB = fI := by funext b k; cases b <;> rfl
theorem fZ_eq : fZ = fI := by
  funext x k
  exact congrArg k (ZMod.natCast_zmod_val (n := 101) x)
theorem fL_eq : (fL fI : Copy (List α)) = fI := by
  funext l
  induction l with
  | nil => rfl
  | cons a t ih => funext k; show fL fI t (fun t => k (a :: t)) = _; rw [ih]; rfl
theorem fC_eq : (fC : Copy (List α)) = fI := by funext l k; cases l <;> rfl
theorem fO_eq : (fO fI : Copy (Option α)) = fI := by funext o k; cases o <;> rfl
theorem fP_eq : (fP fI fI : Copy (α × γ)) = fI := by funext o k; cases o; rfl
theorem appK_eq (l m : List α) (k : List α → Bool) : appK l m k = k (l ++ m) := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih => exact ih _
theorem setK_eq (l : List α) (a : α) (i : ℕ) (k : List α → Bool) : setK l a i k = k (l.set i a) := by
  induction l generalizing i k with
  | nil => rfl
  | cons b t ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j _

def fZs : Copy (List Z) := fL fZ
def fNs : Copy (List ℕ) := fL fN
def fZZ : Copy (Z × Z) := fP fZ fZ
def fSh : Copy (Share Z) := fL fZZ
theorem fZs_eq : fZs = fI := by simp only [fZs, fZ_eq, fL_eq]
theorem fNs_eq : fNs = fI := by simp only [fNs, fN_eq, fL_eq]
theorem fZZ_eq : fZZ = fI := by simp only [fZZ, fZ_eq, fP_eq]
theorem fSh_eq : fSh = fI := by simp only [fSh, fZZ_eq, fL_eq]

def fKind : Copy Kind := fun x k => match x with
  | .sign => k .sign
  | .reshare => k .reshare
  | .keygen => k .keygen
def fDec : Copy Dec := fun x k => match x with
  | .deal b => fN b fun b => k (.deal b)
  | .msg j => fN j fun j => k (.msg j)
  | .fix => k .fix
def fStep : Copy Step := fun x k => match x with
  | .pre n => fN n fun n => k (.pre n)
  | .w r => fN r fun r => k (.w r)
  | .psi r => fN r fun r => k (.psi r)
  | .lam r => fN r fun r => k (.lam r)
  | .give => k .give
  | .coms => k .coms
  | .rho => k .rho
  | .pub => k .pub
def fCommittee : Copy (Committee ℕ) := fun x k => match x with
  | ⟨a, b, c⟩ => fNs a fun a => fN b fun b => fN c fun c => k ⟨a, b, c⟩
def fHead : Copy (Head ℕ) := fun x k => match x with
  | ⟨a, b, c, d, e, f⟩ => fN a fun a => fKind b fun b => fCommittee c fun c => fN d fun d => fN e fun e =>
      fL (fO fN) f fun f => k ⟨a, b, c, d, e, f⟩
def fSlot : Copy (Slot Z) := fun x k => match x with
  | .encrypted r y => fN r fun r => fSh y fun y => k (.encrypted r y)
  | .shown y => fSh y fun y => k (.shown y)
def fBody : Copy (Body ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d⟩ => fCommittee a fun a => fO fZZ b fun b => fL fSh c fun c => fL fSlot d fun d => k ⟨a, b, c, d⟩
def fSid : Copy Sd := fun x k => match x with
  | ⟨a, b⟩ => fHead a fun a => fL (fP fHead fBody) b fun b => k ⟨a, b⟩
def fSidTop : Copy Sd := fun x k => match x with
  | ⟨a, b⟩ => k ⟨a, b⟩
def fSidAs (s : Sd) : Copy Sd := fun x k => if x = s then k s else fSid x k
def fShape : Copy Shape := fun x k => match x with
  | ⟨a, b, c⟩ => fN a fun a => fB b fun b => fN c fun c => k ⟨a, b, c⟩

theorem fKind_eq : fKind = fI := by funext x k; cases x <;> rfl
theorem fDec_eq : fDec = fI := by funext x k; cases x <;> rfl
theorem fStep_eq : fStep = fI := by funext x k; cases x <;> rfl
theorem fCommittee_eq : fCommittee = fI := by funext x k; cases x; simp only [fCommittee, fNs_eq, fN_eq, fI]
theorem fHead_eq : fHead = fI := by
  funext x k; cases x; simp only [fHead, fN_eq, fKind_eq, fCommittee_eq, fO_eq, fL_eq, fI]
theorem fSlot_eq : fSlot = fI := by funext x k; cases x <;> simp only [fSlot, fN_eq, fSh_eq, fI]
theorem fBody_eq : fBody = fI := by
  funext x k; cases x; simp only [fBody, fCommittee_eq, fZZ_eq, fO_eq, fSh_eq, fSlot_eq, fL_eq, fI]
theorem fSid_eq : fSid = fI := by
  funext x k; cases x; simp only [fSid, fHead_eq, fBody_eq, fP_eq, fL_eq, fI]
theorem fSidTop_eq : fSidTop = fI := rfl
theorem fSidAs_eq (s : Sd) : fSidAs s = fI := by
  funext x k
  unfold fSidAs
  split
  · next h => rw [h]; rfl
  · rw [fSid_eq]
theorem fShape_eq : fShape = fI := by funext x k; cases x; simp only [fShape, fN_eq, fB_eq, fI]

def fOut (fs : Copy Sd) : Copy (Out ℕ Z) := fun x k => match x with
  | ⟨a, b⟩ => fs a fun a => fBody b fun b => k ⟨a, b⟩
def fLeaf (fs : Copy Sd) : Copy (Leaf ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d, e, f, g⟩ => fs a fun a => fN b fun b => fN c fun c => fN d fun d => fN e fun e => fZ f fun f =>
      fZs g fun g => k ⟨a, b, c, d, e, f, g⟩
def fLeafTop : Copy (Leaf ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d, e, f, g⟩ => k ⟨a, b, c, d, e, f, g⟩
def fHd (fs : Copy Sd) : Copy (Header ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d, e⟩ => fL fShape a fun a => fNs b fun b => fL (fL (fLeaf fs)) c fun c => fZs d fun d =>
      fL fZs e fun e => k ⟨a, b, c, d, e⟩
def fHdTop : Copy (Header ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d, e⟩ => k ⟨a, b, c, d, e⟩
def fSay (fh : Copy (Header ℕ Z)) : Copy (Say ℕ Z) := fun x k => match x with
  | ⟨a, b, c⟩ => fh a fun a => fB b fun b => fB c fun c => k ⟨a, b, c⟩
def fStmt (fs : Copy Sd) (fh : Copy (Header ℕ Z)) : Copy (Stmt ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d, e, f⟩ => fs a fun a => fN b fun b => fN c fun c => fN d fun d => fN e fun e =>
      fL (fO (fSay fh)) f fun f => k ⟨a, b, c, d, e, f⟩
def fStmts (fs : Copy Sd) (fh : Copy (Header ℕ Z)) : Copy (Stmts ℕ Z) := fL (fP fN (fStmt fs fh))
def fAcks : Copy (Acks Z) := fL (fP fN (fP fN fSh))
def fSigned (fs : Copy Sd) (fh : Copy (Header ℕ Z)) : Copy (Signed ℕ Z) := fun x k => match x with
  | .stmt st => fStmt fs fh st fun st => k (.stmt st)
  | .ack s r y => fs s fun s => fN r fun r => fSh y fun y => k (.ack s r y)
  | .out o => fOut fs o fun o => k (.out o)
def fEntry : Copy (Entry ℕ Z) := fun x k => match x with
  | .opn s => fSid s fun s => k (.opn s)
  | .cls s => fSid s fun s => k (.cls s)
  | .deal s b l => fSid s fun s => fN b fun b => fStmts (fSidAs s) (fHd (fSidAs s)) l fun l => k (.deal s b l)
  | .msg s j m => fSid s fun s => fN j fun j => fN m fun m => k (.msg s j m)
  | .fix s l => fSid s fun s => fAcks l fun l => k (.fix s l)
  | .cert o l => fOut fSid o fun o => fNs l fun l => k (.cert o l)
def fEntryTop : Copy (Entry ℕ Z) := fun x k => match x with
  | .opn s => k (.opn s)
  | .cls s => k (.cls s)
  | .deal s b l => k (.deal s b l)
  | .msg s j m => k (.msg s j m)
  | .fix s l => k (.fix s l)
  | .cert o l => k (.cert o l)
def fDigest (fs : Copy Sd) (fh : Copy (Header ℕ Z)) : Copy (Digest ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d⟩ => fs a fun a => fStmts fs fh b fun b => fStep c fun c => fZs d fun d => k ⟨a, b, c, d⟩
def fDigestTop : Copy (Digest ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d⟩ => k ⟨a, b, c, d⟩
def fDigestNew : Copy (Digest ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d⟩ => fSidTop a fun a => fC b fun b => fStep c fun c => fZs d fun d => k ⟨a, b, c, d⟩
def fProof (fd : Copy (Digest ℕ Z)) : Copy (Proof ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d⟩ => fO fd a fun a => fL (fP fZs fN) b fun b => fZs c fun c => fZs d fun d => k ⟨a, b, c, d⟩

theorem fOut_eq : fOut fI = fI := by funext x k; cases x; simp only [fOut, fBody_eq, fI]
theorem fLeaf_eq : fLeaf fI = fI := by funext x k; cases x; simp only [fLeaf, fN_eq, fZ_eq, fZs_eq, fI]
theorem fLeafTop_eq : fLeafTop = fI := rfl
theorem fHd_eq : fHd fI = fI := by
  funext x k; cases x; simp only [fHd, fShape_eq, fLeaf_eq, fNs_eq, fZs_eq, fL_eq, fI]
theorem fHdTop_eq : fHdTop = fI := rfl
theorem fSay_eq : fSay fI = fI := by funext x k; cases x; simp only [fSay, fB_eq, fI]
theorem fStmt_eq : fStmt fI fI = fI := by
  funext x k; cases x; simp only [fStmt, fN_eq, fSay_eq, fO_eq, fL_eq, fI]
theorem fStmts_eq : fStmts fI fI = fI := by simp only [fStmts, fStmt_eq, fN_eq, fP_eq, fL_eq]
theorem fAcks_eq : fAcks = fI := by simp only [fAcks, fN_eq, fSh_eq, fP_eq, fL_eq]
theorem fSigned_eq : fSigned fI fI = fI := by
  funext x k; cases x <;> simp only [fSigned, fStmt_eq, fN_eq, fSh_eq, fOut_eq, fI]
theorem fEntry_eq : fEntry = fI := by
  funext x k
  cases x <;> simp only [fEntry, fSid_eq, fSidAs_eq, fHd_eq, fStmts_eq, fN_eq, fNs_eq, fAcks_eq, fOut_eq, fI]
theorem fEntryTop_eq : fEntryTop = fI := by funext x k; cases x <;> rfl
theorem fDigest_eq : fDigest fI fI = fI := by
  funext x k; cases x; simp only [fDigest, fStmts_eq, fStep_eq, fZs_eq, fI]
theorem fDigestTop_eq : fDigestTop = fI := by funext x k; cases x; rfl
theorem fDigestNew_eq : fDigestNew = fI := by
  funext x k; cases x; simp only [fDigestNew, fSidTop_eq, fC_eq, fStep_eq, fZs_eq, fI]
theorem fProof_eq : fProof fI = fI := by
  funext x k; cases x; simp only [fProof, fO_eq, fZs_eq, fN_eq, fP_eq, fL_eq, fI]

def fPay (fh : Copy (Header ℕ Z)) (fl : Copy (Leaf ℕ Z)) (ft : Copy (Stmt ℕ Z)) (fe : Copy (Entry ℕ Z))
    (fd : Copy (Digest ℕ Z)) : Copy (Pay ℕ Z) := fun x k => match x with
  | .hello => k .hello
  | .deal H a b => fh H fun H => fZs a fun a => fZs b fun b => k (.deal H a b)
  | .stmt st => ft st fun st => k (.stmt st)
  | .ask H hs => fh H fun H => fNs hs fun hs => k (.ask H hs)
  | .answer b t l => fN b fun b => fL (fP fN ft) t fun t => fL fl l fun l => k (.answer b t l)
  | .forward i H l => fN i fun i => fh H fun H => fl l fun l => k (.forward i H l)
  | .complaint i b l => fN i fun i => fN b fun b => fL fl l fun l => k (.complaint i b l)
  | .help i b a c => fN i fun i => fN b fun b => fZ a fun a => fl c fun c => k (.help i b a c)
  | .relay i b l => fN i fun i => fN b fun b => fZs l fun l => k (.relay i b l)
  | .echo e => fe e fun e => k (.echo e)
  | .toKing st l => fStep st fun st => fZs l fun l => k (.toKing st l)
  | .fromKing st r l => fStep st fun st => fN r fun r => fZs l fun l => k (.fromKing st r l)
  | .shown st l => fStep st fun st => fZs l fun l => k (.shown st l)
  | .part st l => fStep st fun st => fZs l fun l => k (.part st l)
  | .sums st l => fStep st fun st => fZs l fun l => k (.sums st l)
  | .digest dg => fd dg fun dg => k (.digest dg)
  | .check st pf => fStep st fun st => fProof fd pf fun pf => k (.check st pf)
  | .mulVec st l r => fStep st fun st => fZs l fun l => fN r fun r => k (.mulVec st l r)
  | .proof st pf => fStep st fun st => fProof fd pf fun pf => k (.proof st pf)
  | .proofEcho st r j pf => fStep st fun st => fN r fun r => fN j fun j => fProof fd pf fun pf =>
      k (.proofEcho st r j pf)
  | .ends st r j l => fStep st fun st => fN r fun r => fN j fun j => fZs l fun l => k (.ends st r j l)
def fPayAll (s : Sd) : Copy (Pay ℕ Z) :=
  fPay (fHd (fSidAs s)) (fLeaf (fSidAs s)) (fStmt (fSidAs s) (fHd (fSidAs s))) fEntry
    (fDigest (fSidAs s) (fHd (fSidAs s)))
def fPayNew (fh : Copy (Header ℕ Z)) : Copy (Pay ℕ Z) :=
  fPay fh fLeafTop (fStmt fSidTop fHdTop) fEntryTop fDigestNew
def fPayTop : Copy (Pay ℕ Z) := fun x k => match x with
  | .hello => k .hello
  | .deal H a b => k (.deal H a b)
  | .stmt st => k (.stmt st)
  | .ask H hs => k (.ask H hs)
  | .answer b t l => k (.answer b t l)
  | .forward i H l => k (.forward i H l)
  | .complaint i b l => k (.complaint i b l)
  | .help i b a c => k (.help i b a c)
  | .relay i b l => k (.relay i b l)
  | .echo e => k (.echo e)
  | .toKing st l => k (.toKing st l)
  | .fromKing st r l => k (.fromKing st r l)
  | .shown st l => k (.shown st l)
  | .part st l => k (.part st l)
  | .sums st l => k (.sums st l)
  | .digest dg => k (.digest dg)
  | .check st pf => k (.check st pf)
  | .mulVec st l r => k (.mulVec st l r)
  | .proof st pf => k (.proof st pf)
  | .proofEcho st r j pf => k (.proofEcho st r j pf)
  | .ends st r j l => k (.ends st r j l)
def fMsg : Copy (Msg ℕ Z) := fun x k => match x with
  | .frame ⟨s, a, b, c, d, p⟩ => fSid s fun s => fN a fun a => fN b fun b => fN c fun c => fN d fun d =>
      fPayAll s p fun p => k (.frame ⟨s, a, b, c, d, p⟩)
  | .give s j y => fSid s fun s => fN j fun j => fSh y fun y => k (.give s j y)
  | .obj q b => fN q fun q => fSigned fSid (fHd fSid) b fun b => k (.obj q b)
def fMsgNew : Copy (Msg ℕ Z) := fun x k => match x with
  | .frame ⟨s, a, b, c, d, p⟩ => fSidTop s fun s => fN a fun a => fN b fun b => fN c fun c => fN d fun d =>
      fPayTop p fun p => k (.frame ⟨s, a, b, c, d, p⟩)
  | .give s j y => fSidTop s fun s => fN j fun j => fSh y fun y => k (.give s j y)
  | .obj q b => fN q fun q => fSigned fSidTop fHdTop b fun b => k (.obj q b)
def fPub : Copy (Pub ℕ Z) := fun x k => match x with
  | ⟨a, b, c, d⟩ => fL fC a fun a => fNs b fun b => fO fC c fun c => fL (fP fStep fC) d fun d => k ⟨a, b, c, d⟩
def fTask : Copy (Task ℕ Z) := fun x k => match x with
  | .msg y m => fZZ y fun y => fN m fun m => k (.msg y m)
  | .committee r => fCommittee r fun r => k (.committee r)
  | .task a g o r r' => fKind a fun a => fN g fun g => fO (fOut fSid) o fun o => fCommittee r fun r =>
      fCommittee r' fun r' => k (.task a g o r r')

theorem fPay_eq : fPay fI fI fI fI fI = fI := by
  funext x k
  cases x <;> simp only [fPay, fZs_eq, fNs_eq, fN_eq, fZ_eq, fStep_eq, fProof_eq, fP_eq, fL_eq, fI]
theorem fPayAll_eq (s : Sd) : fPayAll s = fI := by
  simp only [fPayAll, fSidAs_eq, fHd_eq, fLeaf_eq, fStmt_eq, fEntry_eq, fDigest_eq, fPay_eq]
theorem fPayNew_eq : fPayNew fI = fI := by
  simp only [fPayNew, fLeafTop_eq, fSidTop_eq, fHdTop_eq, fStmt_eq, fEntryTop_eq, fDigestNew_eq,
    fPay_eq]
theorem fPayTop_eq : fPayTop = fI := by funext x k; cases x <;> rfl
theorem fMsg_eq : fMsg = fI := by
  funext x k
  rcases x with ⟨⟨⟩⟩ | _ | _ <;> simp only [fMsg, fSid_eq, fN_eq, fPayAll_eq, fSh_eq, fHd_eq, fSigned_eq, fI]
theorem fMsgNew_eq : fMsgNew = fI := by
  funext x k
  rcases x with ⟨⟨⟩⟩ | _ | _ <;>
    simp only [fMsgNew, fSidTop_eq, fN_eq, fPayTop_eq, fSh_eq, fHdTop_eq, fSigned_eq, fI]
theorem fPub_eq : fPub = fI := by
  funext x k; cases x; simp only [fPub, fC_eq, fNs_eq, fStep_eq, fO_eq, fP_eq, fL_eq, fI]
theorem fTask_eq : fTask = fI := by
  funext x k; cases x <;> simp only [fTask, fZZ_eq, fN_eq, fCommittee_eq, fKind_eq, fOut_eq, fSid_eq, fO_eq, fI]

def fFact (fh : Copy (Header ℕ Z)) (fp : Copy (Pay ℕ Z)) (fd : Copy (Digest ℕ Z)) : Copy (Fact ℕ Z) :=
  fun x k => match x with
  | .ok t => fTask t fun t => k (.ok t)
  | .holds o => fOut fSidTop o fun o => k (.holds o)
  | .joined s j y => fSidTop s fun s => fN j fun j => fSh y fun y => k (.joined s j y)
  | .made s l p => fSidTop s fun s => fN l fun l => fp p fun p => k (.made s l p)
  | .sent s l p => fSidTop s fun s => fN l fun l => fp p fun p => k (.sent s l p)
  | .got s l p => fSidTop s fun s => fN l fun l => fp p fun p => k (.got s l p)
  | .dealt s a H => fSidTop s fun s => fL fZs a fun a => fh H fun H => k (.dealt s a H)
  | .first s i H => fSidTop s fun s => fN i fun i => fh H fun H => k (.first s i H)
  | .good s i H a b => fSidTop s fun s => fN i fun i => fh H fun H => fZs a fun a => fZs b fun b =>
      k (.good s i H a b)
  | .keyed s i H a => fSidTop s fun s => fN i fun i => fh H fun H => fZ a fun a => k (.keyed s i H a)
  | .pts s i H a => fSidTop s fun s => fN i fun i => fh H fun H => fZs a fun a => k (.pts s i H a)
  | .said st => fStmt fSidTop fHdTop st fun st => k (.said st)
  | .failed s b i q => fSidTop s fun s => fN b fun b => fN i fun i => fN q fun q => k (.failed s b i q)
  | .echoed e => fEntryTop e fun e => k (.echoed e)
  | .held e => fEntryTop e fun e => k (.held e)
  | .used s st r p => fSidTop s fun s => fStep st fun st => fN r fun r => fPub p fun p => k (.used s st r p)
  | .king s st r => fSidTop s fun s => fStep st fun st => fN r fun r => k (.king s st r)
  | .opened s st l => fSidTop s fun s => fStep st fun st => fZs l fun l => k (.opened s st l)
  | .digestEchoed dg => fd dg fun dg => k (.digestEchoed dg)
  | .digestHeld dg => fd dg fun dg => k (.digestHeld dg)
  | .fellBack s => fSidTop s fun s => k (.fellBack s)
  | .proved s st r j pf => fSidTop s fun s => fStep st fun st => fN r fun r => fN j fun j => fProof fd pf fun pf =>
      k (.proved s st r j pf)
  | .proofEchoed s st r j pf => fSidTop s fun s => fStep st fun st => fN r fun r => fN j fun j =>
      k (.proofEchoed s st r j pf)
  | .proofHeld s st r j pf => fSidTop s fun s => fStep st fun st => fN r fun r => fN j fun j =>
      k (.proofHeld s st r j pf)
  | .endsOn s st r j pf => fSidTop s fun s => fStep st fun st => fN r fun r => fN j fun j =>
      k (.endsOn s st r j pf)
  | .ends s st r j l => fSidTop s fun s => fStep st fun st => fN r fun r => fN j fun j => fZs l fun l =>
      k (.ends s st r j l)
  | .tookSums dg => fd dg fun dg => k (.tookSums dg)
  | .tookCheck s st j pf => fSidTop s fun s => fStep st fun st => fN j fun j => k (.tookCheck s st j pf)
  | .took s st j i D pf l => fSidTop s fun s => fStep st fun st => fN j fun j => fN i fun i =>
      k (.took s st j i D pf l)
  | .given q s y => fN q fun q => fSidTop s fun s => fSh y fun y => k (.given q s y)
  | .decoded s y => fSidTop s fun s => fSh y fun y => k (.decoded s y)
  | .obj q b => fN q fun q => fSigned fSidTop fHdTop b fun b => k (.obj q b)
  | .result s j y => fSidTop s fun s => fN j fun j => fZ y fun y => k (.result s j y)

theorem fFact_eq : fFact fI fI fI = fI := by
  funext x k
  cases x <;> simp only [fFact, fTask_eq, fOut_eq, fSidTop_eq, fN_eq, fSh_eq, fZs_eq, fNs_eq, fL_eq, fHdTop_eq,
    fStmt_eq, fEntryTop_eq, fStep_eq, fPub_eq, fSigned_eq, fZ_eq, fProof_eq, fI]

end Wit

end Gyre.Async
