import Model.Sim
namespace E2E
open MM Fields Classical Skel

noncomputable def engAt (R : Par) : Sys RunIn RunOut :=
  ⟨Om × RunSt, (unifT Om).map fun ω => (ω, .init), fun s x => .pure ((R.step s.1 s.2 x).1, (s.1, (R.step s.1 s.2 x).2))⟩
noncomputable def engKB (R : Par) : Sys RunIn RunOut :=
  ⟨Om × RunSt × Option Fix, (unifT Om).map fun ω => (ω, .init, none),
   fun s x => (R.stepKB s.1 s.2.1 (R.fresh s.1 (R.step s.1 s.2.1 x).2) s.2.2 x).map fun r => (r.1, (s.1, r.2))⟩
noncomputable def engR (R : Par) : Sys RunIn RunOut :=
  ⟨Om × RunSt, (unifT Om).map fun ω => (ω, .init), fun s x => (R.stepR s.1 s.2 x).map fun r => (r.1, (s.1, r.2))⟩
def StmtEB : Prop := ∀ R : Par, R.Ok → R.kind = .batch → ¬ R.pk → SysClose (1 / 2 ^ 249) (engAt R) (engKB R)
def StmtEP : Prop := ∀ R : Par, R.Ok → R.pk → SysClose (1 / 2 ^ 249) (engAt R) (engKB R)
def StmtEK : Prop := ∀ R : Par, R.Ok → R.kind = .keygen → SysClose (1 / 2 ^ 249) (engAt R) (engKB R)
def StmtER : Prop := ∀ R : Par, R.Ok → R.kind = .reshare → SysClose (1 / 2 ^ 249) (engAt R) (engR R)
def StmtE : Prop := StmtEB → StmtEP → StmtEK → StmtER → ∀ (U : Setup) (cap : Caps) (named : Bool) (α : Type) (A : Adv α)
  (fin : Env → α → World → Prog VQ VA Bool), play U cap named A fin eng ≤ play U cap named A fin engI + cap.run * (1 / 2 ^ 249)

def What.len : What → Nat × Nat
  | .seed => (12, 0) | .tz .. => (0, 1024) | .tee _ => (51, 49) | .load _ K => (2048, 1024 * K)
  | .psi .. => (10, 0) | .v _ _ L => (L.length, 0) | .gate _ _ _ m _ => (60 * m, 0) | .key .. => (1, 0)
def SaneStep (h : VH) : VQ → VA → Prop
  | .hash x, a => ∃ y, a = .y y ∧ ∀ y', look h.tbl x = some y' → y' = y
  | .reply n i _, .out (.pass _ cs _) => ∃ R, h.pars[n]? = some R ∧ cs.length = R.stop i ∧ R.keeps i ∧
      (∀ cs', ¬ h.Passed n i cs') ∧ ∀ j ∈ R.hon R.places, ∃ src, h.Joined n j src
  | .fin .., .out (.pass ..) => False
  | .form _ _ (.key ..), a => a = .vec .nil ∨ a = .vec ⟨[1], []⟩
  | .form _ _ w, a => ∃ v, a = .vec v ∧ v.Len w.len
  | _, _ => True
def Sane (E : Env) (cap : Caps) (S : Sys VQ VA) : Prop :=
  ∃ I : VH → S.σ → Prop, (∀ s, S.init.Supp s → I [] s) ∧ ∀ h s q r, I h s → Legal E h cap q → (S.step s q).Supp r →
    SaneStep h q r.1 ∧ I ((q, r.1) :: h) r.2
def StmtA1 : Prop := ∀ (E : Env) (cap : Caps), Sane E cap (vaultSys E engI cap.run)
/-- The adversary with the honest parties' public side and the end of the game, as one program over the vault. -/
noncomputable def prog (U : Setup) (cap : Caps) (named : Bool) {α : Type} (A : Adv α) (fin : α → World → Prog VQ VA Bool)
    (E : Env) : Prog VQ VA Bool := ((A E).via (ctrl U cap E named) {}).bind fun r => fin r.1 r.2
def StmtA2 : Prop := ∀ (U : Setup) (cap : Caps) (named : Bool) (E : Env) (S : Sys VQ VA), Sane E cap S →
  (∀ A, ((prog U cap named A (forged (Signed U)) E).out S).Pr id ≤
    Skel.lsum (List.range cap.kg) fun j => wonAt E cap S j (prog U cap named A (forged (Signed U)) E)) ∧
  ∀ A, ((prog U cap named A guessed E).out S).Pr id ≤
    Skel.lsum (List.range cap.kg) fun j => wonAt E cap S j (prog U cap named A guessed E)
def StmtL : Prop := ∀ (U : Setup) (cap : Caps) (A : Adv (Key × Bytes × Bytes)),
  (∀ named, succUF U cap named (fun s => Level1 U s) A ≤ succUF U cap named (Signed U) A) ∧
  succUF U cap true (fun s => Level4 U s) A ≤ succUF U cap true (Signed U) A
/-- Record the messages of all requests. -/
def noteReq (l : List Bytes) (q : Cmd) : Prog Cmd Ans (Ans × List Bytes) :=
  .ask q fun a => .ret (a, match q with | .request _ _ M => M :: l | _ => l)
def liftC {α : Type} : Prog Bytes Y α → Prog Cmd Ans α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .y y => liftC (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftC (k b)
/-- A recovered key signs a message that was never requested. -/
noncomputable def keyToForge (A : Adv (Key × (Nat → Int))) : Adv (Key × Bytes × Bytes) := fun E =>
  ((A E).via noteReq []).bind fun r => (liftC (signZero E r.1.1 r.1.2 r.2)).map fun o => (r.1.1, o)
def StmtZ : Prop := ∀ (E : Env) (k : Key) (x : Nat → Int) (msgs : List Bytes) (τ : Table Bytes Y), Short x →
  tOf (E.xa k.ρ) x = k.t → k.Hinted → ∀ r, ((signZero E k x msgs).run (lazy (univ Y)) τ).Supp r →
    r.1.1 ∉ msgs ∧ ((verifyProg E k r.1.1 r.1.2).run (lazy (univ Y)) r.2).Pr (·.1) = 1
def StmtKey : Prop := StmtZ → ∀ (U : Setup) (cap : Caps) (A : Adv (Key × (Nat → Int))),
  succKey U cap A ≤ succUF U cap false (Signed U) (keyToForge A) ∧ ∀ E qH qM, Prog.Budget Cmd.isHash (A E) qH →
    Prog.Budget Cmd.isMsg (A E) qM → Prog.Budget Cmd.isHash (keyToForge A E) (qH + 3) ∧ Prog.Budget Cmd.isMsg (keyToForge A E) qM

def StmtB : Prop := StmtZ → ∀ (E : Env) (cap : Caps) (j : Nat) (α : Type) (T : Prog VQ VA α),
  wonAt E cap (vaultSys E engI cap.run) j T ≤ succF2 E cap.blk (simAdv E j T)
def StmtC : Prop := ∀ (U : Setup) (cap : Caps) (named : Bool) (E : Env) (j qH qM : Nat),
  (∀ A, Prog.Budget Cmd.isHash (A E) qH → Prog.Budget Cmd.isMsg (A E) qM →
    Prog.Budget Q2.isHash (simAdv E j (prog U cap named A (forged (Signed U)) E)) (qH + 512 * qM + 3) ∧
    Prog.Budget Q2.isMsg (simAdv E j (prog U cap named A (forged (Signed U)) E)) (8 * qM)) ∧
  ∀ A, Prog.Budget Cmd.isHash (A E) qH → Prog.Budget Cmd.isMsg (A E) qM →
    Prog.Budget Q2.isHash (simAdv E j (prog U cap named A guessed E)) (qH + 512 * qM + 3) ∧
    Prog.Budget Q2.isMsg (simAdv E j (prog U cap named A guessed E)) (8 * qM)

end E2E
