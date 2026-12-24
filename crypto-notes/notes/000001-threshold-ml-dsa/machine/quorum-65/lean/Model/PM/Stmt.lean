import Model.PM.Defs
import Model.PF2.Low
import Model.AG.Tail
/-! The games between the functionality with seeds and the solvers, and the hops. -/
namespace E2E.PM
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Prog PF2
open Lighter (CallS AnsS Vq Got Ph PS Pos Played ysLaw plant)
open Lighter.Layer (hashAll)
open Sig.Encode (sigC IsBytes w1Encode)

/-- Notes μ at each phase that is answered. -/
def noteS (u : List Y) (q : CallS) : FS (AnsS × List Y) :=
  .ask q fun a => .ret (a, match q, a with | .phase μ _, .offsets _ => μ :: u | _, _ => u)
abbrev Out := Sg × Option (Nat → Fq)
noncomputable def coreW (E : Env) (ρ : Rho) (t : List Fq) (n : Nat) (A : Adv2) : FS Out :=
  (A.via (funW (E.xa ρ) ρ t n) sW0).map fun r => (r.1, r.2.2.2.2.e)
/-- More valid signatures than phases on μ. -/
noncomputable def judge (l : Nat) (E : Env) (ρ : Rho) (t : List Fq) (o : Out) (u : List Y) : Prog Bytes Y Bool :=
  match o.2 with
  | some e => let k : Key := ⟨ρ, moveT (E.xa ρ) t e⟩
    (muProg k o.1.1).bind fun μ => if u.count μ < (cutS o.1.2).length then (many l).ver E k o.1.1 o.1.2 else .ret false
  | none => .ret false
noncomputable def judged (l : Nat) (E : Env) (ρ : Rho) (t : List Fq) (T : FS Out) : FS (Bool × List Y) :=
  (T.via noteS []).bind fun r => (upH (judge l E ρ t r.1 r.2)).map (·, r.2)
/-- A bit as a solution: the shift −t makes 0 a solution, on a string μ that is not in the list. -/
noncomputable def sol0 (t : Vq) (r : Bool × List Y) : Lighter.Sol :=
  ⟨((univ Y).find? (· ∉ r.2)).getD fun _ => 0, fun _ => if r.1 then 0 else 16, fun _ => 0, fun _ => 0, fun i => - t i⟩
noncomputable def evM (l : Nat) (E : Env) (k : FKey) (n : Nat) (A : Adv2) : FS (Bool × List Y) :=
  judged l E k.rho (tOf (E.xa k.rho) k.s) (coreW E k.rho (tOf (E.xa k.rho) k.s) n A)
noncomputable def valS (E : Env) (k : FKey) (T : FS (Bool × List Y)) : Rat := (draws Lighter.wideN 0 2902).E fun w =>
  KL.winS0 E.sib (cutA (E.xa k.rho)) (keyC k w) 724481 (T.map (sol0 (KL.abar (cutA (E.xa k.rho)) k.s)))

/-- H apart from the functionality: all shown values, and the commitments. -/
structure WM where
  tbl : Table Bytes Y := []
  nb : Nat := 0
  ws : Nat → Nat → Vq := fun _ _ _ => 0
section
variable (sb : Lighter.Ball) (M : Mat)
/-- Values are copied up to the first position without a pair; the others are new. -/
noncomputable def copyM (μ : Y) : Bool → List (Vq × Y) → Table Bytes Y → FS (Table Bytes Y)
  | _, [], τ => .ret τ
  | cp, x :: l, τ => let pts := KL.pointsAt M μ x.1 x.2
    if pts.any fun z => (look τ z).isSome then Prog.fail else
    (if cp then upH (hashAll pts) else .coin ysLaw .ret).bind fun ys => copyM μ (cp && (KL.select sb ys).isSome) l (plant pts ys τ)
noncomputable def wrapM (s : WM) : CallS → FS (AnsS × WM)
  | .base (.hash x) => .coin (lazy (univ Y) s.tbl x) fun r => .ret (.base (.y r.1), { s with tbl := r.2 })
  | .base (.sample row f xa void) => .ask (.base (.sample row f xa void)) fun a => match a with
    | .ws w => .ret (.ws w, { s with nb := s.nb + 1, ws := E2E.upd s.ws s.nb w })
    | a => .ret (a, s)
  | .phase μ l => .ask (.phase μ l) fun a => match a with
    | .offsets ds => (copyM sb M μ true ((l.zip ds).map fun p => (fun i => s.ws p.1.1 p.1.2.1 i + p.1.2.2 i, p.2)) s.tbl).map fun τ =>
        (.offsets ds, { s with tbl := τ })
    | a => .ret (a, s)
  | q => .ask q fun a => .ret (a, s)
noncomputable def apartM {α : Type} (T : FS α) : FS α := (T.via (wrapM sb M) {}).map Prod.fst
end
/-- The values of a rejecting record as they were kept, or from a cell. -/
noncomputable def srcK : Src (CQ Nat) (List Y) := ⟨fun _ => .coin (unifT Y) .ret, fun _ => .ret (), fun _ ys _ => .ret ys, fun _ => .coin ysLaw .ret⟩
noncomputable def srcC : Src (CQ Nat) (List Y) :=
  { srcK with fill := fun b => .ask (.fill b) fun _ => .ret (), live := fun j _ _ => .ask (.read j.1 j.2) .ret }
section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (t : List Fq) {α : Type}
noncomputable def valC (S : Src (CQ Nat) (List Y)) (cut : Bool) (T : FS α) (g : α → Rat) : Rat :=
  ((T.via (srvT H E ρ sd m S cut t) sM0).run (U.fresh ysLaw []) ()).E fun r => g r.1.1
noncomputable def valH (T : FS α) (g : α → Rat) : Rat := ((T.via (srvT H E ρ sd m srcH true t) sM0).run (lazy (univ Y)) []).E fun r => g r.1.1
/-- The solver with t from the start, and with t at the shift. -/
noncomputable def solved (T : FS Out) : Rat := win ((T.via (srvT H E ρ sd m srcH true t) sM0).bind fun r =>
  (endM H E ρ sd m t r.1.2 r.1.1 r.2).bind (checkM E.sb (E.xa ρ) (addL t ((r.1.2.map (shiftOf (E.xa ρ))).getD [])))) []
noncomputable def goodM (n : Nat) (A : Adv2) : Rat :=
  win (((bodyM H E ρ sd m n A).via (feed fun _ => t) none).bind fun r => checkM E.sb (E.xa ρ) (addL t (r.2.getD [])) r.1) []
end
noncomputable def pTwice (sb : Sb) : Rat := ysLaw.Pr fun ys => decide (Twice (Env.sib ⟨fun _ _ _ => 0, sb⟩) ys)

def StOk : Prop := (∀ l, (many l).Ok) ∧ single.Ok
/-- From the true pool to the functionality with phases. -/
def StBlk : Prop := ∀ l E n A qH qM, Budget Q2.isHash A qH → Budget Q2.isMsg A qM → qM ≤ 2 ^ 255 →
  succ3 (many l) E n A ≤ (fkey.E fun k => if k.pass then valS E k (evM l E k n A) else 0) + (δ2 n (qH + 3 * l) qM - poolLoss n qH qM)
def StBud : Prop := ∀ l E k n A qH qM, Budget Q2.isHash A qH → Budget Q2.isMsg A qM → ∀ T ∈ [evM l E k n A, apartM E.sib (cutA (E.xa k.rho)) (evM l E k n A)],
  Budget CallS.isHash T (qH + 3 * l + 96 * qM + 2) ∧ Budget CallS.isSample T (n / 8)
def StApart : Prop := ∀ sb M k, KL.Apart M → ∀ (α : Type) (T : FS α) (g : α → List Y → Rat), (∀ a u, 0 ≤ g a u) →
  (T.run (KL.stepP sb M k true) .init).E (fun r => g r.1 r.2.low.used) ≤ ((apartM sb M T).run (KL.stepP sb M k true) .init).E fun r => g r.1 r.2.low.used
/-- The chance of the bit in the simulation of the analysis. -/
noncomputable def simM (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (t : List Fq) {α : Type} (T : FS α) (g : α → Rat) : Rat :=
  ((apartM E.sib (cutA (E.xa ρ)) T).run (Lw.stS H E (E.xa ρ) sd m y t) (.init, ⟨[], [], 1, 0, fun _ => .done⟩, [])).E fun r => g r.1
def StRenyi : Prop := StApart → ∀ (H : AnaL), H.Holds → ∀ (n q : Nat) (T : Lw.Ix → FS (Bool × List Y)) (G : Lw.Ix → Rat), (∀ i, 0 ≤ G i) →
  (∀ i, ∀ P ∈ [T i, apartM i.E.sib (cutA i.A) (T i)], Budget CallS.isHash P q ∧ Budget CallS.isSample P (n / 8)) →
  (∀ i, KL.Apart (cutA i.A) → (H.ana.simW.E fun m => (unifT Y).E fun y => simM H i.E i.k.rho i.sd m y (tOf i.A i.s) (T i) fun r => ind r.1) ≤ G i) →
  let x := Lw.ixLaw.E fun i => if i.k.pass then valS i.E i.k (T i) else 0
  H.δ n q ≤ x → (x - H.δ n q) ^ (H.b + 1) ≤ H.C n * Lw.ixLaw.E G ^ H.b
def StOne : Prop := ∀ H E ρ sd m y t, KL.Apart (cutA (E.xa ρ)) → ∀ (α : Type) (T : FS α) (g : α → Rat), (∀ a, 0 ≤ g a) →
  simM H E ρ sd m y t T g ≤ valC H E ρ sd m t srcK false T g
def StLate : Prop := ∀ H E ρ sd m t (α : Type) (T : FS α) (g : α → Rat), (∀ a, 0 ≤ g a) →
  valC H E ρ sd m t srcK false T g ≤ valC H E ρ sd m t srcC false T g
def StCut : Prop := ∀ H E ρ sd m t (α : Type) (T : FS α) (g : α → Rat) (b : Nat), Test g → Budget CallS.isSample T b →
  valC H E ρ sd m t srcC false T g ≤ valC H E ρ sd m t srcC true T g + (32 * b : Nat) * pTwice E.sb
def StBall : Prop := (unifT Sb).E pTwice ≤ 1 / 2 ^ 215
def StSwap : Prop := ∀ H E ρ sd m t, KL.Apart (cutA (E.xa ρ)) → ∀ (α : Type) (T : FS α) (g : α → Rat), (∀ a, 0 ≤ g a) →
  valC H E ρ sd m t srcC true T g ≤ valH H E ρ sd m t T g
/-- Two signatures at offsets of one commitment, and two with one point. -/
def StAlg : Prop := ∀ (E : Env) (k : Key) σ σ' w1 w1', IsBytes σ → IsBytes σ' → σ ≠ σ' → sigW1 E k σ = some w1 → sigW1 E k σ' = some w1' →
  (∀ (W : Vq) ν ν', ν < 2 ^ 15 → ν' < 2 ^ 15 → w1Encode w1 = KL.enc (KL.cand (cutA (E.xa k.ρ)) W ν) →
    w1Encode w1' = KL.enc (KL.cand (cutA (E.xa k.ρ)) W ν') → (if ν = ν' then sigC σ = sigC σ' else E.sib (sigC σ) ≠ E.sib (sigC σ')) →
    (sisOf E k σ σ' ν ν').Ok sisWide (E.xa k.ρ) k.t) ∧
  (w1Encode w1 = w1Encode w1' → sigC σ = sigC σ' → ∀ t, (sisOf E ⟨k.ρ, []⟩ σ σ' 0 0).Ok sisStd (E.xa k.ρ) t)
def StCase : Prop := StAlg → ∀ H E ρ sd m t l, KL.Apart (cutA (E.xa ρ)) → ∀ T : FS Out,
  valH H E ρ sd m t (judged l E ρ t T) (fun r => ind r.1) ≤ solved H E ρ sd m t T
def StShift : Prop := (∀ H E ρ sd m t n A, solved H E ρ sd m t (coreW E ρ t n A) ≤ goodM H E ρ sd m t n A) ∧
  ∀ H n A, succKM (koM H n A) = Lw.ixLaw.E fun i => H.ana.simW.E fun m => goodM H i.E i.k.rho i.sd m (tOf i.A i.s) n (A i.E)
def StHard : Prop := ∀ B, succKM B ≤ hardM B
def StAsks : Prop := ∀ H n Q T a b, AG.Within2 T a b → ∀ sb M t,
  Budget (fun _ => 1) (solveM (koAllM H n Q T) sb M t) (a + 98 * b + 2) ∧ Budget isH (koAllM H n Q T sb M) (a + 98 * b + 2)
/-- **The tails**, in the form of AG.tail. -/
def StTail : Prop := ∀ (H : AnaL), H.Holds → ∀ N κ a, Fig.Tier H N κ a → ∀ l n Q qH qM : Nat, n ≤ N → qH + 3 * l + 96 * qM + 2 ≤ 2 ^ 255 →
  ∀ T : Nat → Env → Adv2, AG.Within2 T qH qM → ∀ (x : Rat) (ε : Nat → Rat), x ≤ Skel.lsum (List.range Q) ε →
  (∀ j, ε j ≤ envLaw.E (fun E => succ3 (many l) E n (T j E)) + poolLoss n qH qM) →
  x ≤ Q * (κ * (hardM (koAllM H n Q T) + (n / 8 : Nat) / 2 ^ 210) + a + δ3 n (qH + 3 * l) qM)
def StSingle : Prop := StAlg → ∀ n Q qH qM : Nat, ∀ T : Nat → Env → Adv2, AG.Within2 T qH qM →
  Skel.lsum (List.range Q) (fun j => envLaw.E fun E => succ3 single E n (T j E)) ≤
    Q * (succSIS sisStd (sisOne n Q T) + ((qH : Rat) + 101 * qM + 6) ^ 2 / 2 ^ 384)

end E2E.PM
