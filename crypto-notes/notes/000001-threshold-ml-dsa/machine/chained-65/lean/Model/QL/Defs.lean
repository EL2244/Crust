import Model.QL.ReDef
import Model.QM.PoolDef
import Model.QM.Flat
import Model.PF2.LowA
/-! The games between the functionality with seeds and the solver, for adversaries that call H in superposition. -/
namespace E2E.QM
open MM Fields Classical Skel Skel.Q E2E.PF2
open Lighter (CallS AnsS StS Vq)

abbrev HReg := Reg Bytes Y
variable {R : HReg}
abbrev QF (R : HReg) := QP R Q2 A2 (Bytes × Bytes)
abbrev QForger (R : HReg) := Sb → Mat → QP R (Bytes ⊕ List Fq) (Y ⊕ List Fq) Sol
noncomputable def succKLq (B : QForger R) : Rat := succKL fun sb A => (B sb A).den liftB
/-- The algorithm that reads its register classically before each call in superposition. -/
noncomputable def flatT (T : QF R) : Adv2 := flat (liftH2 (readAll R.y0 R.pts)) T R.v0
noncomputable def prog3Q (E : Env) (k : FKey) (n : Nat) (T : QF R) : QP R (Bytes ⊕ PQ Ix2 (List FP)) (Y ⊕ PA (List FP) Y) Bool :=
  (T.via (fun3 E k n) (fun _ => []) ({}, {}, [])).bind fun r => .ofProg (liftP (finish E k r.2.2.1 r.1 r.2.2.2))
/-- The value of the game over the ideal pool. -/
noncomputable def win2 (E : Env) (n : Nat) (T : QF R) : Rat :=
  fkey.E fun k => if k.pass then val (univ Y) [] (poolIdeal (pool n) (univ Y) (prog3Q E k n T)) else 0
noncomputable def advWQ (E : Env) (ρ : Rho) (t : List Fq) (n : Nat) (T : QF R) : QP R CallS AnsS Lighter.Sol :=
  (T.via (funW (E.xa ρ) ρ t n) (·.2.1) sW0).bind fun r => .ofProg (finW E ρ t r.2.2.2.2 r.1)

/-! ### The functionality with phases over H and draws of late shifts. -/
abbrev RQ := Y × Vq
noncomputable def reOf (A : Mat) : Re Bytes RQ Y := ⟨fun _ => Dist.unif (univ Y), fun q d => KL.pointsAt A q.1 q.2 d⟩
abbrev RP (α : Type) := Prog (Bytes ⊕ RQ) (Y ⊕ Y) α
def upR {α : Type} : Prog Bytes Y α → RP α
  | .ret x => .ret x
  | .ask x k => .ask (.inl x) fun a => match a with | .inl y => upR (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => upR (k b)
section
variable (sb : Lighter.Ball) (A : Mat)
noncomputable def chooseR (μ : Y) : List Vq → RP (List (Y × Option Lighter.Two))
  | [] => .ret []
  | w :: l => .ask (.inr (μ, w)) fun a => match a with
    | .inr d => let pts := KL.pointsAt A μ w d
      (upR (Lighter.Layer.hashAll pts)).bind fun ys => (chooseR μ l).map ((d, if pts.Nodup then KL.select sb ys else none) :: ·)
    | _ => Prog.fail
/-- As stepS, with the table outside. -/
noncomputable def implF (k : Lighter.Key) (σ : StS) : CallS → RP (AnsS × StS)
  | .base (.hash x) => (upR (askH x)).map fun y => (.base (.y y), σ)
  | .phase μ l => let js := l.map fun p => (p.1, p.2.1)
    match js.mapM σ.nonce with
    | some ns => if 1 ≤ l.length ∧ l.length ≤ 20 ∧ js.Nodup ∧ ns.all (·.free) then
        (chooseR sb A μ ((l.zip ns).map fun p i => KL.abar A p.2.y i + p.1.2.2 i)).map fun r =>
          let φ : Lighter.Phase := match r.mapM (·.2) with | some cs => .fixed (js.zip (ns.zip cs)) | none => .done
          (.offsets (r.map (·.1)), ⟨{ σ.low with used := μ :: σ.low.used }, σ.blocks, Lighter.mark σ.nonce js false, σ.phases ++ [φ]⟩)
      else .ret (.base .no, σ)
    | none => .ret (.base .no, σ)
  | q => .coin (KL.stepS sb A k σ q) .ret
noncomputable def payF (t : Vq) (x : Lighter.Sol) (used : List Y) : RP Bool :=
  if x.μ ∈ used then .ret false else upR (KL.check 724481 sb A (fun i => t i + x.sh i) x)
end
def stS0 : StS := ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩
noncomputable def gameRQ (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (T : QF R) : QP R (Bytes ⊕ RQ) (Y ⊕ Y) Bool :=
  ((advWQ E k.rho (tOf (E.xa k.rho) k.s) n T).via (implF E.sib (cutA (E.xa k.rho)) (keyC k w)) (fun _ => []) stS0).bind fun r =>
    .ofProg (payF E.sib (cutA (E.xa k.rho)) (KL.abar (cutA (E.xa k.rho)) k.s) r.1 r.2.low.used)

/-! ### H apart from the oracle of the functionality. Calls inl go to H, calls inr to the functionality. -/
structure WO where
  ov : Table Bytes Y := []
  nb : Nat := 0
  ws : Nat → Nat → Vq := fun _ _ _ => 0
abbrev OP (α : Type) := Prog (Bytes ⊕ CallS) (Y ⊕ AnsS) α
def askF {α : Type} (q : CallS) (k : AnsS → OP α) : OP α := .ask (.inr q) fun a => match a with | .inr b => k b | _ => Prog.fail
def askO {α : Type} (x : Bytes) (k : Y → OP α) : OP α := .ask (.inl x) fun a => match a with | .inl y => k y | _ => Prog.fail
/-- The values of the functionality's oracle at the listed points. -/
def readF : List Bytes → OP (Table Bytes Y)
  | [] => .ret []
  | x :: l => askF (.base (.hash x)) fun a => match a with | .base (.y y) => (readF l).map ((x, y) :: ·) | _ => Prog.fail
/-- After a phase, the values at its points are written over H. -/
noncomputable def wrapO (A : Mat) (s : WO) : CallS → OP (AnsS × WO)
  | .base (.hash x) => match look s.ov x with
    | some y => .ret (.base (.y y), s)
    | none => askO x fun y => .ret (.base (.y y), s)
  | .base (.sample row f xa void) => askF (.base (.sample row f xa void)) fun a => match a with
    | .ws w => .ret (.ws w, { s with nb := s.nb + 1, ws := upd s.ws s.nb w })
    | a => .ret (a, s)
  | .phase μ l => askF (.phase μ l) fun a => match a with
    | .offsets ds => (readF ((l.zip ds).flatMap fun p => KL.pointsAt A μ (fun i => s.ws p.1.1 p.1.2.1 i + p.1.2.2 i) p.2)).map fun u =>
        (.offsets ds, { s with ov := u ++ s.ov })
    | a => .ret (a, s)
  | q => askF q fun a => .ret (a, s)
/-- The check on H at a point that was not written, and its result as a solution for the functionality: the shift -t makes 0 a solution. -/
noncomputable def finO (sb : Lighter.Ball) (A : Mat) (t : Vq) (x : Lighter.Sol) (s : WO) : OP Lighter.Sol :=
  let pt := bytesOf x.μ ++ KL.enc x.w1; let no : Lighter.Sol := ⟨x.μ, fun _ => 16, fun _ => 0, fun _ => 0, fun _ => 0⟩
  if (look s.ov pt).isSome then .ret no else askO pt fun y =>
    .ret (if KL.Solves 724481 A (fun i => t i + x.sh i) (KL.chal sb y) x then ⟨x.μ, fun _ => 0, fun _ => 0, fun _ => 0, fun i => - t i⟩ else no)
/-- H as a table of one's own. -/
noncomputable def own (τ : Table Bytes Y) : Bytes ⊕ CallS → FS ((Y ⊕ AnsS) × Table Bytes Y)
  | .inl x => .coin (lazy (univ Y) τ x) fun r => .ret (.inl r.1, r.2)
  | .inr q => .ask q fun a => .ret (.inr a, τ)
noncomputable def outer (E : Env) (ρ : Rho) (t : List Fq) (n : Nat) (A : Adv2) : FS Lighter.Sol :=
  ((((advW E ρ t n A).via (wrapO (cutA (E.xa ρ))) {}).bind fun r => finO E.sib (cutA (E.xa ρ)) (vq (t.getD · 0)) r.1 r.2).via own []).map Prod.fst
noncomputable def winO (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (A : Adv2) : Rat :=
  KL.winS0 E.sib (cutA (E.xa k.rho)) (keyC k w) 724481 (outer E k.rho (tOf (E.xa k.rho) k.s) n A)

/-! ### The solver. The functionality is served from records, on a table of its own. -/
section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (n : Nat)
noncomputable def privS (t : List Fq) (s : Lw.S2) : Bytes ⊕ CallS → Prog Bytes Y ((Y ⊕ AnsS) × Lw.S2)
  | .inl x => .ask x fun v => .ret (.inl v, s)
  | .inr q => .coin (Lw.stS H E (E.xa ρ) sd m y t s q) fun r => .ret (.inr r.1, r.2)
noncomputable def servedQ {α : Type} (t : List Fq) (s : WO × Lw.S2) (T : FS α) : Prog Bytes Y (α × WO × Lw.S2) :=
  ((T.via (wrapO (cutA (E.xa ρ))) s.1).via (privS H E ρ sd m y t) s.2).map fun r => (r.1.1, r.1.2, r.2)
abbrev SC := Option (List Fq) × SW × WO × Lw.S2
/-- t is asked for at the shift. -/
noncomputable def funC (s : SC) (q : Q2) : FB2 (A2 × SC) :=
  let go := fun (ot : Option (List Fq)) => (liftB (servedQ H E ρ sd m y (ot.getD []) s.2.2 (funW (E.xa ρ) ρ (ot.getD []) n s.2.1 q))).map
    fun r => (r.1.1, ot, r.1.2, r.2)
  match s.1, q with
  | none, .kg (.shift e) => .ask (.inr (shiftOf (E.xa ρ) e)) fun a => match a with | .inr t => go (some t) | _ => Prog.fail
  | ot, _ => go ot
noncomputable def endC (r : Sg × SC) : FB2 Sol :=
  (liftB (servedQ H E ρ sd m y (r.2.1.getD []) r.2.2.2 (finW E ρ (r.2.1.getD []) r.2.2.1.2.2.2 r.1))).map fun x => toSol x.1
end
def sC0 : SC := (none, sW0, {}, .init, ⟨[], [], 1, 0, fun _ => .done⟩, [])
/-- **The forger.** Calls in superposition see the points that it has written. -/
noncomputable def koQ (H : AnaL) (n : Nat) (T : Env → QF R) : QForger R := fun sb M =>
  .coin xaLaw fun xa => .coin (draws unifP 0 12) fun sd =>
    let ρ := FKey.rho ⟨fun _ => 0, sd⟩; let E := Env.plant ⟨xa, sb⟩ ρ M
    .coin H.ana.simW fun m => .coin (unifT Y) fun y =>
      ((T E).via (funC H E ρ sd m y n) (fun s => s.2.1.2.1 ++ s.2.2.1.ov) sC0).bind fun r => .ofProg (endC H E ρ sd m y r)
noncomputable def mlweQ (B : QForger R) (E : Env) (A : Mat) (t : List Fq) : QP R Bytes Y Bool :=
  ((B E.sb A).via (feed fun _ => t) (fun _ => []) none).bind fun r => .ofProg (solCheck E.sb A (addL t (r.2.getD [])) r.1)
noncomputable def stmQ (B : QForger R) (E : Env) (A : Mat) (t : List Fq) : QP R Bytes Y Sol :=
  ((B E.sb A).via (feed (subL t)) (fun _ => []) none).map Prod.fst
noncomputable def advMLWEq (D : Env → Mat → List Fq → QP R Bytes Y Bool) : Rat :=
  advMLWE fun A t => envLaw.bind fun E => ((D E A t).den id).out sysH
noncomputable def succSTMq (S : Env → Mat → List Fq → QP R Bytes Y Sol) : Rat :=
  succSTM fun sb A t => .coin xaLaw fun xa => (S ⟨xa, sb⟩ A t).den id
noncomputable def hardQ (B : QForger R) : Rat := advMLWEq (mlweQ B) + succSTMq (stmQ B)

/-! ### Statements, for q calls of H and m other calls. -/
def Bud (T : QF R) (q m : Nat) : Prop := T.Budget Q2.isHash 1 q ∧ T.Budget Q2.isMsg 0 m
/-- From the ideal pool to the functionality with phases, but for a collision. -/
def StBlocksQ : Prop := ∀ (R : HReg) (E : Env) (k : FKey) (n q m : Nat) (T : QF R), Bud T q m →
  (∃ C : QP R Bytes Y (Bytes × Bytes), C.Budget (fun _ => 1) 1 (q + 99 * m + 2) ∧
    val (univ Y) [] (poolIdeal (pool n) (univ Y) (prog3Q E k n T)) ≤
      (draws Lighter.wideN 0 2865).E (fun w => val (univ Y) [] ((reOf (cutA (E.xa k.rho))).realG (gameRQ E k w n T))) +
      val (univ Y) [] (C.bind fun o => .ofProg (collP o))) ∧
  ∀ w, (gameRQ E k w n T).Budget Re.isH 1 (q + 98 * m + 3) ∧ (gameRQ E k w n T).Budget Re.isD 0 (3 * m)
/-- With fresh values at the points, H is apart from the functionality. -/
def StOut : Prop := ∀ (R : HReg) (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (T : QF R),
  val (univ Y) [] ((reOf (cutA (E.xa k.rho))).stopG (univ Y) (gameRQ E k w n T)) ≤ winO E k w n (flatT T)
def StOutBud : Prop := ∀ (E : Env) (ρ : Rho) (t : List Fq) (n m : Nat) (A : Adv2), Prog.Budget Q2.isMsg A m →
  Prog.Budget CallS.isHash (outer E ρ t n A) (96 * m) ∧ Prog.Budget CallS.isSample (outer E ρ t n A) (n / 8)
def StLowQ : Prop := StOutBud → ∀ (R : HReg) (H : AnaL), H.Holds → ∀ (n m : Nat) (T : Env → QF R), (∀ E, (T E).Budget Q2.isMsg 0 m) →
  let x := envLaw.E fun E => fkey.E fun k => if k.pass then (draws Lighter.wideN 0 2865).E fun w => winO E k w n (flatT (T E)) else 0
  H.δ n (96 * m) ≤ x → (x - H.δ n (96 * m)) ^ (H.b + 1) ≤ H.C n * succKLq (koQ H n T) ^ H.b
def StAsksQ : Prop := ∀ (R : HReg) (H : AnaL) (n q m : Nat) (T : Env → QF R), (∀ E, Bud (T E) q m) →
  ∀ sb M, (koQ H n T sb M).Budget isH 1 (q + 2 * m + 2)
def StHardQ : Prop := ∀ (R : HReg) (B : QForger R), succKLq B ≤ hardQ B

end E2E.QM
