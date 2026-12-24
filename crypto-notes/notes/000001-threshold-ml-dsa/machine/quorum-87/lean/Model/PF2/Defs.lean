import Model.PG.Seed
import Model.Fun2
import Model.PK.StmOf
import Model.LF.Cut
import Model.Lighter.StDef
import Model.PF2.Pool
import Model.PF2.Gen
/-! The games between the functionality with late coins and the generic theorem. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.U
open Sig.Assemble (toq)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Sg := Bytes × Bytes
/-- The end of each game: the message is new and the signature verifies. -/
noncomputable def finish (E : Env) (k : FKey) (kr : KSt) (o : Sg) (msgs : List Bytes) : Prog Bytes Y Bool :=
  match kr.e with
  | some e => if o.1 ∈ msgs then .ret false else verifyProg E (k.key E e) o.1 o.2
  | none => .ret false
noncomputable def gameH (E : Env) (k : FKey) (n : Nat) (A : AdvH) : Prog Bytes Y Bool :=
  (A.via (funH E k n) {}).bind fun r => finish E k r.2.kr r.1 r.2.msgs
def SampleOk (n f K : Nat) (kr : KSt) (H : List Id) (Ks : List Nat) : Prop :=
  1 ≤ f ∧ f ≤ 63 ∧ K = 32 ∧ kr.e.isSome ∧ H.Nodup ∧ 2 ≤ H.length ∧ (Ks.map (· / 4)).sum + K / 4 ≤ n
/-- The tests of a launch in batch b of size K, on the batches, items and kits of earlier phases and on reclaimed items. -/
def PsiOk (K b : Nat) (I ts : List Nat) (phs : List (Nat × List Nat × List Nat)) (ret : List (Nat × Nat)) : Prop :=
  Shape I ∧ phNo I < nPh ∧ (∀ a ∈ nonces I, a < K) ∧ ts.length = (nonces I).length ∧ ts.Nodup ∧ (∀ t ∈ ts, t < nKit K) ∧
    (∀ φ ∈ phs, φ.1 = b → (∀ c ∈ I, c ∉ φ.2.1) ∧ ∀ t ∈ ts, t ∉ φ.2.2) ∧ ∀ c ∈ I.dropLast, 32 ≤ c → (b, c) ∈ ret
def unifP : Dist Nat := unifNat 16291530649
def key10 : Dist (List FP) := (draws unifP 0 10).map fun x => tab 10 fun e => (x e : FP)
def xorY (t : Bytes) (ys : List Y) : Bytes := List.zipWith (· ^^^ ·) t (ys.flatMap bytesOf)
/-- The challenge with ν = 0. -/
noncomputable def firstChalIx (bs : List FP) : Option Nat := (List.range 6).find? fun g => decide (1 + nuOf bs g = 0)
def kit0 : KitDraw := ⟨0, fun _ => 0, fun _ => 0⟩
/-- The kits ts take the values er. -/
noncomputable def setKit (old : Nat → KitDraw) (ts : List Nat) (er : List KitDraw) (t : Nat) : KitDraw :=
  if t ∈ ts then er.getD (ts.idxOf t) kit0 else old t

noncomputable def wsOf (E : Env) (k : FKey) (B : HBat) : List Fq := (List.range B.K).flatMap fun a => tab 2048 (B.w E k a)

/-! ### The game over a pool of late coins. -/
abbrev Ix2 := Nat × Nat
def pool (n : Nat) : Pool Ix2 (List FP) Bytes where
  ix := (List.range n).flatMap fun b => (List.range 32).map (b, ·)
  law := key10
  k0 := []
  len _ := 3
  pts _ x := tab 3 (gPt x)
abbrev PP (α : Type) := Prog (Bytes ⊕ PQ Ix2 (List FP)) (Y ⊕ PA (List FP) Y) α
def liftP {α : Type} : Prog Bytes Y α → PP α
  | .ret x => .ret x
  | .ask x k => .ask (.inl x) fun a => match a with | .inl y => liftP (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftP (k b)
def openP {α : Type} (i : Ix2) (k : List FP → List Y → PP α) : PP α :=
  .ask (.inr (.opn i)) fun a => match a with | .inr (.key x l) => k x l | _ => Prog.fail
/-- v, the bit and the response of a challenge. -/
abbrev Row := FP × FP × (Nat → Fq)
structure P3 where
  b : Nat
  I : List Nat
  ts : List Nat
  rows : Option (List Row)
/-- The response of challenge g, and that of the challenge that opens. -/
def zAt (r : List Row) (g : Nat) : Nat → Fq := ((r[g]?).map (·.2.2)).getD fun _ => 0
noncomputable def zOpen (r : List Row) : List Fq := match firstChalIx (r.map (·.2.1)) with | some g => tab 1792 (zAt r g) | none => []
/-- The pair for each place on its late shift. -/
noncomputable def picks (E : Env) (A : Mat) (μ : Y) : List ((Nat → Fq) × Y) → Prog Bytes Y (List (Option (Sig.NP Int × Sig.NP Int)))
  | [] => .ret []
  | x :: l => (askAll (pickPts A μ (wShift A x.1 x.2))).bind fun ys => (picks E A μ l).map (selOf E (pickPts A μ (wShift A x.1 x.2)) ys :: ·)
/-- The rows of the challenges, for the kits er and the challenges cs. -/
noncomputable def rowsOf (k : FKey) (B : HBat) (I ts : List Nat) (er : List KitDraw) (cs : List (Sig.NP Int)) : List Row :=
  let B' : HBat := { B with d := { B.d with nonceKit := setKit B.d.nonceKit ts er } }
  (withKits I ts cs).map fun x => (B'.v k x.1 x.2.1 x.2.2, B'.bit k x.1 x.2.1 x.2.2, B.z k x.1 x.2.2)
structure St3 (β : Type) where
  bats : List β := []
  phs : List P3 := []
  ret : List (Nat × Nat) := []
noncomputable def St3.at {β : Type} (s : St3 β) (b : Nat) (I : List Nat) : Option (β × P3 × Nat) :=
  (s.bats[b]?).bind fun B => (s.phs.zipIdx.find? fun x => x.1.b = b ∧ x.1.I = I).map fun x => (B, x)
/-- The calls chalIx and key read the rows only. -/
noncomputable def St3.chalIx {β : Type} (s : St3 β) (b : Nat) (I : List Nat) : Option A2 :=
  ((s.at b I).bind (·.2.1.rows)).map fun r => .terms (r.map Prod.fst) (firstChalIx (r.map (·.2.1))) (zOpen r)
noncomputable def St3.key {β : Type} (s : St3 β) (b : Nat) (I : List Nat) (g : Nat) : Option (St3 β) :=
  ((s.at b I).bind (·.2.1.rows)).bind fun r =>
    if firstChalIx (r.map (·.2.1)) = some g then some { s with ret := (back I g).map (b, ·) ++ s.ret } else none
abbrev S3 := St3 HBat × KSt × List Bytes
noncomputable def fun3 (E : Env) (k : FKey) (n : Nat) (s : S3) : Q2 → PP (A2 × S3)
  | .hash x => (liftP (askH x)).map fun y => (.y y, s)
  | .kg q => .coin (k.kr E s.2.1 q) fun r => .ret (.kg r.1, (s.1, r.2, s.2.2))
  | .sample f K H xk => if ¬ SampleOk n f K s.2.1 H (s.1.bats.map (·.K)) then Prog.fail else
    .coin (batchDraw f K) fun d => let B : HBat := ⟨f, K, H, xk, d, fun _ => 0⟩
      .ret (.drawn d.sh (wsOf E k B), ({ s.1 with bats := s.1.bats ++ [B] }, s.2))
  | .psi b I M kn ts => match s.1.bats[b]?, s.2.1.e with
    | some B, some sh => if ¬ PsiOk B.K b I ts (s.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.1.ret then Prog.fail else
      openP (b, phNo I) fun ψ ds => .coin (iid kitDraw ts.length) fun er =>
      (liftP ((muProg (k.key E sh) M).bind fun μ => picks E (E.xa k.rho) μ (((nonces I).map fun a m => B.w E k a m + kn a m).zip ds))).map fun o =>
        let rows := (o.mapM id).map fun cs => rowsOf k B I ts er (flatP cs)
        (.p ψ, ({ s.1 with phs := s.1.phs ++ [{ b := b, I := I, ts := ts, rows := rows }] }, s.2.1, M :: s.2.2))
    | _, _ => Prog.fail
  | .chalIx b I => match s.1.chalIx b I with | some a => .ret (a, s) | none => Prog.fail
  | .key b I g => match s.1.key b I g with | some t => .ret (.bit true, (t, s.2)) | none => Prog.fail
noncomputable def prog3 (E : Env) (k : FKey) (n : Nat) (A : Adv2) : PP Bool :=
  (A.via (fun3 E k n) ({}, {}, [])).bind fun r => liftP (finish E k r.2.2.1 r.1 r.2.2.2)

/-! ### The adversary against the functionality with phases. -/
abbrev FS (α : Type) := Prog Lighter.CallS Lighter.AnsS α
def upH {α : Type} : Prog Bytes Y α → FS α
  | .ret x => .ret x
  | .ask x k => .ask (.base (.hash x)) fun a => match a with | .base (.y y) => upH (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => upH (k b)
/-- The rows of Tie as bytes. -/
def encV (V : List (List Int)) (l n : Nat) : Fin 256 := Fin.ofNat 256 ((V.getD l []).getD n 0 + 8).toNat
def shiftOf (A : Mat) (e : Nat → Fq) : List Fq := tab 2048 fun n => (abar A (polyQ e 0) (n / 256)).coeff (n % 256)
/-- Size, honest signers, and the hidden parts of the commitments. -/
structure WB where
  K : Nat
  H : List Id
  ws : List Fq
/-- Rows from the scalars and the output: the bit is 1 at the challenge that is answered. -/
def rowsW (v : List (Nat × Nat)) (o : Option (Nat × Bool × Lighter.Vq)) : List Row :=
  v.zipIdx.flatMap fun x => [false, true].map fun s => (nat (if s then x.1.2 else x.1.1),
    match o with
    | some (j, s', z) => if j = x.2 ∧ s' = s then (1, fun m => (z (m / 256)).coeff (m % 256)) else (0, fun _ => 0)
    | none => (0, fun _ => 0))
/-- Test and Release of phase p. -/
def tryPhase (p : Nat) : FS (Option (List Row)) :=
  .ask (.test p) fun a => match a with
    | .scalars v => .ask (.release p) fun a => match a with | .out o => .ret (some (rowsW v o)) | _ => Prog.fail
    | _ => .ret none
/-- Written points and the calls of key generation (w is a mark only). -/
abbrev SW := St3 WB × Table Bytes Y × Unit × KSt
/-- A is the matrix of ρ, and t = Ā s. -/
noncomputable def funW (A : Mat) (ρ : Rho) (t : List Fq) (n : Nat) (s : SW) : Q2 → FS (A2 × SW)
  | .hash x => match look s.2.1 x with
    | some y => .ret (.y y, s)
    | none => (upH (askH x)).map fun y => (.y y, s)
  | .kg .first => if s.2.2.2.w.isSome then Prog.fail else .ask (.base .key) fun a => match a with
    | .base (.key sd _ m) => .ret (.kg (.masked m sd), (s.1, s.2.1, s.2.2.1, { s.2.2.2 with w := some fun _ => 0 }))
    | _ => Prog.fail
  | .kg (.shift e) => if s.2.2.2.w.isSome ∧ s.2.2.2.e.isNone then .ret (.kg (.t t), (s.1, s.2.1, s.2.2.1, { s.2.2.2 with e := some e }))
    else Prog.fail
  | .kg (.tie V) => if s.2.2.2.w.isNone ∨ s.2.2.2.tied ∨ ¬ TieOk (.tie V) then Prog.fail else
    .ask (.base (.convert (encV V))) fun a => match a with
      | .base (.ints y) => .ret (.kg (.ints y), (s.1, s.2.1, s.2.2.1, { s.2.2.2 with tied := true }))
      | _ => Prog.fail
  | .sample f K H xk => if ¬ SampleOk n f K s.2.2.2 H (s.1.bats.map (·.K)) then Prog.fail else
    .coin (draws unifP 0 3840) fun sh => .ask (.base (.sample 0 f (fun a m => (xk (3840 * a + m)).val) fun _ => false)) fun a => match a with
      | .ws w => let ws := (List.range 32).flatMap fun a => tab 2048 fun m => (w a (m / 256)).coeff (m % 256)
        .ret (.drawn sh ws, ({ s.1 with bats := s.1.bats ++ [⟨K, H, ws⟩] }, s.2))
      | _ => Prog.fail
  | .psi b I M kn ts => match s.1.bats[b]?, s.2.2.2.e with
    | some B, some e => if ¬ PsiOk B.K b I ts (s.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.1.ret then Prog.fail else
      (upH (muProg ⟨ρ, moveT A t e⟩ M)).bind fun μ => .ask (.phase μ ((nonces I).map fun a => (b, a, vq (kn a)))) fun a => match a with
        | .offsets ds => (tryPhase s.1.phs.length).bind fun rows => .coin (iid (unifT Y) (3 - ds.length)) fun ds' => .coin key10 fun ψ =>
          .ret (.p ψ, ({ s.1 with phs := s.1.phs ++ [{ b := b, I := I, ts := ts, rows := rows }] }, (tab 3 (gPt ψ)).zip (ds ++ ds') ++ s.2.1, s.2.2))
        | _ => Prog.fail
    | _, _ => Prog.fail
  | .chalIx b I => match s.1.chalIx b I with | some a => .ret (a, s) | none => Prog.fail
  | .key b I g => match s.1.key b I g with | some t => .ret (.bit true, (t, s.2)) | none => Prog.fail
/-- The solution that a signature gives, with the shift of t. -/
noncomputable def finW (E : Env) (ρ : Rho) (t : List Fq) (kr : KSt) (o : Sg) : FS Lighter.Sol :=
  match kr.e with
  | some e => let k : Key := ⟨ρ, moveT (E.xa ρ) t e⟩
    (match sigW1 E k o.2 with
    | some w1 => (upH (muProg k o.1)).map fun μ => let x := solOf E k o.2 w1 μ
        ⟨μ, fun n => (w1 (n / 256) (n % 256)).toNat, x.z, x.e, vq ((shiftOf (E.xa ρ) e).getD · 0)⟩
    | none => Prog.fail)
  | none => Prog.fail
def sW0 : SW := ({}, [], (), {})
/-- **The adversary against the functionality with phases.** -/
noncomputable def advW (E : Env) (ρ : Rho) (t : List Fq) (n : Nat) (A : Adv2) : FS Lighter.Sol :=
  (A.via (funW (E.xa ρ) ρ t n) sW0).bind fun r => finW E ρ t r.2.2.2.2 r.1

/-! ### The solver. -/
abbrev FB2 (α : Type) := Prog (Bytes ⊕ List Fq) (Y ⊕ List Fq) α
def liftB {α : Type} : Prog Bytes Y α → FB2 α
  | .ret x => .ret x
  | .ask x k => .ask (.inl x) fun a => match a with | .inl y => liftB (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftB (k b)
abbrev SL := Lighter.PS Lighter.Got Lighter.Ph × Lighter.Flat Lighter.Rec
/-- A program against the functionality with phases, served from records that need t only. -/
noncomputable def served {α : Type} (H : AnaL) (E : Env) (A : Mat) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (t : List Fq) (s : SL)
    (T : FS α) : Prog Bytes Y (α × SL) :=
  ((T.via (KL.serveS E.sib (cutA A) (.key sd (fun _ => 0) m) y) s.1).via
    (KL.serve E.sib (cutA A) sd (fun _ => 0) (KL.simLaws E.sib (cutA A) H.ana.toSims (vq (t.getD · 0)))) s.2).map fun r => (r.1.1, r.1.2, r.2)
/-- t is asked for at the shift. -/
noncomputable def funB (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (n : Nat) (s : Option (List Fq) × SW × SL)
    (q : Q2) : FB2 (A2 × Option (List Fq) × SW × SL) :=
  let go := fun (ot : Option (List Fq)) => (liftB (served H E (E.xa ρ) sd m y (ot.getD []) s.2.2 (funW (E.xa ρ) ρ (ot.getD []) n s.2.1 q))).map
    fun r => (r.1.1, ot, r.1.2, r.2)
  match s.1, q with
  | none, .kg (.shift e) => .ask (.inr (shiftOf (E.xa ρ) e)) fun a => match a with | .inr t => go (some t) | _ => Prog.fail
  | ot, _ => go ot
def toSol (x : Lighter.Sol) : Sol := ⟨bytesOf x.μ, fun i j => if j < 256 ∧ i < 8 then x.w1 (256 * i + j) else 0, x.z, x.r⟩
/-- **The forger**: it plants A, draws sd and the answers of key generation, and serves the adversary. -/
noncomputable def _root_.E2E.ko2 (H : AnaL) (n : Nat) (A : Env → Adv2) : Forger := fun sb M =>
  .coin xaLaw fun xa => .coin (draws unifP 0 12) fun sd =>
    let ρ := FKey.rho ⟨fun _ => 0, sd⟩; let E := Env.plant ⟨xa, sb⟩ ρ M
    .coin H.ana.simW fun m => .coin (unifT Y) fun y =>
      ((A E).via (funB H E ρ sd m y n) (none, sW0, .init, ⟨[], [], 1, 0, fun _ => .done⟩)).bind fun r =>
        (liftB (served H E (E.xa ρ) sd m y (r.2.1.getD []) r.2.2.2 (finW E ρ (r.2.1.getD []) r.2.2.1.2.2.2 r.1))).map fun x => toSol x.1

/-! ### Statements -/
noncomputable def win (T : Prog Bytes Y Bool) (τ : Table Bytes Y) : Rat := (T.run (lazy (univ Y)) τ).E fun r => ind r.1
def StGood : Prop := ∀ n, (pool n).Good (((n : Rat) + 1) / 2 ^ 325) (1 / 2 ^ 339) (((n : Rat) + 1) ^ 2 / 2 ^ 308)
def StCount : Prop := ∀ E k n A qH qM, Prog.Budget Q2.isHash A qH → Prog.Budget Q2.isMsg A qM →
  Prog.Budget isOracle (prog3 E k n A) (qH + 98 * qM + 3) ∧ Prog.Budget isTest (prog3 E k n A) qM ∧ ∀ ρ t,
  Prog.Budget Lighter.CallS.isHash (advW E ρ t n A) (qH + 2 * qM + 2) ∧ Prog.Budget Lighter.CallS.isSample (advW E ρ t n A) (n / 8)
/-- The key of the analysis, with the wide integers w. -/
def keyC (k : FKey) (w : Nat → Int) : Lighter.Key := ⟨k.s, k.sd, fun _ => 0, w⟩
noncomputable def winF (E : Env) (k : FKey) (n : Nat) (A : Adv2) : Rat :=
  (draws Lighter.wideN 0 3926).E fun w =>
    KL.winS0 E.sib (cutA (E.xa k.rho)) (keyC k w) 769537 (advW E k.rho (tOf (E.xa k.rho) k.s) n A)
def StBlocks : Prop := ∀ E k n A qH qM, Prog.Budget Q2.isHash A qH → Prog.Budget Q2.isMsg A qM →
  win ((pool n).idealGame (univ Y) (prog3 E k n A)) [] ≤ winF E k n A + ((qH : Rat) + 1024 * qM + 4) ^ 2 / 2 ^ 512
/-- From the functionality with phases to the forger. -/
def StLow : Prop := ∀ (H : AnaL), H.Holds → ∀ (n q : Nat) (A : Env → Adv2),
  (∀ E ρ t, Prog.Budget Lighter.CallS.isHash (advW E ρ t n (A E)) q ∧ Prog.Budget Lighter.CallS.isSample (advW E ρ t n (A E)) (n / 8)) →
  let x := envLaw.E fun E => fkey.E fun k => if k.pass then winF E k n (A E) else 0
  H.δ n q ≤ x → (x - H.δ n q) ^ (H.b + 1) ≤ H.C n * succKL (ko2 H n A) ^ H.b

end E2E.PF2
