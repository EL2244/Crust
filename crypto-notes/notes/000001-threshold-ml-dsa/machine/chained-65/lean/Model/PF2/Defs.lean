import Model.PG.Seed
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
noncomputable def game2 (E : Env) (k : FKey) (n : Nat) (A : Adv2) : Prog Bytes Y Bool :=
  (A.via (fun2 E k n) {}).bind fun r => finish E k r.2.kr r.1 r.2.msgs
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

/-! ### The lazy game: late coin and kits are drawn at the launch, masks and late streams at the challenge. -/
structure LPh where
  b : Nat
  I : List Nat
  ts : List Nat
  ψ : Nat → Nat
  er : List KitDraw
  o : Option (List (Sig.NP Int))
  g : Option (ChalIxIn × (Nat → Nat) × (Ix → FP)) := none
structure StL where
  kr : KSt := {}
  bats : List HBat := []
  phs : List LPh := []
  ret : List (Nat × Nat) := []
  msgs : List Bytes := []
/-- The place belongs to phase p. -/
def inPh (p : Nat) (x : Ix) : Prop := x.2.2.2.2.val % 262144 / 8192 = p
/-- The batch with the values that the phase has drawn. -/
noncomputable def LPh.over (φ : LPh) (B : HBat) : HBat :=
  { B with
    d := { B.d with
      nonceKit := setKit B.d.nonceKit φ.ts φ.er
      ex := fun m => if m / 8192 = phNo φ.I then
          (if m % 8192 < 10 then φ.ψ (m % 8192) else match φ.g with
            | some x => if m % 8192 < 7690 then x.2.1 (m % 8192 - 10) else B.d.ex m
            | none => B.d.ex m) else B.d.ex m }
    lt := fun x => match φ.g with | some y => if inPh (phNo φ.I) x then y.2.2 x else B.lt x | none => B.lt x }
def LPh.hph (φ : LPh) : HPh := ⟨φ.b, φ.I, φ.ts, φ.o, φ.g.map (·.1)⟩
noncomputable def StL.at (s : StL) (b : Nat) (I : List Nat) : Option (HBat × LPh × Nat) :=
  (s.bats[b]?).bind fun B => (s.phs.zipIdx.find? fun x => x.1.b = b ∧ x.1.I = I).map fun x => (x.1.over B, x)
noncomputable def termsOf (k : FKey) (B : HBat) (φ : HPh) (g : ChalIxIn) (i : Id) : List FP :=
  if i ∉ B.H then [] else tab (60 * g.m) fun e =>
    g.term i e (B.d.ex (8192 * phNo φ.I + 10 + e)) (nuOf (φ.rows.map fun x => B.bit k x.1 x.2.1 x.2.2) (e % 60 / 10)) +
      padAt B.st .late B.H i (8192 * phNo φ.I + e) + if e / 60 = g.pos i then B.xi (phNo φ.I) i (e % 60) else 0
noncomputable def wsOf (E : Env) (k : FKey) (B : HBat) : List Fq := (List.range B.K).flatMap fun a => tab 1536 (B.w E k a)
noncomputable def funL (E : Env) (k : FKey) (n : Nat) (s : StL) : Q2 → Prog Bytes Y (A2 × StL)
  | .hash x => (askH x).map fun y => (.y y, s)
  | .kg q => .coin (k.kr E s.kr q) fun r => .ret (.kg r.1, { s with kr := r.2 })
  | .sample f K H xk => if ¬ SampleOk n f K s.kr H (s.bats.map (·.K)) then Prog.fail else
    .coin (batchDraw f K) fun d => let B : HBat := ⟨f, K, H, xk, d, fun _ => 0⟩
      .ret (.drawn d.sh (wsOf E k B), { s with bats := s.bats ++ [B] })
  | .psi b I M kn ts => match s.bats[b]?, s.kr.e with
    | some B, some sh => if ¬ PsiOk B.K b I ts (s.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.ret then Prog.fail else
      .coin (draws unifP 0 10) fun x => .coin (iid kitDraw ts.length) fun er => let ψ := tab 10 fun e => (x e : FP)
      (muProg (k.key E sh) M).bind fun μ =>
      (pickSeed E (E.xa k.rho) μ ψ (((nonces I).map fun a m => B.w E k a m + kn a m).zipIdx)).map fun o =>
        (.p ψ, { s with phs := s.phs ++ [{ b := b, I := I, ts := ts, ψ := x, er := er, o := (o.mapM id).map flatP }], msgs := M :: s.msgs })
    | _, _ => Prog.fail
  | .test b I => match s.at b I with
    | some (B, φ, _) => if φ.o = none then Prog.fail else .ret (.p (φ.hph.rows.map fun x => B.v k x.1 x.2.1 x.2.2), s)
    | none => Prog.fail
  | .chalIx b I g => match s.at b I with
    | some (B, φ, u) => if ¬ (φ.o ≠ none ∧ φ.g = none ∧ g.Ok B.H) then Prog.fail else
      .coin (draws unifP 0 7680) fun al => .coin (unifT (Ix → FP)) fun lt => let φ' := { φ with g := some (g, al, lt) }
        .ret (.terms (termsOf k (φ'.over B) φ.hph g), { s with phs := s.phs.set u φ' })
    | none => Prog.fail
  | .encResp b I i j => match s.at b I with
    | some (B, φ, _) => (match φ.g, φ.hph.rows[j]? with
      | some g, some x => if i ∉ B.H then Prog.fail else
        (encRespProg (B.keyAt g.1 (phNo I) i j) (tab 1280 fun m => (g.1.zv i j).getD m 0 + B.z k x.1 x.2.2 m * g.1.elq i)).map
          fun c => (.bytes c, s)
      | _, _ => Prog.fail)
    | none => Prog.fail
  | .key b I i j x => match s.at b I with
    | some (B, φ, _) => (match φ.g with
      | some g => if ¬ (i ∈ B.H ∧ j < φ.hph.rows.length) then Prog.fail else
        if x = B.keyAt g.1 (phNo I) i j then .ret (.bit true, { s with ret := (back I j).map (b, ·) ++ s.ret }) else .ret (.bit false, s)
      | none => Prog.fail)
    | none => Prog.fail
noncomputable def gameL (E : Env) (k : FKey) (n : Nat) (A : Adv2) : Prog Bytes Y Bool :=
  (A.via (funL E k n) {}).bind fun r => finish E k r.2.kr r.1 r.2.msgs

/-! ### The game over a pool of keys. -/
abbrev Ix2 := Nat × Nat × Option (Id × Nat)
def pool (n : Nat) : Pool Ix2 (List FP) Bytes where
  ix := (List.range n).flatMap fun b => (List.range 32).flatMap fun p =>
    (b, p, none) :: (List.finRange 256).flatMap fun i => (List.range 6).map fun j => (b, p, some (i, j))
  law := key10
  k0 := []
  len i := if i.2.2 = none then 3 else 61
  pts i x := if i.2.2 = none then tab 3 (gPt x) else tab 61 (encRespPt x)
abbrev PP (α : Type) := Prog (Bytes ⊕ PQ Ix2 (List FP)) (Y ⊕ PA (List FP) Y) α
def liftP {α : Type} : Prog Bytes Y α → PP α
  | .ret x => .ret x
  | .ask x k => .ask (.inl x) fun a => match a with | .inl y => liftP (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftP (k b)
def openP {α : Type} (i : Ix2) (k : List FP → List Y → PP α) : PP α :=
  .ask (.inr (.opn i)) fun a => match a with | .inr (.key x l) => k x l | _ => Prog.fail
def openAll (b p j : Nat) : List Id → PP (List (Id × List FP × List Y))
  | [] => .ret []
  | i :: l => openP (b, p, some (i, j)) fun x v => (openAll b p j l).map ((i, x, v) :: ·)
/-- v, the bit and the response of a challenge. -/
abbrev Row := FP × FP × (Nat → Fq)
structure Gt where
  g : ChalIxIn
  js : Option Nat
  /-- keys and values of H at the challenge that opens -/
  ks : List (Id × List FP × List Y)
noncomputable def Gt.at (x : Gt) (i : Id) : List FP × List Y := ((x.ks.find? (·.1 = i)).map (·.2)).getD ([], [])
structure P3 where
  b : Nat
  I : List Nat
  ts : List Nat
  rows : Option (List Row)
  g : Option Gt := none
/-- Terms that are uniform but for their sums at the challenge js: the key less its known part in the row of an honest place, else 0. -/
noncomputable def idealTerms (H : List Id) (x : Gt) : Dist (Id → List FP) :=
  (unifT (Id → Fin 7680 → FP)).map fun u i => if i ∉ H then [] else tab (60 * x.g.m) fun e =>
    if i = H.headD 0 ∧ x.js = some (e % 60 / 10) then
      (match H.find? fun l => x.g.pos l = e / 60 with | some l => (x.at l).1.getD (e % 10) 0 - x.g.xv l (e % 60) | none => 0) -
        MM.lsum H.tail fun l => ofFin (u l) 0 e
    else ofFin (u i) 0 e
noncomputable def plain (g : ChalIxIn) (i : Id) (j : Nat) (z : Nat → Fq) : Bytes := encRespText (tab 1280 fun m => (g.zv i j).getD m 0 + z m * g.elq i)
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
abbrev S3 := St3 HBat × KSt × List Bytes
noncomputable def fun3 (E : Env) (k : FKey) (n : Nat) (s : S3) : Q2 → PP (A2 × S3)
  | .hash x => (liftP (askH x)).map fun y => (.y y, s)
  | .kg q => .coin (k.kr E s.2.1 q) fun r => .ret (.kg r.1, (s.1, r.2, s.2.2))
  | .sample f K H xk => if ¬ SampleOk n f K s.2.1 H (s.1.bats.map (·.K)) then Prog.fail else
    .coin (batchDraw f K) fun d => let B : HBat := ⟨f, K, H, xk, d, fun _ => 0⟩
      .ret (.drawn d.sh (wsOf E k B), ({ s.1 with bats := s.1.bats ++ [B] }, s.2))
  | .psi b I M kn ts => match s.1.bats[b]?, s.2.1.e with
    | some B, some sh => if ¬ PsiOk B.K b I ts (s.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.1.ret then Prog.fail else
      openP (b, phNo I, none) fun ψ ds => .coin (iid kitDraw ts.length) fun er =>
      (liftP ((muProg (k.key E sh) M).bind fun μ => picks E (E.xa k.rho) μ (((nonces I).map fun a m => B.w E k a m + kn a m).zip ds))).map fun o =>
        let rows := (o.mapM id).map fun cs => rowsOf k B I ts er (flatP cs)
        (.p ψ, ({ s.1 with phs := s.1.phs ++ [{ b := b, I := I, ts := ts, rows := rows }] }, s.2.1, M :: s.2.2))
    | _, _ => Prog.fail
  | .test b I => match s.1.at b I with
    | some (_, φ, _) => (match φ.rows with | some r => .ret (.p (r.map (·.1)), s) | none => Prog.fail)
    | none => Prog.fail
  | .chalIx b I g => match s.1.at b I with
    | some (B, φ, u) => (match φ.rows with
      | some r => if ¬ (φ.g = none ∧ g.Ok B.H) then Prog.fail else
        let js := firstChalIx (r.map (·.2.1))
        (match js with | some j => openAll b (phNo I) j B.H | none => .ret []).bind fun ks =>
        .coin (idealTerms B.H ⟨g, js, ks⟩) fun h => .ret (.terms h, ({ s.1 with phs := s.1.phs.set u { φ with g := some ⟨g, js, ks⟩ } }, s.2))
      | none => Prog.fail)
    | none => Prog.fail
  | .encResp b I i j => match s.1.at b I with
    | some (B, φ, _) => (match φ.g, (φ.rows.getD [])[j]? with
      | some x, some r => if i ∉ B.H then Prog.fail else
        if x.js = some j then .ret (.bytes (xorY (plain x.g i j r.2.2) (x.at i).2), s) else
        .ask (.inr (.encResp (b, phNo I, some (i, j)))) fun a => match a with
          | .inr (.vals l) => .ret (.bytes (xorY (plain x.g i j r.2.2) l), s)
          | _ => Prog.fail
      | _, _ => Prog.fail)
    | none => Prog.fail
  | .key b I i j y => match s.1.at b I with
    | some (B, φ, _) => (match φ.g with
      | some x => if ¬ (i ∈ B.H ∧ j < (φ.rows.getD []).length) then Prog.fail else
        let fin := fun (c : Bool) => (.ret (.bit c, (if c then { s.1 with ret := (back I j).map (b, ·) ++ s.1.ret } else s.1, s.2)) : PP _)
        if x.js = some j then fin (decide (y = (x.at i).1)) else
        .ask (.inr (.test (b, phNo I, some (i, j)) y)) fun a => match a with | .inr (.bit c) => fin c | _ => Prog.fail
      | none => Prog.fail)
    | none => Prog.fail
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
def shiftOf (A : Mat) (e : Nat → Fq) : List Fq := tab 1536 fun n => (abar A (polyQ e 0) (n / 256)).coeff (n % 256)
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
/-- Keys with their values for the places l. -/
noncomputable def drawKeys : List Id → Dist (List (Id × List FP × List Y))
  | [] => .pure []
  | i :: l => (iid (unifT Y) 61).bind fun v => key10.bind fun x => (drawKeys l).map ((i, x, v) :: ·)
/-- Written points, the encrypted shares of responses under closed keys, and the calls of key generation (w is a mark only). -/
abbrev SW := St3 WB × Table Bytes Y × Table Ix2 Bytes × KSt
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
    .coin (draws unifP 0 2816) fun sh => .ask (.base (.sample 0 f (fun a m => (xk (2816 * a + m)).val) fun _ => false)) fun a => match a with
      | .ws w => let ws := (List.range 32).flatMap fun a => tab 1536 fun m => (w a (m / 256)).coeff (m % 256)
        .ret (.drawn sh ws, ({ s.1 with bats := s.1.bats ++ [⟨K, H, ws⟩] }, s.2))
      | _ => Prog.fail
  | .psi b I M kn ts => match s.1.bats[b]?, s.2.2.2.e with
    | some B, some e => if ¬ PsiOk B.K b I ts (s.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.1.ret then Prog.fail else
      (upH (muProg ⟨ρ, moveT A t e⟩ M)).bind fun μ => .ask (.phase μ ((nonces I).map fun a => (b, a, vq (kn a)))) fun a => match a with
        | .offsets ds => (tryPhase s.1.phs.length).bind fun rows => .coin (iid (unifT Y) (3 - ds.length)) fun ds' => .coin key10 fun ψ =>
          .ret (.p ψ, ({ s.1 with phs := s.1.phs ++ [{ b := b, I := I, ts := ts, rows := rows }] }, (tab 3 (gPt ψ)).zip (ds ++ ds') ++ s.2.1, s.2.2))
        | _ => Prog.fail
    | _, _ => Prog.fail
  | .test b I => match s.1.at b I with
    | some (_, φ, _) => (match φ.rows with | some r => .ret (.p (r.map (·.1)), s) | none => Prog.fail)
    | none => Prog.fail
  | .chalIx b I g => match s.1.at b I with
    | some (B, φ, u) => (match φ.rows with
      | some r => if ¬ (φ.g = none ∧ g.Ok B.H) then Prog.fail else
        let js := firstChalIx (r.map (·.2.1))
        .coin (drawKeys (if js.isSome then B.H else [])) fun ks => .coin (idealTerms B.H ⟨g, js, ks⟩) fun h =>
          .ret (.terms h, ({ s.1 with phs := s.1.phs.set u { φ with g := some ⟨g, js, ks⟩ } },
            (ks.reverse.flatMap fun x => (tab 61 (encRespPt x.2.1)).zip x.2.2) ++ s.2.1, s.2.2))
      | none => Prog.fail)
    | none => Prog.fail
  | .encResp b I i j => match s.1.at b I with
    | some (B, φ, _) => (match φ.g, (φ.rows.getD [])[j]? with
      | some x, some r => if i ∉ B.H then Prog.fail else
        if x.js = some j then .ret (.bytes (xorY (plain x.g i j r.2.2) (x.at i).2), s) else
        match look s.2.2.1 (b, phNo I, some (i, j)) with
        | some c => .ret (.bytes c, s)
        | none => .coin (iid (unifT Y) 61) fun l => let c := (l.flatMap bytesOf).take 3872
            .ret (.bytes c, (s.1, s.2.1, ((b, phNo I, some (i, j)), c) :: s.2.2.1, s.2.2.2))
      | _, _ => Prog.fail)
    | none => Prog.fail
  | .key b I i j y => match s.1.at b I with
    | some (B, φ, _) => (match φ.g with
      | some x => if ¬ (i ∈ B.H ∧ j < (φ.rows.getD []).length) then Prog.fail else
        if x.js = some j ∧ y = (x.at i).1 then .ret (.bit true, ({ s.1 with ret := (back I j).map (b, ·) ++ s.1.ret }, s.2))
        else .ret (.bit false, s)
      | none => Prog.fail)
    | none => Prog.fail
/-- The solution that a signature gives, with the shift of t. -/
noncomputable def finW (E : Env) (ρ : Rho) (t : List Fq) (kr : KSt) (o : Sg) : FS Lighter.Sol :=
  match kr.e with
  | some e => let k : Key := ⟨ρ, moveT (E.xa ρ) t e⟩
    (match sigW1 E k o.2 with
    | some w1 => (upH (muProg k o.1)).map fun μ => let x := solOf E k o.2 w1 μ
        ⟨μ, fun n => (w1 (n / 256) (n % 256)).toNat, x.z, x.e, vq ((shiftOf (E.xa ρ) e).getD · 0)⟩
    | none => Prog.fail)
  | none => Prog.fail
def sW0 : SW := ({}, [], [], {})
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
def toSol (x : Lighter.Sol) : Sol := ⟨bytesOf x.μ, fun i j => if j < 256 ∧ i < 6 then x.w1 (256 * i + j) else 0, x.z, x.r⟩
/-- **The forger**: it plants A, draws sd and the answers of key generation, and serves the adversary. -/
noncomputable def _root_.E2E.ko2 : KoMap := fun H n A sb M =>
  .coin xaLaw fun xa => .coin (draws unifP 0 12) fun sd =>
    let ρ := FKey.rho ⟨fun _ => 0, sd⟩; let E := Env.plant ⟨xa, sb⟩ ρ M
    .coin H.ana.simW fun m => .coin (unifT Y) fun y =>
      ((A E).via (funB H E ρ sd m y n) (none, sW0, .init, ⟨[], [], 1, 0, fun _ => .done⟩)).bind fun r =>
        (liftB (served H E (E.xa ρ) sd m y (r.2.1.getD []) r.2.2.2 (finW E ρ (r.2.1.getD []) r.2.2.1.2.2.2 r.1))).map fun x => toSol x.1

/-! ### Statements -/
noncomputable def win (T : Prog Bytes Y Bool) (τ : Table Bytes Y) : Rat := (T.run (lazy (univ Y)) τ).E fun r => ind r.1
def StLazy : Prop := ∀ E k n A (O : Bytes → Y), (under O (game2 E k n A)).E ind ≤ (under O (gameL E k n A)).E ind
/-- The law of terms and keys at a challenge. -/
def StChalIx : Prop := ∀ (B : HBat) (g : ChalIxIn) (p : Nat) (bs : List FP) (G : (Id → List FP) → (Id → Nat → List FP) → Rat),
  B.H.Nodup → 2 ≤ B.H.length → g.Ok B.H → p < 32 → bs.length ≤ 6 → (∀ b ∈ bs, b = 0 ∨ b = 1) → ∀ vals : Id → List FP → List Y,
  ((draws unifP 0 7680).E fun al => (unifT (Ix → FP)).E fun lt => let B' : HBat := { B with lt := lt }
    G (fun i => if i ∉ B.H then [] else tab (60 * g.m) fun e => g.term i e (al e) (nuOf bs (e % 60 / 10)) +
        padAt B'.st .late B.H i (8192 * p + e) + if e / 60 = g.pos i then B'.xi p i (e % 60) else 0)
      (fun i j => if i ∈ B.H ∧ j < 6 then B'.keyAt g p i j else [])) =
  (prodF (fun _ => key10) (fun _ => []) (B.H.flatMap fun i => (List.range 6).map (i, ·))).E fun κ =>
    (idealTerms B.H ⟨g, firstChalIx bs, match firstChalIx bs with
      | some j => B.H.map fun i => (i, κ (i, j), vals i (κ (i, j))) | none => []⟩).E fun h => G h fun i j => κ (i, j)
def StPool : Prop := StChalIx → ∀ E k n A (O : Bytes → Y), (under O (gameL E k n A)).E ind ≤ (under O ((pool n).realGame (prog3 E k n A))).E ind
def StGood : Prop := ∀ n, (pool n).Good (((n : Rat) + 1) / 2 ^ 323) (1 / 2 ^ 339) (((n : Rat) + 1) ^ 2 / 2 ^ 307)
def StCount : Prop := ∀ E k n A qH qM, Prog.Budget Q2.isHash A qH → Prog.Budget Q2.isMsg A qM →
  Prog.Budget isOracle (prog3 E k n A) (qH + 98 * qM + 3) ∧ Prog.Budget isTest (prog3 E k n A) qM ∧ ∀ ρ t,
  Prog.Budget Lighter.CallS.isHash (advW E ρ t n A) (qH + 2 * qM + 2) ∧ Prog.Budget Lighter.CallS.isSample (advW E ρ t n A) (n / 8)
/-- The key of the analysis, with the wide integers w. -/
def keyC (k : FKey) (w : Nat → Int) : Lighter.Key := ⟨k.s, k.sd, fun _ => 0, w⟩
noncomputable def winF (E : Env) (k : FKey) (n : Nat) (A : Adv2) : Rat :=
  (draws Lighter.wideN 0 2865).E fun w =>
    KL.winS0 E.sib (cutA (E.xa k.rho)) (keyC k w) 724481 (advW E k.rho (tOf (E.xa k.rho) k.s) n A)
def StBlocks : Prop := ∀ E k n A qH qM, Prog.Budget Q2.isHash A qH → Prog.Budget Q2.isMsg A qM →
  win ((pool n).idealGame (univ Y) (prog3 E k n A)) [] ≤ winF E k n A + ((qH : Rat) + 1024 * qM + 4) ^ 2 / 2 ^ 512
/-- From the functionality with phases to the forger. -/
def StLow : Prop := ∀ (H : AnaL), H.Holds → ∀ (n q : Nat) (A : Env → Adv2),
  (∀ E ρ t, Prog.Budget Lighter.CallS.isHash (advW E ρ t n (A E)) q ∧ Prog.Budget Lighter.CallS.isSample (advW E ρ t n (A E)) (n / 8)) →
  let x := envLaw.E fun E => fkey.E fun k => if k.pass then winF E k n (A E) else 0
  H.δ n q ≤ x → (x - H.δ n q) ^ (H.b + 1) ≤ H.C n * succKL (ko2 H n A) ^ H.b

end E2E.PF2
