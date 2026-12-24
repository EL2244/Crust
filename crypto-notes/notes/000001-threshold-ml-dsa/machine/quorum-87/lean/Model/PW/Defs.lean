import Model.PW.Cells
import Model.PW.PoolT
import Model.PF2.LazyMix
/-! From the functionality of the online phase to the game over the pool of late coins. -/
namespace E2E.PW
open Lean.Grind MM Fields Classical Skel Skel.U PF2
attribute [local instance] Semiring.natCast Ring.intCast

/-- As funH, but kits, uniform values and late streams are drawn when the batch turns ready. -/
noncomputable def funR (E : Env) (k : FKey) (n : Nat) (s : StH) : QH → Prog Bytes Y (AH × StH)
  | .sample f K H xk => if ¬ SampleOk n f K s.kr H (s.bats.map (·.K)) then Prog.fail else .coin (batchDraw f K) fun d =>
      let B : HBat := ⟨f, K, H, xk, d, fun _ => 0⟩; .ret (.drawn d.sh (wsOf E k B), { s with bats := s.bats ++ [B] })
  | .ready b V => match s.bats[b]? with
    | some B => if ¬ (s.vw b = none ∧ V.Ok B) then Prog.fail else .coin baseLaw fun x =>
        .ret (.vec .nil, { s with bats := s.bats.set b (glue B x), vw := upd s.vw b (some V) })
    | none => Prog.fail
  | q => funH E k n s q
noncomputable def gameR (E : Env) (k : FKey) (n : Nat) (A : AdvH) : Prog Bytes Y Bool :=
  (A.via (funR E k n) {}).bind fun r => finish E k r.2.kr r.1 r.2.msgs

/-! ### Rows on a table: T l k holds 60 values of the rows of l toward k, and T l l those of the keys of l. -/
abbrev Tb := Id → Id → Nat → FP
abbrev Ch := List (Sig.NP Int)
noncomputable def tbLaw : Dist Tb := (unifT (Id → Id → Fin 60 → FP)).map fun x l k => ofFin (x l k) 0
structure Acc where
  xi : Nat → FP
  own : Id → Nat → FP
  far : Id → Nat → FP
noncomputable def acc (V : Views) (H : List Id) (T : Tb) (p : Nat) (i : Id) : Acc :=
  ⟨T i i, fun k n => if k ∈ H then T i k n else ownAt (V.a i) p k n, fun l n => if l ∈ H then T l i n else farAt (V.a i) p l n⟩
def curveA (G : PartySlot) (c : Acc) (d n : Nat) (k : Id) : FP := through (G.peers.take d) (c.xi n) (c.own · n) (ptP k)
def restsA (G : PartySlot) (c : Acc) (d n : Nat) : List FP :=
  (G.peers.drop d).flatMap fun k => tab 10 fun e => curveA G c d (n + e) k - c.own k (n + e)
def partA (G : PartySlot) (c : Acc) (j : Nat) (x : FP) : List FP :=
  x :: (G.peers.flatMap fun l => tab 10 fun e => c.far l (20 * j + e) * x + c.far l (20 * j + 10 + e)) ++
    (tab 10 fun e => curveA G c G.f (20 * j + e) G.i * x + curveA G c (2 * G.f) (20 * j + 10 + e) G.i) ++
    restsA G c G.f (20 * j) ++ restsA G c (2 * G.f) (20 * j + 10)
def termA (c : Acc) (j : Nat) (k : Id) (x : FP) : List FP := tab 10 fun e => c.own k (20 * j + e) * x + c.own k (20 * j + 10 + e)
/-- The eight strings under keys: encrypted shares of responses 0 to 5 and parts 1, 2. String u has the key K_pos(sgn), and its points stand at off. -/
def pos (u : Nat) : Nat := if u < 6 then u / 2 else u - 6
def sgn (u : Nat) : FP := if u < 6 then (if u % 2 = 0 then 1 else -1) else 0
def keyX (xi : Nat → FP) (u : Nat) : List FP :=
  tab 10 fun e => sgn u * xi (20 * pos u + e) + MM.lsum (List.range (pos u + 1)) fun w => xi (20 * w + 10 + e)
def usePts (u : Nat) (x : List FP) : List Bytes := if u < 6 then tab 85 (encRespPt u x) else tab 268 (partPt (u - 5) x)
def slice {α : Type} (u : Nat) (l : List α) : List α := if u < 6 then (l.drop (85 * u)).take 85 else (l.drop (510 + 268 * (u - 6))).take 268
/-- The hidden value number s = 3 j + c is for place j with b_j = cOf s. Place j reads sOf, and key u holds cf times that value. -/
def cOf (s : Nat) : FP := if s % 3 = 0 then 0 else if s % 3 = 1 then 1 else -1
def sOf (js : Option Nat) (j : Nat) : Nat := match js with
  | some g => if g / 2 ≤ j then 3 * (g / 2) + 1 + g % 2 else 3 * j
  | none => 3 * j
def cf (s u : Nat) : FP := (if pos u = s / 3 then sgn u else 0) - cOf s
def moved (x d : List FP) (c : FP) : List FP := tab 10 fun e => x.getD e 0 + c * d.getD e 0
def solved (y x : List FP) (c : FP) : List FP := tab 10 fun e => (y.getD e 0 - x.getD e 0) / c
noncomputable def rowPool (n : Nat) : TPool (Nat × Nat) (Id × Nat) Tb (List FP) Bytes where
  ix := (List.range (n / 8)).flatMap fun b => (List.range 32).map (b, ·)
  sx := (List.finRange 256).flatMap fun l => (List.range 9).map (l, ·)
  tl := tbLaw
  c0 _ _ _ := 0
  law := key10
  k0 := []
  len := 1046
  pts T x d := (List.range 8).flatMap fun u => usePts u (moved (keyX (T x.1 x.1) u) d (if cf x.2 u = 0 then 1 else cf x.2 u))

/-- A phase after its test: challenges, opened values, the challenge that opens, the b_j, the responses, and the table. -/
structure Dat where
  cs : Ch
  v : List FP
  js : Option Nat
  bf : Nat → FP
  zf : Nat → Nat → Fq
  T : Tb
noncomputable def datOf (cs : Ch) (r : List Row) (T : Tb) : Dat :=
  ⟨cs, r.map Prod.fst, firstChalIx (r.map (·.2.1)), bOf (r.map (·.2.1)), zAt r, T⟩
def pubDat (cs : Ch) (v : List FP) (js : Option Nat) (z : List Fq) (T : Tb) : Dat := ⟨cs, v, js, fun j => cOf (sOf js j), fun _ m => z.getD m 0, T⟩
noncomputable def shownOf (cs : Ch) (r : List Row) (T : Tb) : Dat := pubDat cs (r.map Prod.fst) (firstChalIx (r.map (·.2.1))) (zOpen r) T
def tsOf (I : List Nat) : List Nat := tab (nonces I).length (3 * phNo I + ·)
section
variable (E : Env) (B : HBat) (V : Views) (I : List Nat) (y : Dat) (i : Id)
noncomputable def psiAns (M : Bytes) (ψ : List FP) : AH := .vec ((form E (V.a i) (V.kv i) (.psi I M)).plus ⟨ψ, []⟩ V.C i)
noncomputable def vAns : AH :=
  .vec ((form E (V.a i) (V.kv i) (.v (tab 3840 fun n => (B.d.sh n : FP)) I (V.rows I y.cs))).plus ⟨y.v, []⟩ V.C i)
/-- The share of b_j, part j, and the text of string u. -/
noncomputable def xOf (j : Nat) : FP :=
  bOf ((((V.rows I y.cs).map (·.2.1)).zip y.v).map (bShare (V.a i))) j + y.bf j * ell ptP V.C (ptP i)
noncomputable def partY (j : Nat) : List FP := partA (V.partySlot B i) (acc V B.H y.T (phNo I) i) j (xOf V I y i j)
noncomputable def text (u : Nat) : Bytes :=
  if u < 6 then encRespText (tab 1792 fun m =>
    (zShare (V.a i) (V.kv i) ((nonces I).getD (u / 2) 0) (y.cs.getD u 0)).getD m 0 + y.zf u m * ell ptQ V.C (ptQ i))
  else List.replicate 64 0 ++ packP (partY B V I y i (u - 5))
/-- The table with the hidden values d at the places up to that of the challenge that opens. -/
noncomputable def shiftT (d : Id × Nat → List FP) : Tb := fun l k n =>
  let j := n / 20; let s := sOf y.js j
  y.T l k n + if s / 3 = j ∧ n < 60 then (if n % 20 < 10 then 1 else - if l = k then y.bf j else xOf V I y k j) *
    (if l = k then 1 else ell ptP V.C (ptP k)) * (d (l, s)).getD (n % 10) 0 else 0
end
def keyAns (ok : Bool) : AH := .vec (if ok then ⟨[1], []⟩ else .nil)
def _root_.E2E.Job.codes : Job → List Nat
  | .psi I _ | .test I _ | .row I | .part I _ | .encResp I _ | .key I .. | .chk I .. => I
/-- The jobs after the test, with their ranges. -/
def _root_.E2E.Job.Late : Job → Prop
  | .row _ => True
  | .part I j => 0 < j ∧ j < (nonces I).length
  | .encResp I g | .key I g _ => g < 2 * (nonces I).length
  | .chk I j _ => j < (nonces I).length
  | _ => False
/-- The answer on the true table, with the challenge whose key was shown. -/
noncomputable def ans0 (O : Bytes → Y) (B : HBat) (V : Views) (y : Dat) (i : Id) (w : Job) : AH × Option Nat :=
  let str := fun u => (AH.bytes (xorY (text B V w.codes y i u) ((usePts u (keyX (y.T i i) u)).map O)), none)
  match w with
  | .part _ j => str (j + 5)
  | .encResp _ g => str g
  | .key _ g x => if x = keyX (y.T i i) g then (keyAns true, some g) else (keyAns false, none)
  | .chk I j ys => (.vec ⟨(V.partySlot B i).peers.zipIdx.map fun x =>
      if (slot11 ys x.2).tail = termA (acc V B.H y.T (phNo I) i) j x.1 ((slot11 ys x.2).headD 0) then 0 else 1, []⟩, none)
  | w => (.vec ⟨partY B V w.codes y i 0, []⟩, none)

/-! ### The answers on a table without the hidden values, over their pool. -/
abbrev TP (α : Type) := Prog (Bytes ⊕ TQ (Nat × Nat) (Id × Nat) (List FP)) (Y ⊕ TA Tb Y) α
def liftT {α : Type} : Prog Bytes Y α → TP α
  | .ret x => .ret x
  | .ask x k => .ask (.inl x) fun a => match a with | .inl y => liftT (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftT (k b)
/-- y = x + c d for the hidden value d at (j, s). -/
noncomputable def tryT (j : Nat × Nat) (s : Id × Nat) (y x : List FP) (c : FP) : TP Bool :=
  if c = 0 then .ret (decide (y = x)) else if y.length ≠ 10 then .ret false else
    .ask (.inr (.test j s (solved y x c))) fun a => match a with | .inr (.bit b) => .ret b | _ => Prog.fail
def eachT {α β : Type} (f : α → TP β) : List α → TP (List β)
  | [] => .ret []
  | a :: l => (f a).bind fun b => (eachT f l).map (b :: ·)
noncomputable def serveY (B : HBat) (V : Views) (b : Nat) (y : Dat) (i : Id) (w : Job) : TP (AH × Option Nat) :=
  let p := (b, phNo w.codes)
  let str := fun u => let s := sOf y.js (pos u); let t := text B V w.codes y i u
    (if cf s u = 0 then (liftT (askAll (usePts u (keyX (y.T i i) u)))).map fun l => (.bytes (xorY t l), none)
    else .ask (.inr (.encResp p (i, s))) fun a => match a with
      | .inr (.vals l) => .ret (.bytes (xorY t (slice u l)), none)
      | _ => Prog.fail : TP (AH × Option Nat))
  match w with
  | .part _ j => str (j + 5)
  | .encResp _ g => str g
  | .key _ g x => let s := sOf y.js (pos g)
    (tryT p (i, s) x (keyX (y.T i i) g) (cf s g)).map fun ok => (keyAns ok, if ok then some g else none)
  | .chk I j ys => if 128 < V.W.length then Prog.fail else
    (eachT (fun x : Id × Nat => let z := slot11 ys x.2; let s := sOf y.js j
      tryT p (i, s) z.tail (termA (acc V B.H y.T (phNo I) i) j x.1 (z.headD 0))
        (if x.1 ∈ B.H ∧ s / 3 = j then ell ptP V.C (ptP x.1) * (z.headD 0 - xOf V I y x.1 j) else 0)) (V.partySlot B i).peers.zipIdx).map fun l =>
      (.vec ⟨l.map fun ok => if ok then 0 else 1, []⟩, none)
  | w => .ret (.vec ⟨partY B V w.codes y i 0, []⟩, none)

/-! ### The dealers. -/
abbrev Er := List KitDraw
noncomputable def keyTab : Dist (Nat → List FP) := prodF (fun _ => key10) (fun _ => []) (List.range 32)
/-- Each phase number has two cells: the first gives three kits, the second a table. -/
structure Cell where
  er : Er
  T : Tb
noncomputable def cellLaw : Dist Cell := (iid kitDraw 3).bind fun er => tbLaw.map fun T => ⟨er, T⟩
def cell0 : Cell := ⟨[], fun _ _ _ => 0⟩
def cellIx : List (Nat × Nat) := (List.range 32).flatMap fun p => (List.range 2).map (p, ·)
structure PD where
  b : Nat
  I : List Nat
  M : Bytes
  er : Er
  y : Option Dat := none
structure SD where
  kr : KSt := {}
  bats : List HBat := []
  rd : Nat → Option (Views × (Nat → List FP)) := fun _ => none
  phs : List PD := []
  ret : List (Nat × Nat) := []
  msgs : List Bytes := []
noncomputable def SD.at (s : SD) (b : Nat) (I : List Nat) : Option (PD × Nat) := s.phs.zipIdx.find? fun x => x.1.b = b ∧ x.1.I = I
def SD.back (s : SD) (b : Nat) (I : List Nat) : Option Nat → SD
  | some g => { s with ret := (E2E.back I g).map (b, ·) ++ s.ret }
  | none => s
def NewOk (b : Nat) (V : Views) (I : List Nat) (phs : List (Nat × List Nat)) (ret : List (Nat × Nat)) : Prop :=
  Shape I ∧ phNo I < min nPh (V.vt.length / 3) ∧ (∀ φ ∈ phs, φ.1 = b → ∀ c ∈ I, c ∉ φ.2) ∧ ∀ c ∈ I.dropLast, 32 ≤ c → (b, c) ∈ ret
/-- The challenges on the late coin ψ. -/
noncomputable def pickP (E : Env) (k : FKey) (sh : Nat → Fq) (B : HBat) (V : Views) (M : Bytes) (ψ : List FP) (I : List Nat) :
    Prog Bytes Y (Option Ch) := if 3 < (nonces I).length then .ret none else (muProg (k.key E sh) M).bind fun μ =>
  (pickSeed E (E.xa k.rho) μ ψ (((nonces I).map fun a m => B.w E k a m + V.kn a m).zipIdx)).map fun o => (o.mapM id).map flatP
/-- Where a dealer takes H, kits, tables and late answers from, and what it keeps of a phase. -/
structure Src (Q A : Type) : Type 1 where
  up : {α : Type} → Prog Bytes Y α → Prog Q A α
  fill : Nat → Prog Q A Unit
  er : Nat → List Nat → Prog Q A Er
  tb : Nat → List Nat → Prog Q A Tb
  dat : Ch → List Row → Tb → Dat
  late : HBat → Views → Nat → Dat → Id → Job → Prog Q A (AH × Option Nat)
section
variable {Q A : Type} (S : Src Q A) (E : Env) (k : FKey) (n : Nat)
noncomputable def serve (sh : Nat → Fq) (s : SD) (b : Nat) (B : HBat) (V : Views) (κ : Nat → List FP) (i : Id) : Job → Prog Q A (AH × SD)
  | .psi I M => match s.at b I with
    | some (φ, _) => if φ.M = M then .ret (psiAns E V I i M (κ (phNo I)), s) else Prog.fail
    | none => if ¬ NewOk b V I (s.phs.map fun φ => (φ.b, φ.I)) s.ret then Prog.fail else (S.er b I).map fun er =>
        (psiAns E V I i M (κ (phNo I)), { s with phs := s.phs ++ [{ b := b, I := I, M := M, er := er }], msgs := M :: s.msgs })
  | .test I cs => match s.at b I with
    | some (φ, u) => (S.up (pickP E k sh B V φ.M (κ (phNo I)) I)).bind fun o => if o ≠ some cs then Prog.fail else match φ.y with
      | some y => if y.cs = cs then .ret (vAns E B V I y i, s) else Prog.fail
      | none => (S.tb b I).map fun T => let y := S.dat cs (rowsOf k B I (tsOf I) φ.er cs) T
        (vAns E B V I y i, { s with phs := s.phs.set u { φ with y := some y } })
    | none => Prog.fail
  | w => match (s.at b w.codes).bind (·.1.y) with
    | some y => if ¬ w.Late then Prog.fail else (S.late B V b y i w).map fun r => (r.1, s.back b w.codes r.2)
    | none => Prog.fail
noncomputable def deal (s : SD) : QH → Prog Q A (AH × SD)
  | .hash x => (S.up (askH x)).map fun y => (.y y, s)
  | .kg q => .coin (k.kr E s.kr q) fun r => .ret (.kg r.1, { s with kr := r.2 })
  | .sample f K H xk => if ¬ SampleOk n f K s.kr H (s.bats.map (·.K)) then Prog.fail else .coin (batchDraw f K) fun d =>
      let B : HBat := ⟨f, K, H, xk, d, fun _ => 0⟩; .ret (.drawn d.sh (wsOf E k B), { s with bats := s.bats ++ [B] })
  | .ready b V => match s.bats[b]? with
    | some B => if ¬ (s.rd b = none ∧ V.Ok B) then Prog.fail else .coin keyTab fun κ => (S.fill b).map fun _ =>
        (.vec .nil, { s with rd := upd s.rd b (some (V, κ)) })
    | none => Prog.fail
  | .job b i w => match s.bats[b]?, s.rd b, s.kr.e with
    | some B, some x, some sh => if i ∈ B.H then serve S E k sh s b B x.1 x.2 i w else Prog.fail
    | _, _, _ => Prog.fail
noncomputable def play (T : AdvH) : Prog Q A Bool := (T.via (deal S E k n) {}).bind fun r => S.up (finish E k r.2.kr r.1 r.2.msgs)
end
/-- The true tables from cells, under a table O of H. -/
noncomputable def src0 (O : Bytes → Y) : Src (CQ (Nat × Nat)) Cell where
  up T := .coin (under O T) .ret
  fill b := .ask (.fill b) fun _ => .ret ()
  er b I := .ask (.read b (phNo I, 0)) fun c => .ret (c.er.take (nonces I).length)
  tb b I := .ask (.read b (phNo I, 1)) fun c => .ret c.T
  dat := datOf
  late B V _ y i w := .ret (ans0 O B V y i w)
noncomputable def srcV (dat : Ch → List Row → Tb → Dat) : Src (Bytes ⊕ TQ (Nat × Nat) (Id × Nat) (List FP)) (Y ⊕ TA Tb Y) where
  up := liftT
  fill _ := .ret ()
  er _ I := .coin (iid kitDraw (nonces I).length) .ret
  tb b I := .ask (.inr (.read (b, phNo I))) fun a => match a with | .inr (.tab T) => .ret T | _ => Prog.fail
  dat := dat
  late := serveY

/-! ### The last dealer as a caller of the functionality with the call chalIx. -/
/-- A batch of which the degree, the honest holders and s̃ are known. -/
def pubB (f : Nat) (H : List Id) (sh : Nat → Nat) : HBat :=
  ⟨f, 32, H, fun _ => 0, ⟨sh, (fun _ => 0, fun _ => 0), fun _ _ => (fun _ => 0, fun _ => 0), fun _ => kit0, fun _ => 0⟩, fun _ => 0⟩
structure PL where
  b : Nat
  I : List Nat
  ψ : List FP
  y : Option Dat := none
structure SL where
  bats : List HBat := []
  vw : Nat → Option Views := fun _ => none
  phs : List PL := []
  /-- the streams of strings that stay closed -/
  m : Table ((Nat × Nat) × Id × Nat) (List Y) := []
noncomputable def SL.at (s : SL) (b : Nat) (I : List Nat) : Option (PL × Nat) := s.phs.zipIdx.find? fun x => x.1.b = b ∧ x.1.I = I
noncomputable def lowJob (E : Env) (s : SL) (b : Nat) (B : HBat) (V : Views) (i : Id) : Job → Prog Q2 A2 (AH × SL)
  | .psi I M => match s.at b I with
    | some (φ, _) => .ret (psiAns E V I i M φ.ψ, s)
    | none => .ask (.psi b I M V.kn (tsOf I)) fun a => match a with
      | .p ψ => .ret (psiAns E V I i M ψ, { s with phs := s.phs ++ [{ b := b, I := I, ψ := ψ }] })
      | _ => Prog.fail
  | .test I cs => match s.at b I with
    | some (φ, u) => (match φ.y with
      | some y => .ret (vAns E B V I y i, s)
      | none => .ask (.chalIx b I) fun a => match a with
        | .terms v js z => .coin tbLaw fun T => let y := pubDat cs v js z T
          .ret (vAns E B V I y i, { s with phs := s.phs.set u { φ with y := some y } })
        | _ => Prog.fail)
    | none => Prog.fail
  | w => match (s.at b w.codes).bind (·.1.y) with
    | some y => (liftH2 ((serveY B V b y i w).via ((rowPool 0).ideal (univ Y)) s.m)).bind fun r => match r.1.2 with
      | some g => .ask (.key b w.codes g) fun _ => .ret (r.1.1, { s with m := r.2 })
      | none => .ret (r.1.1, { s with m := r.2 })
    | none => Prog.fail
noncomputable def low (E : Env) (s : SL) : QH → Prog Q2 A2 (AH × SL)
  | .hash x => .ask (.hash x) fun a => match a with | .y y => .ret (.y y, s) | _ => Prog.fail
  | .kg q => .ask (.kg q) fun a => match a with | .kg x => .ret (.kg x, s) | _ => Prog.fail
  | .sample f K H xk => .ask (.sample f K H xk) fun a => match a with
    | .drawn sh w => .ret (.drawn sh w, { s with bats := s.bats ++ [pubB f H sh] })
    | _ => Prog.fail
  | .ready b V => .ret (.vec .nil, { s with vw := upd s.vw b (some V) })
  | .job b i w => match s.bats[b]?, s.vw b with
    | some B, some V => lowJob E s b B V i w
    | _, _ => Prog.fail
noncomputable def twoOf (E : Env) (A : AdvH) : Adv2 := (A.via (low E) {}).map Prod.fst

end E2E.PW
