import Model.PW.Stmt
import Model.PB.Defs
/-! The functionality with fixed families of shares and corruptions, and its linear part. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel PF2 PW
attribute [local instance] Semiring.natCast Ring.intCast

/-- Coefficients of sharings of 0, for sharings (false) and batches (true); late tables; places that hold a value. -/
abbrev Raw := Fin 63 → (Fin 673664 → FP) × (Fin 122880 → Fq)
abbrev Us (N : Nat) := Bool × Fin N → Raw
abbrev Lt (N : Nat) := Fin N → Ix → FP
abbrev Msk := (Nat → Bool) × (Nat → Bool)
def rawAt {N : Nat} (u : Us N) (x : Bool × Nat) (r : Nat) : Sec :=
  if h : x.2 < N ∧ r < 63 then ⟨ofFin (u (x.1, ⟨x.2, h.1⟩) ⟨r, h.2⟩).1 0, ofFin (u (x.1, ⟨x.2, h.1⟩) ⟨r, h.2⟩).2 0⟩ else .zero
def ltAt {N : Nat} (lt : Lt N) (b : Nat) : Ix → FP := ofFin lt (fun _ => 0) b
def zero1 {F : Type} [Field F] (pt : Id → F) (f : Nat) (C : List Id) (c : Nat → F) (x : F) : F :=
  x * ell pt C x * MM.lsum (List.range (f - C.length)) fun r => c r * x ^ r
/-- X l_C(X) times a polynomial of degree below f - |C|, at place j. -/
def zeroAt (f : Nat) (C : List Id) (m : Msk) (c : Nat → Sec) (j : Id) : Sec :=
  ⟨fun n => if m.1 n then zero1 ptP f C (fun r => (c r).p n) (ptP j) else 0, fun n => if m.2 n then zero1 ptQ f C (fun r => (c r).q n) (ptQ j) else 0⟩
def mskS (kg : Bool) : Msk := (fun n => n < 3968 || kg && (5504 ≤ n && n < 5604), fun n => n < if kg then 3926 else 1792)
def mskB (V : Views) : Msk := (fun n => n < 3840 || if xb ≤ n then V.ins n else
  if (n - 3840) % 4734 < 4488 then (n - 3840) / 4734 < 32 else V.live ((n - 3840) / 4734), fun n => n < 122880)
/-- A family: degree, the set when it was fixed, places, visible part, and the number of its sharing. -/
structure Fam where
  f : Nat
  C0 : List Id
  msk : Msk
  a : Id → Sec
  m : Nat
def Fam.vis {N : Nat} (F : Fam) (u : Us N) (x : Bool × Nat) (j : Id) : Sec := (F.a j).add (zeroAt F.f F.C0 F.msk (rawAt u x) j)
def kindOf (m : Nat) : Kind := if m = 0 then .keygen else .reshare
def slice (i : Id) (t : Ix → FP) : Ix → FP := fun x => if x.2.2.1 = i ∨ x.2.2.2.1 = i then t x else 0

inductive QS (J : Type)
  | hash (x : Bytes)
  | kg (q : KQ)
  /-- a new sharing: number 0 is the key generation -/
  | share (f : Nat) (C : List Id) (a : Id → Sec)
  | sample (f : Nat) (H : List Id) (xk : Nat → FP)
  /-- batch b loads from sharing m, which was stored with the Sum d; V.kv is not read -/
  | ready (b m : Nat) (d : Vec) (V : Views)
  /-- seed, tz, tee on sharing 0, and load of a batch -/
  | lin (b : Option Nat) (i : Id) (w : What)
  | job (b : Nat) (i : Id) (w : J)
  | corruption (m : Nat) (i : Id)
/-- After the test: challenges, sides with v, the challenge that opens, shares of b_j up to it, and shares of the response. -/
structure Data where
  cs : Ch
  L : List (Nat × FP)
  js : Option Nat
  x : Nat → Id → FP
  z : Id → List Fq
inductive AS
  | a (x : AH)
  | data (y : Data)
  /-- the share on the sharing, and by batch the outputs below pv and the late values -/
  | opened (o : Sec) (l : Nat → Sec) (t : List (Ix → FP))
structure StS where
  h : StH := {}
  tie : Option (List (List Int)) := none
  shs : List Fam := []
  C : Nat → List Id := fun _ => []
  /-- sharing, Sum and views of a batch, as named -/
  rd : Nat → Option (Nat × Vec × Views) := fun _ => none
def famB (f m : Nat) (V : Views) : Fam := ⟨f, V.C, mskB V, V.a, m⟩
def LinOk (k : FKey) (s : StS) : Option Nat → What → Prop
  | none, .seed => True
  | none, .tz ρ _ => ρ = k.rho ∧ s.h.kr.e.isSome
  | none, .tee V => s.tie = some V
  | some _, .load ρ K => ρ = k.rho ∧ K = 32
  | _, _ => False
section
variable {N : Nat} (E : Env) (k : FKey) (n : Nat) (u : Us N) (lt : Lt N) (s : StS)
def hidS (m : Nat) : Sec := if m = 0 then PB.hidK k (s.h.kr.w.getD fun _ => 0) else PB.hk k
/-- The true share of j on sharing m. -/
def StS.tru (m : Nat) (j : Id) : Sec := match s.shs[m]? with
  | some F => (F.vis u (false, m) j).add ((hidS k s m).at F.C0 j)
  | none => .zero
/-- The views on which work forms true entries. -/
def StS.full (f b m : Nat) (d : Vec) (V : Views) : Views :=
  { V with a := (famB f m V).vis u (true, b), kv := fun j => (stored (kindOf m) (s.tru k u m j) d).sec.sub ((PB.hk k).at V.C j) }
def low (o : Sec) : Sec := ⟨fun n => if n < pv then o.p n else 0, o.q⟩
/-- wk serves the jobs. -/
noncomputable def funG {J : Type} (wk : (Nat → Fq) → StH → Nat → HBat → Views → List Id → Id → J → Prog Bytes Y (AS × StH)) :
    QS J → Prog Bytes Y (AS × StS)
  | .hash x => (askH x).map fun y => (.a (.y y), s)
  | .kg q => .coin (k.kr E s.h.kr q) fun r =>
      .ret (.a (.kg r.1), { s with h := { s.h with kr := r.2 }, tie := match q with | .tie V => some V | _ => s.tie })
  | .share f C a => if ¬ (s.h.kr.w.isSome ∧ s.shs.length < N ∧ f ≤ 63 ∧ C.length ≤ f ∧ ∀ c ∈ C, c.val < 128) then Prog.fail else
      .ret (.a (.vec .nil), { s with shs := s.shs ++ [⟨f, C, mskS (s.shs.length = 0), a, s.shs.length⟩], C := E2E.upd s.C s.shs.length C })
  | .sample f H xk => if ¬ (SampleOk n f 32 s.h.kr H (s.h.bats.map (·.K)) ∧ s.h.bats.length < N) then Prog.fail else
      .coin (batchDraw f 32) fun d => let B : HBat := ⟨f, 32, H, xk, d, ltAt lt s.h.bats.length⟩
        .ret (.a (.drawn d.sh (wsOf E k B)), { s with h := { s.h with bats := s.h.bats ++ [B] } })
  | .ready b m d V => match s.h.bats[b]?, s.shs[m]? with
    | some B, some F => if s.rd b = none ∧ V.Ok B ∧ V.C = s.C m ∧ B.f = F.f then
        .ret (.a (.vec .nil), { s with rd := E2E.upd s.rd b (some (m, d, V)) }) else Prog.fail
    | _, _ => Prog.fail
  | .lin none i w => if LinOk k s none w ∧ s.shs ≠ [] then .ret (.a (.vec (form E (s.tru k u 0 i) .zero w)), s) else Prog.fail
  | .lin (some b) i w => match s.h.bats[b]?, s.rd b with
    | some B, some (m, d, V) => if LinOk k s (some b) w then let V' := s.full k u B.f b m d V
        .ret (.a (.vec (form E (V'.out k B i) (V'.key k i) w)), s) else Prog.fail
    | _, _ => Prog.fail
  | .job b i w => match s.h.bats[b]?, s.rd b, s.h.kr.e with
    | some B, some (m, d, V), some sh => if i ∈ B.H ∧ i ∉ s.C m then
        (wk sh s.h b B (s.full k u B.f b m d V) (s.C m) i w).map fun r => (r.1, { s with h := r.2 }) else Prog.fail
    | _, _, _ => Prog.fail
  | .corruption m i => match s.shs[m]? with
    | some F => if ¬ (i.val < 128 ∧ i ∉ s.C m ∧ (s.C m).length < F.f ∧ ∀ b, b < s.h.bats.length → s.rd b ≠ none) then Prog.fail else
        .ret (.opened (s.tru k u m i) (fun b => match s.h.bats[b]?, s.rd b with
            | some B, some (m', d, V) => if m' = m then low ((s.full k u B.f b m d V).out k B i) else .zero
            | _, _ => .zero)
          (s.h.bats.zipIdx.map fun B => if (s.rd B.2).map (·.1) = some m then slice i B.1.lt else fun _ => 0),
          { s with C := E2E.upd s.C m (i :: s.C m) })
    | none => Prog.fail
noncomputable def funS : QS Job → Prog Bytes Y (AS × StS) :=
  funG E k n u lt s fun sh h b B V _ i w => (work E k sh h b B V i w).map fun r => (.a r.1, r.2)
/-- Linear jobs. -/
inductive JL | psi (I : List Nat) (M : Bytes) | test (I : List Nat) (cs : Ch) | data (I : List Nat) | back (I : List Nat) (g : Nat)
noncomputable def chalIxOf (B : HBat) (V : Views) (I : List Nat) (cs : Ch) : Option Nat := firstChalIx ((V.rows I cs).map fun x => B.bit k x.1 x.2.1 x.2.2)
noncomputable def dataOf (o key : Id → Sec) (I : List Nat) (cs : Ch) (L : List (Nat × FP)) (js : Option Nat) : Data :=
  ⟨cs, L, js, fun j i => if sOf js j / 3 = j then bOf (L.map (bShare (o i))) j else 0,
   fun i => match js with | some g => zShare (o i) (key i) ((nonces I).getD (g / 2) 0) (cs.getD g 0) | none => []⟩
noncomputable def workL (sh : Nat → Fq) (h : StH) (b : Nat) (B : HBat) (V : Views) (_ : List Id) (i : Id) : JL → Prog Bytes Y (AS × StH)
  | .psi I M => (work E k sh h b B V i (.psi I M)).map fun r => (.a r.1, r.2)
  | .test I cs => (work E k sh h b B V i (.test I cs)).map fun r => (.a r.1, r.2)
  | .data I => match (h.at b I).bind (·.1.y) with
    | some cs => .ret (.data (dataOf (V.out k B) (V.key k) I cs (V.opens k B I cs) (chalIxOf k B V I cs)), h)
    | none => Prog.fail
  | .back I g => match (h.at b I).bind (·.1.y) with
    | some cs => if chalIxOf k B V I cs = some g then .ret (.a (.vec .nil), { h with ret := (E2E.back I g).map (b, ·) ++ h.ret }) else Prog.fail
    | none => Prog.fail
/-- It reads no late value. -/
noncomputable def funL : QS JL → Prog Bytes Y (AS × StS) := funG E k n u (fun _ _ => 0) s (workL E k)
end
def setU {N : Nat} (u : Us N) (x : Bool × Nat) (r : Raw) : Us N := fun y => if (y.1, y.2.val) = x then r else u y
def setT {N : Nat} (lt : Lt N) (b : Nat) (t : Ix → FP) : Lt N := fun y => if y.val = b then t else lt y
/-- funS, where coefficients are drawn at share and ready, and late values at sample. -/
noncomputable def funZ {N : Nat} (E : Env) (k : FKey) (n : Nat) (z : StS × Us N × Lt N) (q : QS Job) : Prog Bytes Y (AS × StS × Us N × Lt N) :=
  let go := fun u lt => (funS E k n u lt z.1 q).map fun r => (r.1, r.2, u, lt)
  match q with
  | .share .. => .coin (unifT Raw) fun r => go (setU z.2.1 (false, z.1.shs.length) r) z.2.2
  | .ready b .. => .coin (unifT Raw) fun r => go (setU z.2.1 (true, b) r) z.2.2
  | .sample .. => .coin (unifT (Ix → FP)) fun t => go z.2.1 (setT z.2.2 z.1.h.bats.length t)
  | _ => go z.2.1 z.2.2
def z0 (N : Nat) : StS × Us N × Lt N := ({}, fun _ _ => (fun _ => 0, fun _ => 0), fun _ _ => 0)
/-- The points of encrypted shares of the response and of parts, and programs that ask none of them. -/
def Lk (x : Bytes) : Prop := x.length = 52 ∧ x.headD 0 < 255
def Off {α : Type} : Prog Bytes Y α → Prop
  | .ret _ => True
  | .ask x k => ¬ Lk x ∧ ∀ y, Off (k y)
  | .coin _ k => ∀ b, Off (k b)
/-- The end of a game reads the calls of key generation, the output and the launched messages. finish E k is one. -/
abbrev Last (α : Type) := KSt → α → List Bytes → Prog Bytes Y Bool
abbrev AdvS (J α : Type) := Prog (QS J) AS α
section
variable {N : Nat} {α : Type} (E : Env) (k : FKey) (n : Nat) (fin : Last α)
noncomputable def gameZ (N : Nat) (A : AdvS Job α) : Prog Bytes Y Bool :=
  (A.via (funZ E k n) (z0 N)).bind fun r => fin r.2.1.h.kr r.1 r.2.1.h.msgs
noncomputable def gameS (u : Us N) (lt : Lt N) (A : AdvS Job α) : Prog Bytes Y Bool :=
  (A.via (funS E k n u lt) {}).bind fun r => fin r.2.h.kr r.1 r.2.h.msgs
noncomputable def gameL (u : Us N) (A : AdvS JL α) : Prog Bytes Y Bool :=
  (A.via (funL E k n u) {}).bind fun r => fin r.2.h.kr r.1 r.2.h.msgs
/-- prog3 with a free end. -/
noncomputable def prog3F (A : Prog Q2 A2 α) : PP Bool := (A.via (fun3 E k n) ({}, {}, [])).bind fun r => liftP (fin r.2.2.1 r.1 r.2.2.2)
end
/-- Success against the functionality with N sharings, N batches and n blocks. A key that fails the test counts as a loss. -/
noncomputable def succFS {α : Type} (N : Nat) (E : Env) (n : Nat) (fin : FKey → Last α) (A : AdvS Job α) : Rat :=
  fkey.E fun k => if k.pass then win (gameZ E k n (fin k) N A) [] else 0
def QS.isHash : QS Job → Nat | .hash _ => 1 | .job _ _ (.part ..) => 268 | .job _ _ (.encResp ..) => 268 | _ => 0
def QS.isMsg : QS Job → Nat | .kg _ => 1 | .sample .. => 1 | .job .. => 1 | _ => 0

end E2E.AW
