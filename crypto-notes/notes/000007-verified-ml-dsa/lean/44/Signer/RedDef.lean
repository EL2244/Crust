import Signer.Stmt
import Signer.CoreDef
import Quant.SubstDef
import Processor.JoinThrough
import Lang.CostFeed
/-! The reductions. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Spec
open Problems (Y Env Key Rho Mat Sb Sol bytesOf rhoBytes polysQ tOf unifT envLaw xaLaw keyLaw sigW1 solOf)
open Sig.Polys (toq matVec)
open Modular (Fq)

abbrev Adv := Prog Cmd Ans Forgery
abbrev AdvQ (G : Reg XQ Y) := QP G Cmd Ans Forgery
def Cmd.entry : Cmd → Entry | .sign _ quick ext .. => .sign quick ext | _ => .keygen

/-! ### From the code to the specification for one key -/
/-- The leakage of the program is turned into that of the machine. -/
def toMachine {ι : Type} (tr : ι → Processor.Trs Entry) (_ : Unit) (c : Cmd × ι × Processor.Shell Entry) (a : Ans) : Ans × Unit :=
  match c.1, a with
  | .xof _, _ | .expose _, _ => (a, ())
  | _, .seen (x :: l) => (.seen ((Processor.first (tr c.2.1) c.2.2 c.1.entry).feed (x :: l)).1, ())
  | _, _ => (a, ())
/-- The leakage of the program is put in by the erased run. -/
def addLeak (code : Entry → Lang.Proc) (_ : Unit) (c : Cmd) : Prog Cmd Ans (Ans × Unit) :=
  let erased (T : Lang.Sim) : Prog Cmd Ans (Ans × Unit) := .ask c fun
    | .seen (x :: l) => (lift (T.feedP (x :: l))).map fun r => (.seen r.1, ())
    | a => .ret (a, ())
  match c with
  | .xof _ | .expose _ => .ask c fun a => .ret (a, ())
  | .make | .again _ => erased (Lang.eraseEntry (code c.entry) [] [] 0 32)
  | .sign _ _ _ msg _ => erased (Lang.eraseEntry (code c.entry) [] msg.nat 2560 32)
/-- Key g is passed on as key 0, and what its generation showed is kept. The other keys are run. -/
noncomputable def absorb (g : Nat) (w : World × Ans) (c : Cmd) : Prog Cmd Ans (Ans × World × Ans) :=
  let own := (lift (step exec w.1 c)).map fun r => (r.1, r.2, w.2)
  match c with
  | .xof _ => .ask c fun a => .ret (a, w)
  | .make => if w.1.keys.length = g then
      .ask c fun a => .ret (a, { w.1 with seeds := w.1.seeds ++ [[]], keys := w.1.keys ++ [([], [])] }, a) else own
  | .sign g' quick ext msg rnd => if g' = g then .ask (.sign 0 quick ext msg rnd) fun a => .ret (a, w) else own
  | .again g' => if g' = g then .ret (w.2, w) else own
  | .expose g' => if g' = g then Prog.fail else own
def only (g : Nat) (r : Forgery × World × Ans) : Forgery := (if r.1.1 = g then 0 else 1, r.1.2)

/-! ### From the specification to single attempts -/
/-- Whether make has run, tr, and the attempts of earlier calls. -/
structure Top where
  made : Bool := false
  tr : Option Y := none
  memo : List ((Seed × Bytes) × List View) := []
def askH (p : XQ) : Prog Low LowAns Y := .ask (.inl p) fun | .inl y => .ret y | _ => Prog.fail
def askR (r : Req) : Prog Low LowAns View := .ask (.inr r) fun | .inr v => .ret v | _ => Prog.fail
/-- SampleInBall is complete on the first 32 bytes of y. -/
def full (E : Env) (y : Y) : Bool :=
  let s := bytesOf (E.sb fun i => y ⟨i.val, by omega⟩)
  decide (256 ≤ (Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8) 217 fun _ => 0).2)
variable (E : Env) (pad : Orc.Pad) (k : Key)
noncomputable def passOf (v : View) : Pass :=
  let (c, z) := (toq (E.chal v.y), ((v.z.getD []).getD · 0))
  let r := fun i => matVec (E.xa k.ρ) (polysQ z) i - c * polys k.t i
  let ct₀ := fun i => c * polysQ (fun n => (Rounding.power2Round (k.t.getD n 0).val).2) i
  ⟨(bytesOf v.y).take 32, full E v.y, !v.fz.or, !v.fr.or, v.z.isSome && decide (hintOk ct₀ r), z, hint ct₀ r⟩
noncomputable def wrap (w : Top) : Cmd → Prog Low LowAns (Ans × Top)
  | .xof p => ((Orc.known E pad p).elim (askH p) .ret).map fun y => (.y y, w)
  | .make => if w.made then .ret (.seen [], w) else .coin (iid (Orc.octets 512) 8) fun ss =>
    let shown : List Ev := .reveal (rhoBytes k.ρ) :: ss.map fun s => .reveal (pattern s)
    if Short (ss.map Fips.halves) then .ret (.seen (shown ++ [.reply [] []]), { w with made := true }) else
    (askH (hpt k.pk)).map fun tr => (.seen (shown ++ [.reveal (k.pk.drop 32), .reply k.pk []]), { w with made := true, tr := some tr })
  | .sign g quick ext msg rnd => match g, w.tr with
    | 0, some tr =>
      if ext ∧ msg.nat.length ≠ 64 then .ret (.seen [.reply [] []], w) else
      (if ext then .ret msg.nat else (askH (hpt (bytesOf tr ++ msg.nat))).map bytesOf).bind fun μ =>
      ((w.memo.lookup (rnd, μ)).elim (upTo (fun v => (passOf E k v).stops) (fun _ => askR { μ }) 1024 0) .ret).map fun l =>
        (.seen ((.reveal (rhoBytes k.ρ) :: events quick (l.map (passOf E k))).map outside), { w with memo := ((rnd, μ), l) :: w.memo })
    | _, _ => .ret (.seen [], w)
  | .again _ | .expose _ => Prog.fail
/-- The forgery as a claimed solution. -/
noncomputable def claim (r : Forgery × Top) : Prog Low LowAns Sol :=
  match r.1.1, r.2.tr, sigW1 E k r.1.2.2.nat with
  | 0, some tr, some w1 => (askH (hpt (bytesOf tr ++ r.1.2.1.nat))).map (solOf E k r.1.2.2.nat w1)
  | _, _, _ => Prog.fail
/-- The matrix M is planted at a uniform ρ. -/
noncomputable def setUp (sb : Dist Sb) (M : Mat) : Dist (Env × Orc.Pad × Rho) :=
  sb.bind fun sb => xaLaw.bind fun xa => (unifT Rho).bind fun ρ => Orc.padLaw.map fun pad => (Env.plant ⟨xa, sb⟩ ρ M, pad, ρ)
def inH : XQ → Option Bytes | (.shake256, x, 0) => some x | _ => none

/-! ### Classical adversaries -/
noncomputable def one (code : Entry → Lang.Proc) (A : Adv) (g : Nat) : Adv :=
  ((((A.via (addLeak code) ()).map (·.1)).via (absorb g) ({}, .seen [])).map (only g))
noncomputable def simulate (A : Adv) (x : Env × Orc.Pad × Rho) (t : List Fq) : Orc (Sol × Book) :=
  ((A.via (wrap x.1 x.2.1 ⟨x.2.2, t⟩) {}).bind (claim x.1 ⟨x.2.2, t⟩)).via (simStep (x.1.xa x.2.2) x.1.chal t) []
noncomputable def hard (A : Adv) : Red where
  dist M t := (Prog.coin (setUp (unifT Sb) M) fun x => (simulate A x t).bind (free x.1 M t)).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩
  solve sb M t := ((Prog.coin (setUp (.pure sb) M) fun x => (simulate A x t).map (·.1)).via (Quant.spare inH) []).map (·.1)
  short M := (Prog.coin keyLaw fun s => .coin (setUp (unifT Sb) M) fun x =>
    (simulate A x (tOf M s)).map (gap x.1 M (tOf M s))).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩
noncomputable def reduceM {ι : Type} (code : Entry → Lang.Proc) (tr : ι → Processor.Trs Entry)
    (A : Prog (Cmd × ι × Processor.Shell Entry) Ans Forgery) (g : Nat) : Red :=
  hard (one (fun e => Processor.opened (code e)) (Processor.through (toMachine tr) () A) g)

/-! ### Quantum adversaries -/
variable {G : Reg XQ Y}
/-- The oracle does not act at the points of ExpandA and SampleInBall. -/
noncomputable def reg (G : Reg XQ Y) : Reg XQ Y :=
  { G with act := fun y b => if Quant.held (G.pt b) then b else G.act y b
           act_act := fun y b => by by_cases h : Quant.held (G.pt b) <;> simp [h, G.pt_act, G.act_act]
           pt_act := fun y b => by by_cases h : Quant.held (G.pt b) <;> simp [h, G.pt_act] }
/-- A call in superposition is one call of the tables E and pad, and one call of the oracle. -/
noncomputable def land {Q A α : Type} : QP G Q A α → QP (reg G) Q A α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => land (k a)
  | .coin d k => .coin d fun b => land (k b)
  | .meas I k => .meas ⟨I.l, I.M, I.le⟩ fun o => land (k o)
  | .qry _ k => .meas (Quant.insOf [()] fun _ b b' => if b' = (Orc.known E pad (G.pt b)).elim b (G.act · b) then 1 else 0) fun _ =>
      .qry [] (land k)
noncomputable def oneQ (code : Entry → Lang.Proc) (A : AdvQ G) (g : Nat) : AdvQ G :=
  ((((A.via (addLeak code) (fun _ => []) ()).map (·.1)).via (absorb g) (fun _ => []) ({}, .seen [])).map (only g))
noncomputable def lowered (A : AdvQ G) : QP (reg G) Low LowAns Sol :=
  ((land E pad A).via (wrap E pad k) (fun _ => []) {}).bind fun r => .ofProg (claim E k r)
noncomputable def simulateQ (A : AdvQ G) (x : Env × Orc.Pad × Rho) (t : List Fq) : QP (reg G) XQ Y (Sol × Book) :=
  (lowered x.1 x.2.1 ⟨x.2.2, t⟩ A).via (simStep (x.1.xa x.2.2) x.1.chal t) Book.ov []
noncomputable def hardQ (A : AdvQ G) : QRed where
  X := XQ
  inH := inH
  R := reg G
  dist M t := .coin (setUp (unifT Sb) M) fun x => (simulateQ A x t).bind fun r => .ofProg (free x.1 M t r)
  solve sb M t := .coin (setUp (.pure sb) M) fun x => (simulateQ A x t).map (·.1)
  short M := .coin keyLaw fun s => .coin (setUp (unifT Sb) M) fun x => (simulateQ A x (tOf M s)).map (gap x.1 M (tOf M s))
noncomputable def reduceMQ {ι : Type} (code : Entry → Lang.Proc) (tr : ι → Processor.Trs Entry) (G : Reg XQ Y)
    (A : QP G (Cmd × ι × Processor.Shell Entry) Ans Forgery) (g : Nat) : QRed :=
  hardQ (oneQ (fun e => Processor.opened (code e)) (Processor.throughQ (toMachine tr) () A) g)
end MlDsa.Signer
