import Leaky.Spec
import Signer.RedDef
/-! The reductions: those of Signer/RedDef, with these events and without code. -/
namespace MlDsa.Signer.Leaky
open Skel Skel.Q Classical Spec
open Problems (Y Env Key Rho Mat Sb Sol bytesOf rhoBytes tOf unifT keyLaw)
open Modular (Fq)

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
variable (E : Env) (pad : Orc.Pad) (k : Key)
def low : Bytes := packed 13 4096 8 fun n => (Rounding.power2Round (k.t.getD n 0).val).2
noncomputable def loudOf (v : View) : Pass × Events := (passOf E k v, shows (passOf E k v) v.w1 v.fz v.fr)
noncomputable def wrap (w : Top) : Cmd → Prog Low LowAns (Ans × Top)
  | .xof p => ((Orc.known E pad p).elim (askH p) .ret).map fun y => (.y y, w)
  | .make => if w.made then .ret (.seen [], w) else .coin (iid (Orc.octets 512) 15) fun ss =>
    let shown : List Ev := .reveal (rhoBytes k.ρ) :: ss.map fun s => .reveal (pattern s)
    if Short (ss.map Fips.halves) then .ret (.seen (.reveal [] :: shown ++ [.reply [] []]), { w with made := true }) else
    (askH (hpt k.pk)).map fun tr =>
      (.seen (.reveal (low k) :: shown ++ [.reveal (k.pk.drop 32), .reply k.pk []]), { w with made := true, tr := some tr })
  | .sign g _ ext msg rnd => match g, w.tr with
    | 0, some tr =>
      if ext ∧ msg.nat.length ≠ 64 ∨ ¬ ext ∧ msg.nat = [] then .ret (.seen [.reply [] []], w) else
      (if ext then .ret msg.nat else (askH (hpt (bytesOf tr ++ msg.nat))).map bytesOf).bind fun μ =>
      ((w.memo.lookup (rnd, μ)).elim (upTo (fun v => (passOf E k v).stops) (fun _ => askR { μ }) 1024 0) .ret).map fun l =>
        (.seen ((events (l.map (loudOf E k))).map outside), { w with memo := ((rnd, μ), l) :: w.memo })
    | _, _ => .ret (.seen [], w)
  | .again _ | .expose _ => Prog.fail

noncomputable def one (A : Adv) (g : Nat) : Adv := (A.via (absorb g) ({}, .seen [])).map (only g)
noncomputable def simulate (A : Adv) (x : Env × Orc.Pad × Rho) (t : List Fq) : Orc (Sol × Book) :=
  ((A.via (wrap x.1 x.2.1 ⟨x.2.2, t⟩) {}).bind (claim x.1 ⟨x.2.2, t⟩)).via (simStep (x.1.xa x.2.2) x.1.chal t) []
noncomputable def hard (A : Adv) : Red where
  dist M t := (Prog.coin (setUp (unifT Sb) M) fun x => (simulate A x t).bind (free x.1 M t)).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩
  solve sb M t := ((Prog.coin (setUp (.pure sb) M) fun x => (simulate A x t).map (·.1)).via (Quant.spare inH) []).map (·.1)
  short M := (Prog.coin keyLaw fun s => .coin (setUp (unifT Sb) M) fun x =>
    (simulate A x (tOf M s)).map (gap x.1 M (tOf M s))).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩
noncomputable def reduce (A : Prog (Cmd × Unit) Ans Forgery) (g : Nat) : Red := hard (one (A.mapQ (·.1)) g)

variable {G : Reg XQ Y}
noncomputable def oneQ (A : AdvQ G) (g : Nat) : AdvQ G := (A.via (absorb g) (fun _ => []) ({}, .seen [])).map (only g)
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
noncomputable def reduceQ (G : Reg XQ Y) (A : QP G (Cmd × Unit) Ans Forgery) (g : Nat) : QRed :=
  hardQ (oneQ (Processor.throughQ (fun _ _ a => (a, ())) () A) g)
end MlDsa.Signer.Leaky
