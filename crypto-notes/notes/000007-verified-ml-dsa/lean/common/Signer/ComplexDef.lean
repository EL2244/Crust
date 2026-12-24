import Leaky.RedDef
import Quant.Complex
import Quant.Real.Wrap
/-! The statement of security against adversaries with complex amplitudes. An adversary T is run as T.real, which keeps real and
imaginary parts apart in one more bit. The reductions are those of RedDef, on real amplitudes. -/
namespace MlDsa.Signer
open Skel Skel.Q Skel.QL Classical Spec
open Problems (Y Env Key Rho Mat Sb Sol matLaw keyLaw flatT tOf unifT succSTM)
open Modular (Fq)
open Sig.Real (ofRat)

/-- As QRed, with real amplitudes. -/
structure RRed : Type 1 where
  X : Type
  inH : X → Option Bytes
  R : Reg X Y
  dist : Mat → List Fq → RP R X Y Bool
  solve : Sb → Mat → List Fq → RP R X Y Sol
  short : Mat → RP R X Y (Nat → Int)
/-- The output under a random oracle. -/
noncomputable def alone {X α : Type} (P : Prog X Y α) : Dist α := P.out ⟨_, .pure [], lazy (FinSum.univ Y)⟩
/-- The advantages, as in Red.adv and QRed.den. -/
noncomputable def RRed.stm (B : RRed) : Sig.Real :=
  realVal (fun P => succSTM fun sb A t => ((P (sb, A, t)).via (Quant.spare B.inH) []).map (·.1)) id fun x => B.solve x.1 x.2.1 x.2.2
noncomputable def RRed.adv (B : RRed) (strong : Bool) : Sig.Real :=
  let D := fun x : Mat × List Fq => B.dist x.1 x.2
  realVal (fun P => matLaw.E fun A => keyLaw.E fun s => (alone (P (A, tOf A s))).Pr id) id D -
  realVal (fun P => matLaw.E fun A => flatT.E fun t => (alone (P (A, t))).Pr id) id D + B.stm +
  if strong then realVal (fun P => succMSIS fun A => alone (P A)) id B.short else 0

/-- The three solvers of B make at most n queries, where a classical one counts a and a call in superposition counts 1. -/
def RRed.Within (B : RRed) (a n : Nat) : Prop :=
  ∀ M, (B.short M).Budget (fun _ => a) 1 n ∧ ∀ t, (B.dist M t).Budget (fun _ => a) 1 n ∧ ∀ sb, (B.solve sb M t).Budget (fun _ => a) 1 n
/-- SecureQ for adversaries with complex amplitudes, where s of the q queries are calls in superposition. The solvers make at most c
queries, and at most s calls in superposition. -/
def SecureC {X : Type} (run : X → Exec) (off : X → Cmd → Nat) (red : ∀ G : Reg XQ Y, RP G (Cmd × X) Ans Forgery → Nat → RRed) : Prop :=
  ∀ strong G (T : CP G (Cmd × X) Ans Forgery) x (q s k n : Nat) (e : Rat), 0 < e → Quant.PlainC T → T.Budget (fun c => off c.2 c.1) 0 0 →
    T.Budget (·.1.isXof) 1 q → T.Budget (fun _ => 0) 1 s → s ≤ q → T.Budget (·.1.isMake) 0 k → T.Budget (·.1.isSign) 0 n →
    let c := all q k n
    Amplitudes.oddsC (fun w c => step (run c.2) w c.1) {} (won strong) (fun U => (lift U).mapQ (·, x)) T ≤ rsum (List.range k) (fun g =>
      ofRat (1 + e) * (ofRat (1 + 1 / 2 ^ 60) * (red _ T.real g).adv strong + ofRat ((c : Rat) / 2 ^ 255 + (c : Rat) ^ 2 / 2 ^ 396 +
        (c : Rat) ^ 3 / 2 ^ 448)) + ofRat ((1 + 1 / e) * (s : Rat) ^ 2 / 2 ^ 254)) ∧
    ∀ g, (red _ T.real g).Within 1 c ∧ (red _ T.real g).Within 0 s

namespace Real
variable {G : Reg XQ Y}
def through {C X R F W : Type} (f : W → C × X → R → R × W) (w : W) (A : RP G (C × X) R F) : RP G C R F :=
  (A.via (fun w q => .ask q.1 fun a => .ret (f w q a)) (fun _ => []) w).map (·.1)
noncomputable def land (E : Env) (pad : Orc.Pad) {Q A α : Type} : RP G Q A α → RP (reg G) Q A α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => land E pad (k a)
  | .coin d k => .coin d fun b => land E pad (k b)
  | .meas I k => .meas ⟨I.l, I.M, I.le⟩ fun o => land E pad (k o)
  | .qry _ k => (toReal (Signer.land E pad (.qry [] (.ret ())))).bind fun _ => land E pad k
/-- wr is the wrapper from the specification to single attempts. -/
noncomputable def hard (wr : Env → Orc.Pad → Key → Top → Cmd → Prog Low LowAns (Ans × Top)) (A : RP G Cmd Ans Forgery) : RRed :=
  let sim (x : Env × Orc.Pad × Rho) (t : List Fq) : RP (reg G) XQ Y (Sol × Book) :=
    (((land x.1 x.2.1 A).via (wr x.1 x.2.1 ⟨x.2.2, t⟩) (fun _ => []) {}).bind fun r => .ofProg (claim x.1 ⟨x.2.2, t⟩ r)).via
      (simStep (x.1.xa x.2.2) x.1.chal t) Book.ov []
  { X := XQ, inH := inH, R := reg G
    dist M t := .coin (setUp (unifT Sb) M) fun x => (sim x t).bind fun r => .ofProg (free x.1 M t r)
    solve sb M t := .coin (setUp (.pure sb) M) fun x => (sim x t).map (·.1)
    short M := .coin keyLaw fun s => .coin (setUp (unifT Sb) M) fun x => (sim x (tOf M s)).map (gap x.1 M (tOf M s)) }
/-- reduceMQ and Leaky.reduceQ. -/
noncomputable def reduceM {ι : Type} (code : Entry → Lang.Proc) (tr : ι → Processor.Trs Entry) (G : Reg XQ Y)
    (A : RP G (Cmd × ι × Processor.Shell Entry) Ans Forgery) (g : Nat) : RRed :=
  hard wrap (((((through (toMachine tr) () A).via (addLeak fun e => Processor.opened (code e)) (fun _ => []) ()).map (·.1)).via
    (absorb g) (fun _ => []) ({}, .seen [])).map (only g))
noncomputable def reduceLeaky (G : Reg XQ Y) (A : RP G (Cmd × Unit) Ans Forgery) (g : Nat) : RRed :=
  hard Leaky.wrap (((through (fun _ _ a => (a, ())) () A).via (Leaky.absorb g) (fun _ => []) ({}, .seen [])).map (only g))
end Real
end MlDsa.Signer
