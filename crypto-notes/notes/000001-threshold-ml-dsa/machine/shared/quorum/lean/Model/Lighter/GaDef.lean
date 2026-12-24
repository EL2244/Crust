import Model.Lighter.RedDef
import Model.Lighter.Ana
import Model.Skel.Multi
import Model.PF.Prod
/-! The games between the functionality and the reductions. -/
namespace Lighter
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)
namespace Layer
variable (K : Layer) (sb : Ball) (A : Mat) (s : Nat → Int)
/-- The values that Convert blinds. -/
def blindOf (V : Nat → Nat → Fin 256) (r : Nat) : Int := sumTo K.d fun n => ((((V r n).val % 16 : Nat) : Int) - 8) * s n
def outOf (y : Nat → Int) (c : Two) (j : Option Bool) : Option (Bool × Vq) :=
  j.map fun j => (j, fun i => if i < K.l then polysQ y i + toq (if j then c.2 else c.1) * polysQ s i else 0)
/-- The functionality on a flat state, with masks drawn at the calls. With re, Open plants fresh values or stops. -/
noncomputable def stepL (re : Bool) (sd tt : Nat → Nat) (σ : Flat Pre) : Call → Dist (Ans × Flat Pre)
  | .hash x => (lazy (MM.univ Y) σ.tbl x).map fun r => (.y r.1, { σ with tbl := r.2 })
  | .key => if σ.stage = 0 then (masked K.d (-1) s).map fun m => (.key sd tt m, { σ with stage := 1 }) else .pure (.no, σ)
  | .convert V => if σ.stage = 1 then (masked 86 1 (K.blindOf s V)).map fun m => (.ints m, { σ with stage := 2 }) else .pure (.no, σ)
  | .sample row f xa void => match K.rows[row]? with
    | some R => if 1 ≤ f ∧ f ≤ 63 then R.blockLaw.map fun x =>
        (.yes, σ.add fun a => if void a then .done else .fresh R f (R.nonce x a) (xa a)) else .pure (.no, σ)
    | none => .pure (.no, σ)
  | .opn i a μ wa => match σ.get .done i a with
    | .fresh R f x xa => (R.rounded f x xa).bind fun y =>
        let pts := K.points A μ fun i => K.abar A y i + wa i
        if re then (if pts.any fun x => (look σ.tbl x).isSome then .zero else ysLaw.map fun ys => (.w (K.abar A y),
          Flat.put { σ with tbl := plant pts ys σ.tbl, used := μ :: σ.used } i a (.opened R x y (K.selOf sb pts ys))))
        else ((hashAll pts).run (lazy (MM.univ Y)) σ.tbl).map fun r => (.w (K.abar A y),
          Flat.put { σ with tbl := r.2, used := μ :: σ.used } i a (.opened R x y (if pts.Nodup then K.select sb r.1 else none)))
    | _ => .pure (.no, σ)
  | .test i a c => match σ.get .done i a with
    | .opened R x y sel => if K.Good c then (R.trial (R.expo s x c.1) (R.expo s x c.2)).map fun r =>
        (.scalars r.1.1 r.1.2, σ.put i a (.tested y sel c r.2)) else .pure (.no, σ)
    | _ => .pure (.no, σ)
  | .release i a => match σ.get .done i a with
    | .tested y sel c j => .pure (if sel = some c then (.out (K.outOf s y c j), σ.put i a .done) else (.no, σ))
    | _ => .pure (.no, σ)
/-- The record of a presignature, drawn from its state. -/
noncomputable def recOf : Pre → Dist Rec
  | .fresh R f x xa => ysLaw.bind fun ys => (R.rounded f x xa).bind fun y =>
      (R.trial (R.expo s x (K.pairOf sb ys).1) (R.expo s x (K.pairOf sb ys).2)).map fun r =>
        .fresh ys (K.abar A y) r.1 (K.outOf s y (K.pairOf sb ys) r.2)
  | .opened R x y sel => (R.trial (R.expo s x (sel.getD (0, 0)).1) (R.expo s x (sel.getD (0, 0)).2)).map fun r =>
      .opened sel r.1 (if sel = none then none else K.outOf s y (sel.getD (0, 0)) r.2)
  | .tested y sel c j => .pure (.tested sel c (if sel = some c then K.outOf s y c j else none))
  | .done => .pure .done
noncomputable def realSmp (R : Row) (f : Nat) (xa : Nat → Nat → Int) (void : Nat → Bool) : Dist (Nat → Rec) :=
  R.blockLaw.bind fun x => prodF (fun a => K.recOf sb A s (if void a then .done else .fresh R f (R.nonce x a) (xa a))) (fun _ => .done) (List.range 32)
noncomputable def realLaws : Laws := ⟨masked K.d (-1) s, fun V => masked 86 1 (K.blindOf s V), K.realSmp sb A s⟩
/-- The value of the end of a game. -/
noncomputable def fin (ζ : Int) (t : Vq) (x : Sol) (τ : Table Bytes Y) (used : List Y) : Rat :=
  if x.μ ∈ used then 0 else ((K.check ζ sb A (fun i => t i + x.sh i) x).run (lazy (MM.univ Y)) τ).Pr (·.1)
noncomputable def winOf {P : Type} (ζ : Int) (t : Vq) (d : P) (st : Step (Flat P) Call Ans) (T : Prog Call Ans Sol) : Rat :=
  (T.run st (.init d)).E fun r => K.fin sb A ζ t r.1 r.2.tbl r.2.used
noncomputable def winL (re : Bool) (sd tt : Nat → Nat) (ζ : Int) (T : Prog Call Ans Sol) : Rat :=
  K.winOf sb A ζ (K.abar A s) .done (K.stepL sb A s re sd tt) T
noncomputable def winR (sd tt : Nat → Nat) (D : Laws) (ζ : Int) (T : Prog Call Ans Sol) : Rat :=
  K.winOf sb A ζ (K.abar A s) .done (K.stepR sb A sd tt D) T
/-- w is flat up to the factor F under A. -/
def FlatAt (F : Rat) : Prop := ∀ R ∈ K.rows, ∀ f, 1 ≤ f → f ≤ 63 → ∀ x xa, Dom F ((R.rounded f x xa).map (K.abar A)) K.flat
end Layer
end Lighter
