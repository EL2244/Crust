import Model.Lighter.Fun
/-! The reductions. They answer all calls from records that Sample draws without the key, and plant values of H at Open. -/
namespace Lighter
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)

/-- What is left to hand out of a presignature: the values to plant, w, the scalars and the output. -/
inductive Rec
  | fresh (ys : List Y) (w : Vq) (v : Nat × Nat) (o : Option (Bool × Vq))
  | opened (sel : Option Two) (v : Nat × Nat) (o : Option (Bool × Vq))
  | tested (sel : Option Two) (c : Two) (o : Option (Bool × Vq))
  | done
/-- A state with nb blocks. -/
structure Flat (P : Type) where
  tbl : Table Bytes Y
  used : List Y
  (stage nb : Nat)
  pre : Nat × Nat → P
namespace Flat
variable {P : Type} (σ : Flat P)
def get (d : P) (i a : Nat) : P := if i < σ.nb ∧ a < 32 then σ.pre (i, a) else d
def put (i a : Nat) (p : P) : Flat P := { σ with pre := setAt σ.pre (i, a) p }
def add (b : Nat → P) : Flat P := { σ with nb := σ.nb + 1, pre := fun j => if j.1 = σ.nb then b j.2 else σ.pre j }
def init (d : P) : Flat P := ⟨[], [], 0, 0, fun _ => d⟩
end Flat
def plant : List Bytes → List Y → Table Bytes Y → Table Bytes Y
  | x :: l, y :: ys, τ => plant l ys (if look τ x = none then (x, y) :: τ else τ)
  | _, _, τ => τ
noncomputable def ysLaw : Dist (List Y) := iid (Dist.unif (MM.univ Y)) 32
/-- The laws of the answers of key generation, and of the records of a block. -/
structure Laws where
  key : Dist (Nat → Int)
  conv : (Nat → Nat → Fin 256) → Dist (Nat → Int)
  smp : Row → Nat → (Nat → Nat → Int) → (Nat → Bool) → Dist (Nat → Rec)

namespace Layer
variable (K : Layer) (sb : Ball) (A : Mat)
/-- The selection from planted values. -/
noncomputable def selOf (pts : List Bytes) (ys : List Y) : Option Two := if pts.Nodup then K.select sb (ys.take pts.length) else none
/-- The game on records. Open stops the run if H has a value at one of its points. -/
noncomputable def stepR (sd tt : Nat → Nat) (D : Laws) (σ : Flat Rec) : Call → Dist (Ans × Flat Rec)
  | .hash x => (lazy (MM.univ Y) σ.tbl x).map fun r => (.y r.1, { σ with tbl := r.2 })
  | .key => if σ.stage = 0 then D.key.map fun m => (.key sd tt m, { σ with stage := 1 }) else .pure (.no, σ)
  | .convert V => if σ.stage = 1 then (D.conv V).map fun m => (.ints m, { σ with stage := 2 }) else .pure (.no, σ)
  | .sample row f xa void => match K.rows[row]? with
    | some R => if 1 ≤ f ∧ f ≤ 63 then (D.smp R f xa void).map fun b => (.yes, σ.add b) else .pure (.no, σ)
    | none => .pure (.no, σ)
  | .opn i a μ wa => match σ.get .done i a with
    | .fresh ys w v o =>
      let pts := K.points A μ fun i => w i + wa i; let sel := K.selOf sb pts ys
      if pts.any fun x => (look σ.tbl x).isSome then .zero else .pure (.w w,
        Flat.put { σ with tbl := plant pts ys σ.tbl, used := μ :: σ.used } i a (.opened sel v (if sel = none then none else o)))
    | _ => .pure (.no, σ)
  | .test i a c => match σ.get .done i a with
    | .opened sel v o => .pure (if K.Good c then (.scalars v.1 v.2, σ.put i a (.tested sel c (if sel = some c then o else none))) else (.no, σ))
    | _ => .pure (.no, σ)
  | .release i a => match σ.get .done i a with
    | .tested sel c o => .pure (if sel = some c then (.out o, σ.put i a .done) else (.no, σ))
    | _ => .pure (.no, σ)
/-- The planted pair, and the record of an attempt from its outcome: w = [A | I] z − c t, or a uniform w. -/
noncomputable def pairOf (ys : List Y) : Two := (K.select sb ys).getD (0, 0)
noncomputable def post (t : Vq) (R : Row) (f : Nat) (xa : Nat → Int) (ys : List Y) : Row.Out → Dist Rec
  | (v, none) => K.flat.map fun w => .fresh ys w v none
  | (v, some (j, Z)) => (R.carry f).map fun κ =>
    let z : Nat → Int := fun n => if n < K.d then roundTo (Z n - 𝐪 * R.lam n * xa n + κ n) else 0
    let c := toq (if j then (K.pairOf sb ys).2 else (K.pairOf sb ys).1)
    .fresh ys (fun i => if i < K.k then K.abar A z i - c * t i else 0) v (some (j, fun i => if i < K.l then polysQ z i else 0))
/-- The records of a block whose outcomes have the law D. -/
noncomputable def records (t : Vq) (D : (Nat → Two) → Dist (Nat → Row.Out)) (R : Row) (f : Nat) (xa : Nat → Nat → Int) (void : Nat → Bool) :
    Dist (Nat → Rec) :=
  (draws ysLaw [] 32).bind fun ys => (D fun a => K.pairOf sb (ys a)).bind fun o =>
    prodF (fun a => if void a then .pure .done else K.post sb A t R f (xa a) (ys a) (o a)) (fun _ => .done) (List.range 32)
noncomputable def simLaws (H : Sims) (t : Vq) : Laws := ⟨H.simW, fun _ => H.simB, fun R f => K.records sb A t (fun _ => H.sim R f) R f⟩
/-- Only a call of H at a point without a value goes to the oracle. -/
noncomputable def serve (sd tt : Nat → Nat) (D : Laws) (σ : Flat Rec) : Call → Prog Bytes Y (Ans × Flat Rec)
  | .hash x => match look σ.tbl x with
    | some y => .ret (.y y, σ)
    | none => .ask x fun y => .ret (.y y, { σ with tbl := (x, y) :: σ.tbl })
  | q => .coin (K.stepR sb A sd tt D σ q) .ret
end Layer
end Lighter
