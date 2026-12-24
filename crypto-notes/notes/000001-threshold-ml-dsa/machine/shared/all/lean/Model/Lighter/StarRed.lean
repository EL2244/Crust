import Model.Lighter.StarDef
import Model.Lighter.RedDef
import Model.Lighter.ForgeDef
/-! From phases to the functionality without them (read for running time). Sample opens, tests and releases each nonce at once, on a
string μ of its own. A phase plants the values so obtained at its live places and fresh values at the others. -/
namespace Lighter
open Skel Sig E2E Classical

/-- What is kept of a nonce: w, the 32 values of H, the scalars and the output. -/
structure Got where
  w : Vq
  ys : List Y
  v : Nat × Nat
  o : Option (Bool × Vq)
/-- The unspent nonces by place. -/
abbrev Pool (N : Type) := List ((Nat × Nat) × N)
def takeAll {N : Type} : List (Nat × Nat) → Pool N → Option (List N × Pool N)
  | [], p => some ([], p)
  | j :: l, p => (p.lookup j).bind fun n => (takeAll l (p.filter (·.1 ≠ j))).map fun r => (n :: r.1, r.2)
/-- A phase: the scalars, the output and the nonces that return. -/
inductive Ph
  | fixed (v : List (Nat × Nat)) (o : Option (Nat × Bool × Vq)) (back : Pool Got)
  | tested (o : Option (Nat × Bool × Vq)) (back : Pool Got)
  | done
structure PS (N P : Type) where
  low : St
  blocks : Nat
  pool : Pool N
  phases : List P
def PS.init {N P : Type} : PS N P := ⟨⟨[], [], 0, []⟩, 0, [], []⟩
structure Played where
  ds : List Y
  tbl : Table Bytes Y
  ok : Bool
  v : List (Nat × Nat)
  o : Option (Nat × Bool × Vq)
  back : Pool Got
/-- The first 55 bytes of y, then the number n. -/
def muAt (y : Y) (n : Nat) : Y := fun i => if i.val < 55 then y i else Fin.ofNat 256 (n / 256 ^ (i.val - 55))
def askAll : List Bytes → Prog Call Ans (List Y)
  | [] => .ret []
  | x :: l => (hashC x).bind fun y => (askAll l).map (y :: ·)
def inTurn {α β : Type} (f : α → Prog Call Ans β) : List α → Prog Call Ans (List β)
  | [] => .ret []
  | a :: l => (f a).bind fun b => (inTurn f l).map (b :: ·)
noncomputable def fresh : Dist (List Y × Nat × Nat) := ysLaw.bind fun ys => (unifNat 𝐩ₙ).bind fun v => (unifNat 𝐩ₙ).map fun v' => (ys, v, v')

namespace Layer
variable (K : Layer) (sb : Ball) (A : Mat)
noncomputable def pointsAt (μ : Y) (w : Vq) (d : Y) : List Bytes := K.points A μ fun i => w i + if i < K.k then K.mul A (polysQ (dvec d)) i else 0
/-- The places of a phase from number j on. The run stops if H has a value at one of the points. -/
noncomputable def play (μ : Y) : Bool → Nat → List (Pos × Got) → Table Bytes Y → Dist Played
  | _, _, [], τ => .pure ⟨[], τ, true, [], none, []⟩
  | live, j, (p, g) :: l, τ => (Dist.unif (MM.univ Y)).bind fun d =>
    let pts := K.pointsAt A μ (fun i => g.w i + p.2.2 i) d
    if pts.any fun x => (look τ x).isSome then .zero else (if live then .pure (g.ys, g.v) else fresh).bind fun u =>
      (play μ (live && g.o.isNone) (j + 1) l (plant pts u.1 τ)).map fun r =>
        ⟨d :: r.ds, r.tbl, (K.select sb u.1).isSome && r.ok, u.2 :: r.v, if live && g.o.isSome then g.o.map (j, ·) else r.o,
          if live then r.back else ((p.1, p.2.1), g) :: r.back⟩
/-- Phase, Test and Release on the kept values. -/
noncomputable def inner (σ : PS Got Ph) : CallS → Dist (AnsS × PS Got Ph)
  | .phase μ l => match takeAll (l.map fun p => (p.1, p.2.1)) σ.pool with
    | some (gs, pool) => if 1 ≤ l.length ∧ l.length ≤ 20 then (K.play sb A μ true 0 (l.zip gs) σ.low.tbl).map fun r =>
        (.offsets r.ds, ⟨{ σ.low with tbl := r.tbl, used := μ :: σ.low.used }, σ.blocks, pool,
          σ.phases ++ [if r.ok then .fixed r.v r.o r.back else .done]⟩) else .pure (.base .no, σ)
    | none => .pure (.base .no, σ)
  | .test p => .pure (match σ.phases[p]? with
    | some (.fixed v o back) => (.scalars v, { σ with phases := σ.phases.set p (.tested o back) })
    | _ => (.base .no, σ))
  | .release p => .pure (match σ.phases[p]? with
    | some (.tested o back) => (.out o, { σ with pool := back ++ σ.pool, phases := σ.phases.set p .done })
    | _ => (.base .no, σ))
  | .base _ => .pure (.base .no, σ)
/-- Open, the values at the points, Test and Release for nonce a of block i. -/
noncomputable def fetch (y : Y) (i a : Nat) : Prog Call Ans Got := let μ := muAt y (32 * i + a)
  .ask (.opn i a μ fun _ => 0) fun r => match r with
  | .w w => (askAll (K.points A μ fun i => w i + 0)).bind fun ys => match K.select sb ys with
    | none => .ret ⟨w, ys, (0, 0), none⟩
    | some c => .ask (.test i a c) fun r => match r with
      | .scalars v v' => .ask (.release i a) fun r => match r with
        | .out o => .ret ⟨w, ys, (v, v'), o⟩
        | _ => .fail
      | _ => .fail
  | _ => .fail
/-- The answer of Sample and the new state, from the values of 32 nonces. -/
def stock (σ : PS Got Ph) (gs : List Got) : AnsS × PS Got Ph :=
  (.ws fun a => (gs[a]?.map (·.w)).getD fun _ => 0, { σ with blocks := σ.blocks + 1, pool := (gs.zipIdx.map fun g => ((σ.blocks, g.2), g.1)) ++ σ.pool })
/-- ka is the answer of the first call of Key. -/
noncomputable def serveS (ka : Ans) (y : Y) (σ : PS Got Ph) : CallS → Prog Call Ans (AnsS × PS Got Ph)
  | .base (.hash x) => match look σ.low.tbl x with
    | some v => .ret (.base (.y v), σ)
    | none => (hashC x).map fun v => (.base (.y v), { σ with low := { σ.low with tbl := (x, v) :: σ.low.tbl } })
  | .base .key => .ret (if σ.low.stage = 0 then (.base ka, { σ with low := { σ.low with stage := 1 } }) else (.base .no, σ))
  | .base (.convert V) => if σ.low.stage = 1 then .ask (.convert V) fun a => .ret (.base a, { σ with low := { σ.low with stage := 2 } })
      else .ret (.base .no, σ)
  | .base (.sample row f xa _) => .ask (.sample row f xa fun _ => false) fun a => match a with
    | .yes => (inTurn (K.fetch sb A y σ.blocks) (List.range 32)).map (stock σ)
    | _ => .ret (.base .no, σ)
  | q => .coin (K.inner sb A σ q) .ret
noncomputable def toLow (T : AdvS) : Adv := fun xa sb => .ask .key fun a => match a with
  | .key sd _ _ => .coin (Dist.unif (MM.univ Y)) fun y => ((T xa sb).via (K.serveS sb (xa (K.rho sd)) a y) .init).map Prod.fst
  | _ => .fail
end Layer
end Lighter
