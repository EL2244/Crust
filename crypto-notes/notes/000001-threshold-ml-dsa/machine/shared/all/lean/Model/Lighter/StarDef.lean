import Model.Lighter.Fun
/-! The functionality with public commitments, a fresh late shift for each place of a phase, and reuse of nonces. -/
namespace Lighter
open Skel Sig E2E Classical
open Sig.Assemble (toq)

/-- A place names a block, a nonce and the adversary's part of w. -/
abbrev Pos := Nat × Nat × Vq
inductive CallS
  | base (c : Call)
  | phase (μ : Y) (l : List Pos)
  | test (p : Nat)
  | release (p : Nat)
inductive AnsS
  | base (a : Ans)
  | ws (w : Nat → Vq)
  | offsets (d : List Y)
  | scalars (v : List (Nat × Nat))
  | out (o : Option (Nat × Bool × Vq))
def CallS.isHash : CallS → Nat | .base c => c.isHash | _ => 0
def CallS.isSample : CallS → Nat | .base c => c.isSample | _ => 0
/-- A nonce with its row, ȳ, and whether it is unspent. -/
structure Nonce where
  R : Row
  (x y : Nat → Int)
  free : Bool
/-- A phase: places, nonces and pairs by place; then the outcomes. -/
inductive Phase
  | fixed (l : List ((Nat × Nat) × Nonce × Two))
  | tested (l : List ((Nat × Nat) × Nonce × Two)) (o : List (Option Bool))
  | done
structure StS where
  low : St
  blocks : Nat
  nonce : Nat × Nat → Option Nonce
  phases : List Phase
/-- 512 bits as the polynomials 2 and 3 of a vector. -/
def dvec (d : Y) (n : Nat) : Int := if 512 ≤ n ∧ n < 1024 ∧ ((bytesOf d).getD ((n - 512) / 8) 0).testBit (n % 8) then 1 else 0
def each {α β : Type} (f : α → Dist β) : List α → Dist (List β)
  | [] => .pure []
  | a :: l => (f a).bind fun b => (each f l).map (b :: ·)
def mark (ν : Nat × Nat → Option Nonce) (l : List (Nat × Nat)) (b : Bool) : Nat × Nat → Option Nonce :=
  fun j => if j ∈ l then (ν j).map ({ · with free := b }) else ν j

namespace Layer
variable (K : Layer) (sb : Ball) (A : Mat) (k : Key)
/-- The late shift and the selection for each place. -/
noncomputable def choose (μ : Y) : List Vq → Prog Bytes Y (List (Y × Option Two))
  | [] => .ret []
  | w :: l => .coin (Dist.unif (MM.univ Y)) fun d =>
    let pts := K.points A μ fun i => w i + if i < K.k then K.mul A (polysQ (dvec d)) i else 0
    (hashAll pts).bind fun ys => (choose μ l).map ((d, if pts.Nodup then K.select sb ys else none) :: ·)
/-- **The functionality.** H and Key are those of step. A call that is not listed is refused and changes nothing. -/
noncomputable def stepS (σ : StS) : CallS → Dist (AnsS × StS)
  | .base (.sample row f xa _) => match K.rows[row]? with
    | some R => if 1 ≤ f ∧ f ≤ 63 then R.blockLaw.bind fun x =>
        (prodF (fun a => R.rounded f (R.nonce x a) (xa a)) (fun _ _ => 0) (List.range 32)).map fun y =>
          let ν := fun j : Nat × Nat => if j.1 = σ.blocks ∧ j.2 < 32 then some ⟨R, R.nonce x j.2, y j.2, true⟩ else σ.nonce j
          (.ws fun a => if a < 32 then K.abar A (y a) else fun _ => 0, { σ with blocks := σ.blocks + 1, nonce := ν })
      else .pure (.base .no, σ)
    | none => .pure (.base .no, σ)
  | .base c => (K.step sb A k σ.low c).map fun r => (.base r.1, { σ with low := r.2 })
  | .phase μ l => let js := l.map fun p => (p.1, p.2.1)
    match js.mapM σ.nonce with
    | some ns => if 1 ≤ l.length ∧ l.length ≤ 20 ∧ js.Nodup ∧ ns.all (·.free) then
        ((K.choose sb A μ ((l.zip ns).map fun p i => K.abar A p.2.y i + p.1.2.2 i)).run (lazy (MM.univ Y)) σ.low.tbl).map fun r =>
          let φ : Phase := match r.1.mapM (·.2) with | some cs => .fixed (js.zip (ns.zip cs)) | none => .done
          (.offsets (r.1.map (·.1)), ⟨{ σ.low with tbl := r.2, used := μ :: σ.low.used }, σ.blocks, mark σ.nonce js false, σ.phases ++ [φ]⟩)
      else .pure (.base .no, σ)
    | none => .pure (.base .no, σ)
  | .test p => match σ.phases[p]? with
    | some (.fixed l) => (each (fun e => e.2.1.R.trial (e.2.1.R.expo k.s e.2.1.x e.2.2.1) (e.2.1.R.expo k.s e.2.1.x e.2.2.2)) l).map fun r =>
        (.scalars (r.map (·.1)), { σ with phases := σ.phases.set p (.tested l (r.map (·.2))) })
    | _ => .pure (.base .no, σ)
  | .release p => match σ.phases[p]? with
    | some (.tested l o) => let j := o.findIdx (·.isSome)
      .pure (.out ((l[j]?).bind fun e => (o.getD j none).map fun s => (j, s, fun i => if i < K.l then
          polysQ e.2.1.y i + toq (if s then e.2.2.2 else e.2.2.1) * polysQ k.s i else 0)),
        { σ with nonce := mark σ.nonce ((l.drop (j + 1)).map (·.1)) true, phases := σ.phases.set p .done })
    | _ => .pure (.base .no, σ)

abbrev AdvS := (Rho → Mat) → Ball → Prog CallS AnsS Sol
end Layer
end Lighter
