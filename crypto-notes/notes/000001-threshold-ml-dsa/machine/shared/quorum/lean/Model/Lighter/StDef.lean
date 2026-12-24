import Model.Lighter.StarRed
import Model.Lighter.Offs
import Model.Lighter.GaDef
import Model.Lighter.Lin
/-! The games between the functionality with phases and the functionality without them. -/
namespace Lighter
open Skel Sig E2E Classical
abbrev Ent := (Nat × Nat) × Nonce × Two
/-- x starts with the first 55 bytes of y. -/
def Pre55 (y : Y) (x : Bytes) : Prop := x.take 55 = (bytesOf y).take 55
/-- The nonces that return. -/
def backOf (l : List Ent) (o : List (Option Bool)) : Pool Nonce := (l.drop (o.findIdx (·.isSome) + 1)).map fun e => (e.1, e.2.1)
namespace Layer
variable (K : Layer) (sb : Ball) (A : Mat) (k : Key)
/-- A string is a candidate for at most one late shift d, and the candidates of one w are distinct. -/
def Uniq : Prop := ∀ (w : Vq) (d d' : Y) ν ν', ν < 2 ^ 15 → ν' < 2 ^ 15 →
  (∀ n, n < K.d2 → K.cand A (fun i => w i + if i < K.k then K.mul A (polysQ (dvec d)) i else 0) ν n
    = K.cand A (fun i => w i + if i < K.k then K.mul A (polysQ (dvec d')) i else 0) ν' n) → d = d'
def Apart : Prop := ∀ (w : Vq) ν ν', ν < 2 ^ 15 → ν' < 2 ^ 15 → (∀ n, n < K.d2 → K.cand A w ν n = K.cand A w ν' n) → ν = ν'
def resOf (l : List Ent) (o : List (Option Bool)) : Option (Nat × Bool × Vq) := let j := o.findIdx (·.isSome)
  (l[j]?).bind fun e => (K.outOf k.s e.2.1.y e.2.2 (o.getD j none)).map (j, ·)
def trialOf (e : Ent) : Dist ((Nat × Nat) × Option Bool) := e.2.1.R.trial (e.2.1.R.expo k.s e.2.1.x e.2.2.1) (e.2.1.R.expo k.s e.2.1.x e.2.2.2)
/-- Fresh values at all points, or a stop. -/
noncomputable def chooseP (μ : Y) : List Vq → Table Bytes Y → Dist (List (Y × Option Two) × Table Bytes Y)
  | [], τ => .pure ([], τ)
  | w :: l, τ => (Dist.unif (MM.univ Y)).bind fun d =>
    if (K.pointsAt A μ w d).any fun x => (look τ x).isSome then .zero else ysLaw.bind fun ys =>
      (chooseP μ l (plant (K.pointsAt A μ w d) ys τ)).map fun r => ((d, K.select sb ys) :: r.1, r.2)
/-- The functionality on a pool of unspent nonces. With re, phases plant or stop, and Sample stops after 2^61 blocks. -/
noncomputable def stepP (re : Bool) (σ : PS Nonce Phase) : CallS → Dist (AnsS × PS Nonce Phase)
  | .base (.sample row f xa _) => match K.rows[row]? with
    | some R => if 1 ≤ f ∧ f ≤ 63 then (if re ∧ 2 ^ 61 ≤ σ.blocks then .zero else R.blockLaw.bind fun x =>
        (prodF (fun a => R.rounded f (R.nonce x a) (xa a)) (fun _ _ => 0) (List.range 32)).map fun y =>
          let new : Pool Nonce := (List.range 32).map fun a => ((σ.blocks, a), ⟨R, R.nonce x a, y a, true⟩)
          (.ws fun a => if a < 32 then K.abar A (y a) else fun _ => 0, { σ with blocks := σ.blocks + 1, pool := new ++ σ.pool }))
      else .pure (.base .no, σ)
    | none => .pure (.base .no, σ)
  | .base c => (K.step sb A k σ.low c).map fun r => (.base r.1, { σ with low := r.2 })
  | .phase μ l => let js := l.map fun p => (p.1, p.2.1)
    match takeAll js σ.pool with
    | some (ns, pool) => if 1 ≤ l.length ∧ l.length ≤ 20 then
        let ws : List Vq := (l.zip ns).map fun p i => K.abar A p.2.y i + p.1.2.2 i
        (if re then K.chooseP sb A μ ws σ.low.tbl else (K.choose sb A μ ws).run (lazy (MM.univ Y)) σ.low.tbl).map fun r =>
          let φ : Phase := match r.1.mapM (·.2) with | some cs => .fixed (js.zip (ns.zip cs)) | none => .done
          (.offsets (r.1.map (·.1)), ⟨{ σ.low with tbl := r.2, used := μ :: σ.low.used }, σ.blocks, pool, σ.phases ++ [φ]⟩)
      else .pure (.base .no, σ)
    | none => .pure (.base .no, σ)
  | .test p => match σ.phases[p]? with
    | some (.fixed l) => (each (trialOf k) l).map fun r => (.scalars (r.map (·.1)), { σ with phases := σ.phases.set p (.tested l (r.map (·.2))) })
    | _ => .pure (.base .no, σ)
  | .release p => match σ.phases[p]? with
    | some (.tested l o) => .pure (.out (K.resOf k l o), { σ with pool := backOf l o ++ σ.pool, phases := σ.phases.set p .done })
    | _ => .pure (.base .no, σ)
/-- The values that are kept of a nonce. -/
noncomputable def gotOf (n : Nonce) : Dist Got := ysLaw.bind fun ys => match K.select sb ys with
  | none => .pure ⟨K.abar A n.y, ys, (0, 0), none⟩
  | some c => (trialOf k ((0, 0), n, c)).map fun r => ⟨K.abar A n.y, ys, r.1, K.outOf k.s n.y c r.2⟩
noncomputable def smpS (R : Row) (f : Nat) (xa : Nat → Nat → Int) : Dist (List Got) := R.blockLaw.bind fun x =>
  each (fun a => (R.rounded f (R.nonce x a) (xa a)).bind fun y => K.gotOf sb A k ⟨R, R.nonce x a, y, true⟩) (List.range 32)
/-- The game on kept values. With some y, a call of H on a string that starts as y stops the run. -/
noncomputable def stepK (oy : Option Y) (σ : PS Got Ph) : CallS → Dist (AnsS × PS Got Ph)
  | .base (.sample row f xa _) => match K.rows[row]? with
    | some R => if 1 ≤ f ∧ f ≤ 63 then (if 2 ^ 61 ≤ σ.blocks then .zero else (K.smpS sb A k R f xa).map (stock σ)) else .pure (.base .no, σ)
    | none => .pure (.base .no, σ)
  | .base c => if ∃ y x, oy = some y ∧ c = .hash x ∧ Pre55 y x then .zero else
      (K.step sb A k σ.low c).map fun r => (.base r.1, { σ with low := r.2 })
  | q => K.inner sb A σ q
noncomputable def finS (ζ : Int) (x : Sol) (σ : St) : Rat := K.fin sb A ζ (K.abar A k.s) x σ.tbl σ.used
noncomputable def winS0 (ζ : Int) (T : Prog CallS AnsS Sol) : Rat :=
  (T.run (K.stepS sb A k) ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩).E fun r => K.finS sb A k ζ r.1 r.2.low
noncomputable def winP (re : Bool) (ζ : Int) (T : Prog CallS AnsS Sol) : Rat :=
  (T.run (K.stepP sb A k re) .init).E fun r => K.finS sb A k ζ r.1 r.2.low
noncomputable def winK (oy : Option Y) (ζ : Int) (T : Prog CallS AnsS Sol) : Rat :=
  (T.run (K.stepK sb A k oy) .init).E fun r => if ∃ y, oy = some y ∧ Pre55 y (bytesOf r.1.μ) then 0 else K.finS sb A k ζ r.1 r.2.low
/-- The first answer of Key, and the value of the simulation on the functionality without phases. -/
def keyAns' : Ans := .key k.sd (K.tt A k) fun n => if n < K.d then k.s n - k.w n else 0
noncomputable def winLow (y : Y) (ζ : Int) (T : Prog CallS AnsS Sol) : Rat :=
  ((T.via (K.serveS sb A (K.keyAns' A k) y) .init).run (K.step sb A k) ⟨[], [], 1, []⟩).E fun r => K.finS sb A k ζ r.1.1 r.2
end Layer
end Lighter
