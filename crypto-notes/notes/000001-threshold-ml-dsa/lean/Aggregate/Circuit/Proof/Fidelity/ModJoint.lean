import Aggregate.Circuit.Statement.Fidelity.InnerMeaning
import Aggregate.Circuit.Statement.Fidelity.ModRecorder
import Aggregate.Circuit.Statement.Fidelity.OnRows
import Aggregate.Circuit.Statement.Fidelity.RowMeaning
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Paths

open Finset hiding val
open Classical Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Top hiding MachineOk LinksOk Agree PartsOk Forced ForcesStmt
open Aggregate.Iop.Inner (Group Items Tab np Leaving PointClaim)
open Aggregate.Iop.InnerGame (openingQ)

namespace Aggregate.Iop.Mod.Fidelity.Joint

open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K)

def IsDigest (Z : Statement) (cw : List (Lc R)) : Prop :=
  ∃ w : ℕ → K, Words σ cw 10272 w ∧ ∀ y < 10272, Fields.word (Z.l.words y).toNat = w y

variable {P G : Type} (p : Top.Pins) (Y : Parts R P G) (Z : Statement)

def MachineOk (ss : List (Step K)) : Prop :=
  ∀ c0 c1 bits sBits, SpecT X σ (machine X.O p Y c0 c1 bits sBits) fun m r m' =>
    ∀ t, IsRegion σ Z.old t 0 c0 → IsRegion σ Z.old t 1 c1 → IsCount σ Z.old bits sBits →
      ∃ o, Runs X (Z.parts.machine t) ss m o m' ∧ IsBlock φ σ Z.pins.n r.1.l o.link0 ∧
        IsClaim φ σ Z.pins.g₁ (onC2 p r.1) o.onC2 ∧
        List.Forall₂ (IsClaim φ σ Z.pins.g₁) (r.2.c3.map (onC3 p)) (List.ofFn o.onC3) ∧
        (r.2.wires ++ [r.1.omega]).length = 4 ∧ ∀ k : Fin 4,
          IsWire φ σ Z.old.data k.succ ((r.2.wires ++ [r.1.omega]).getD k ⟨[], [], []⟩) (o.wires k)

def LinksOk (ss : List (Step K)) : Prop :=
  ∀ l cw, SpecT X σ (Y.pushLinks l cw) fun m r m' => ∀ l₀, IsBlock φ σ Z.pins.n l l₀ → IsDigest σ Z cw →
    ∃ l₁ a b, Runs X Z.parts.link1 ss m l₁ m' ∧ r.2 = [a, b] ∧
      IsLink X φ σ Z.pins.n 10 a (Y.linkEval r.1 (l.bit ++ l.word)) l₀ ∧
      IsLink X φ σ Z.pins.n 9 b (Y.linkEval r.1 (l.bit ++ l.word)) l₁

structure Agree (p : Top.Pins) (c : Ran.Class) (Z : Statement) : Prop where
  front : p.n = Z.pins.n ∧ p.queries = Z.pins.t ∧ p.capLog = Z.pins.capLog ∧ p.lnc = 9 ∧
    p.lw0 = (292 + np p.n) / 2 ∧ p.lw1 = (144 + np p.n) / 2 ∧
    p.steps = List.replicate ((22 - p.capLog) / 2) 2 ++ List.replicate ((22 - p.capLog) % 2) 1
  nonces : p.gW = 18 ∧ p.gR = Z.pins.gR ∧ p.gSlot = Z.pins.gSlot ∧ p.gPhi = Z.pins.gPhi ∧
    p.gReg = Z.pins.gReg ∧ p.gRound = Z.pins.gRound
  oracles : p.logWords = 13 ∧ p.logMsg = Z.pins.g₁.logMsg ∧ p.kappa = Z.pins.g₁.kappa ∧
    p.clearWords = 10272 ∧ (∀ x ∈ p.vk ++ p.pre, x < 2 ^ 64) ∧
    p.vk.length + p.pre.length + p.pad < 2 ^ 8
  trees : p.innerTag = c.treeTag ∧ p.dl = c.regLeaf ∧ p.dn = c.regNode ∧ p.innerTag < 2 ^ 64 ∧
    ((sizes Z).take 4).map (2 ^ ·.1) = [2 ^ p.capLog, p.cap1, p.cap2, p.cap3]
  clear : p.clearAt = (List.range (Z.M.n + 1 + Z.M.nItems)).map Z.M.clearAt ∧
    p.clearEnd ≤ Z.M.nclear ∧ ∀ x ∈ Z.M.kw, p.clearEnd ≤ x.1
  stack : p.lc = Z.M.lc ∧ p.lmc = Z.M.lmc ∧ p.lm = Z.M.lm ∧ p.lv1 = Z.M.lv1 ∧ p.l3 = Z.M.l3 ∧
    p.ty0 = 8 ∧ p.stack.lty = 4

structure PartsOk (c : Ran.Class) (salt : ℕ → K) (rd : G → List (Opening K) × (ℕ → List K))
    (sm sl sb so : List (Step K)) : Prop where
  machine : MachineOk X φ σ p Y Z sm
  links : LinksOk X φ σ Y Z sl
  weights : ∀ q a ps pj, Spec X σ (Y.linkEval q a ps pj) fun _ => True
  boolean : BooleanOk X φ σ Y Z.old sb
  message : LeavesMessage X σ Y Z.old
  opening : OpeningOk X φ σ Y Z.old c salt rd so

def LinksStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R)
    (Z : Statement), Tied X φ lb → Follows Z.parts.link1 [drawE X φ 1 first] ∧
    ∀ (σ : ℕ → K) (G : Type) (Y : Parts R (Link.Point R) G), 6 ≤ Z.pins.n →
      Y.pushLinks = Link.pushLinks X.O Z.pins.n → Y.linkEval = Link.linkEval X.O →
      LinksOk X φ σ Y Z [drawE X φ 1 first] ∧
        ∀ q a ps pj, Spec X σ (Y.linkEval q a ps pj) fun _ => True

open Aggregate.Iop.Fidelity.Rows (shapeOf machineSteps r1) in
def RowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R)
    (Z : Statement), Tied X φ lb → Z.Fits →
    (∀ (σ : ℕ → K) (P G : Type) (p : Top.Pins) (Y : Parts R P G) (kw0 kw1 : List (ℕ × ℕ)),
      Rows.Agree p Z.old → Rows.Words X Z.M kw0 kw1 →
      Y.draw = Rows.draw X.O (shapeOf Z.M kw0 kw1) → Y.r1 = r1 X.O (shapeOf Z.M kw0 kw1) →
      Y.link = Link.verify X.O Z.M.n → Y.rows = Rows.rows X.O (shapeOf Z.M kw0 kw1) 6 →
      MachineOk X φ σ p Y Z (machineSteps X φ Z.M)) ∧
    ∀ t, Follows (Z.parts.machine t) (machineSteps X φ Z.M)

def ForcesStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R) (σ : ℕ → K)
    (P G : Type) (p : Top.Pins) (Y : Parts R P G) (c : Ran.Class) (salt : ℕ → Lc R)
    (rd : G → List (Opening K) × (ℕ → List K)) (sm sl sb so : List (Step K)) (Cz : ℕ)
    (key : List (ClaimFold.Entry E4)) (digest com bitmap : List (Lc R)),
    let sg := fun l => vk σ (salt l)
    Tied X φ lb → (c.pins, c.tabs) ∈ pinnedClasses → c.ids₁ ⊆ range (2 ^ c.pins.g₀.kappa) →
    c.tag = p.tag → c.pad = p.pad → c.clear = 10272 → c.spare = p.saltWords →
    c.before = p.vk ++ [p.pre.length + (1 + 7 * 2 ^ p.capLog) + 2 ^ p.n / 64 + 8 + p.pad + 10272] ++
      p.pre →
    (∀ bm s cl ρ, let Z := (head c bm s cl).on ρ 0
      Agree p c Z ∧ Stacked Z.old p.stack.mu p.stack.m Cz key ∧
        (Z.Fits → PartsOk X φ σ p Y Z c sg rd sm sl sb so)) →
    Spec X σ (verify X.O salt p Y [] digest com bitmap) fun r =>
      let v := List.map (vk σ)
      let t := runOf X φ σ p rd r.rest
      let claim := MessageClaim.claim p.stack.mu p.stack.m Cz p.n 0 t.left
      (∀ a ∈ com ++ bitmap ++ digest, IsWord σ a) ∧
      (r.claims.map fun a => (a.1.map (val φ σ), val φ σ a.2)) =
        (List.range 5).map (fun i => (List.ofFn (claim i).1, (claim i).2)) ∧
      (r.slot.length = p.n ∧ Fidelity.vals φ σ r.slot = t.left.zo) ∧
      (r.row.length = 20 ∧ Fidelity.vals φ σ r.row = t.left.zc) ∧ val φ σ r.value = t.left.Mv ∧
      Forces X c (innerSteps X φ p sm sl sb so) p.stack.mu p.stack.m Cz key sg (v com)
        (v bitmap) (v digest) t

def FollowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R)
    (p : Top.Pins) (c : Ran.Class) (Z : Statement) (sm sl sb so : List (Step K)) (Row : Type)
    [Inhabited Row] (wd : Row → ℕ → K), Tied X φ lb → Z.Fits → Agree p c Z →
    (∀ t, Follows (Z.parts.machine t) sm) → Follows Z.parts.link1 sl →
    (∀ l₀ l₁ p₁ v₁, Follows (Z.parts.boolean l₀ l₁ p₁ v₁) sb) →
    (∀ a cs (out : List (Leaving E4)), FollowsQ (openingQ wd Ran.e4
      (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ a cs out) so) →
    FollowsQ (InnerGame.innerQ wd Ran.e4 Z) (innerSteps X φ p sm sl sb so)

end Aggregate.Iop.Mod.Fidelity.Joint
