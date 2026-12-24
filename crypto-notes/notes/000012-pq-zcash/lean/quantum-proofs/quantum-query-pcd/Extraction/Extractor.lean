import CompressedOracle.Core
import LowDegreePcd.ConcreteSimulator
import LowDegreePcd.CellRemainingClauses
/-! The game of Theorem 13: the hypotheses, the reader of the database, the DAG and the simulator's requests. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
/-- equality of cell names is decided as in the files on cells of any type -/
instance (priority := high) cellEq {W : Type} : DecidableEq (Option W) := fun a b => Classical.propDecidable (a = b)
/-- p is a path of slots that may start at a point of type t -/
def TyPath (M : Fmt1 W Ty Sym Y Dig) : Ty → List Ty → Prop
  | _, [] => True
  | t, a :: p => (∃ w, M.ty w = t ∧ M.slot w a ≠ none) ∧ TyPath M a p
/-- A compiled scheme Z, which holds (H1) and (H2), over the oracle π, with (H3) and the application's types App. -/
structure Sys (F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type) [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
    [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C] where
  Z : PCDBlocks F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N
  H : Z.Reads
  π : Pic (Φ →ₗ[F] Y) Cu Y C Pt
  bits : W ↪ Cu
  r_eq : ∀ f w, π.r f (bits w) = f (Z.Lc.e w)
  van_iff : ∀ J g, g ∈ π.van J ↔ ∀ z ∈ J, g (Z.Lc.ev z) = 0
  far : ∀ J w, bits w ∈ π.R' J → w ∈ Z.Lc.R' J
  App : W → Prop
  app_hd : ∀ w, App (Z.hd w) ↔ App w
  /-- a round cell consists of its blocks, and block i0 is the head -/
  i0 : Blk
  blk0 : ∀ a, Z.M.Round a → Z.blk i0 a = a
  blks : ∀ a x, Z.M.Round a → Z.hd x = a → ∃ i, Z.blk i a = x
  /-- each type occurs at most once under any point -/
  once : ∀ t p p' a, TyPath Z.M t (p ++ [a]) → TyPath Z.M t (p' ++ [a]) → p = p'
  ixs : N → Ix
  Circ : Ix → St → Wit → Prop
  valid : ∀ f ix x c, Z.O.Valid f ix x c → Circ ix x c ∧ ∀ k ∈ Z.kids x c, Z.O.tru f k.2.1
  /-- (H3): the verifier accepts each child on any table that meets the gate constraints outside App -/
  wired : ∀ x c, Circ (ixs (Z.which x)) x c → ∀ k ∈ Z.kids x c, Z.key k.1 = Z.key x ∧ ∀ q : Db W Y,
    (∀ g ∈ Z.O.gates c, ∀ w, ¬ App w → g.1 = Z.Lc.cube w → ∃ y, q w = some (Z.o w + y) ∧ g.2 y) → Z.Accept q k.1 k.2.1 k.2.2.1 k.2.2.2
  /-- constraints at round cells fix the challenge -/
  pins : ∀ ix x c, Circ ix x c → ∀ g ∈ Z.O.gates c, ∀ a i y y', Z.M.Round a → g.1 = Z.Lc.cube (Z.blk i a) → g.2 y → g.2 y' →
    Z.kp a (Z.o (Z.blk i a) + y) = Z.kp a (Z.o (Z.blk i a) + y')
/-- a claim: statement, accumulator, head of the last cell, and the challenges of its cells -/
abbrev Kid (St Cl W Blk Co : Type) := St × Cl × W × (W → Blk → Co)
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
/-- Cells are named by their heads. App and the cube points outside the format form the cell none. -/
def cl (p : Cu) : Option W := if h : ∃ w, S.bits w = p ∧ ¬ S.App w then some (S.Z.hd h.choose) else none
/-- the cells that are not conjugated: App and the programmed ones -/
def out (_S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C) (lg : Finset W) : Finset (Option W) := insert none (lg.image some)
def raw (D : DB S.cl Y) (w : W) : Option Y := (D (S.cl (S.bits w))).map (· ⟨_, rfl⟩)
/-- the hash values that the database holds outside App -/
def q (D : DB S.cl Y) : Db W Y := fun w => if S.App w then none else (S.raw D w).map (S.Z.o w + ·)
/-- the entry that fills slot t of w, one fixed choice among the matches -/
def seek (D : DB S.cl Y) (w : W) (t : Ty) : Option W :=
  (S.Z.M.slot w t).bind fun d => if h : ∃ w', S.Z.M.Inv (S.q D) t d w' then some h.choose else none
def walk (D : DB S.cl Y) : W → List Ty → Option W
  | w, [] => some w
  | w, t :: p => (S.seek D w t).bind fun w' => walk D w' p
/-- the part of the database that lies under w -/
def under (D : DB S.cl Y) (w : W) : DB S.cl Y := fun i => if ∃ p ≠ [], ∃ w', S.walk D w p = some w' ∧ i = some w' then D i else none
def cv (D : DB S.cl Y) (a : W) : Blk → Co := fun i => S.Z.kp a ((S.q D (S.Z.blk i a)).getD 0)
def parse (U : DB S.cl Y) (a : W) := S.Z.M.parseHeads (S.q U) (S.cv U) a
/-- the transcript read under the round cell a -/
def tau (D : DB S.cl Y) (a : W) := S.parse (S.under D a) a
/-- Φ: the circuit accepts, and the gates in App are true under H -/
def Phi (H : W → Y) (x : St) (c : Wit) : Prop :=
  S.Circ (S.ixs (S.Z.which x)) x c ∧ ∀ g ∈ S.Z.O.gates c, ∀ w, S.App w → g.1 = S.Z.Lc.cube w → g.2 (H w)
/-- The first cell of k was programmed, and k is on the statement that true hashes q0 place under that cell. -/
def Simd (D : DB S.cl Y) (lg : Finset W) (q0 : Db W Y) (k : Kid St Cl W Blk Co) : Prop :=
  ∃ sk, S.Z.M.ChHeads (S.q (S.under D k.2.2.1)) sk ∧ sk.top = k.2.2.1 ∧ sk.first ∈ lg ∧
    ∀ x', S.Z.M.Under q0 (S.H.encx x') sk.first → k.1 = x'
/-- The claim unfolds into a finite DAG. The statement of a node is read under its last cell, an entry of D, and its witness is Ext
of what is read there. -/
inductive Dag (D : DB S.cl Y) (lg : Finset W) (q0 : Db W Y) (H : W → Y) : Kid St Cl W Blk Co → Prop
  | sim {k} : S.Simd D lg q0 k → Dag D lg q0 H k
  | node {k} (p) : S.q D k.2.2.1 ≠ none → S.tau D k.2.2.1 = some p → S.H.stmt p = (k.1, k.2.1) → S.Phi H k.1 (S.Z.O.Ext p) →
      (∀ k' ∈ S.Z.kids k.1 (S.Z.O.Ext p), Dag D lg q0 H k') → Dag D lg q0 H k
/-- the values of f at the points J and the cube points T -/
def tbl (f : Φ →ₗ[F] Y) (J : Finset Pt) (T : Finset Cu) : (Pt → Option Y) × (Cu → Option Y) :=
  (fun z => if z ∈ J then some (f (S.Z.Lc.ev z)) else none, fun p => if p ∈ T then some (S.π.r f p) else none)
/-- the last step: a classical call, whose answers are copied -/
def call {M : Type} (J : M → Finset Pt) (T : M → Finset Cu) (f : Φ →ₗ[F] Y) :
    Matrix (M × (Pt → Option Y) × (Cu → Option Y)) M ℂ := fun m' m => if m' = (m, S.tbl f (J m) (T m)) then 1 else 0
def q0 (a : Cu → Option Y) : Db W Y := fun w => if S.App w then none else (a (S.bits w)).map (S.Z.o w + ·)
/-- the answers a make the verifier accept k under the honest index -/
def Accepted (J : Finset Pt) (T : Finset Cu) (a : (Pt → Option Y) × (Cu → Option Y)) (k : Kid St Cl W Blk Co) : Prop :=
  S.Z.Accept (S.q0 a.2) k.1 k.2.1 k.2.2.1 k.2.2.2 ∧ S.Z.Indexed (S.q0 a.2) S.ixs (S.Z.key k.1) ∧
    ∀ f, S.tbl f J T = a → S.Z.O.tru f k.2.1
/-- the heads of the cells that the database holds outside App -/
def entries [Fintype W] (D : DB S.cl Y) : Finset W := univ.filter fun w => S.Z.hd w = w ∧ S.q D w ≠ none
/-- The state that the extractor measures: the last call, then the compressed picture. -/
def final [Fintype W] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)] {M : Type} [Fintype M] (log : M → Finset W) (J : M → Finset Pt)
    (T : M → Finset Cu) (v : QueryPcd.Ix C S.cl Y M → ℂ) :=
  S.π.comp (fun m => S.out (log m.1)) *ᵥ (S.π.hat (S.call J T) *ᵥ v)
/-- An accepted claim does not unfold under the values on App, or the database has more than n entries. -/
def Fails [Fintype W] {M : Type} (log : M → Finset W) (J : M → Finset Pt) (T : M → Finset Cu)
    (claims : M × (Pt → Option Y) × (Cu → Option Y) → List (Kid St Cl W Blk Co)) (n : ℕ)
    (x : QueryPcd.Ix C S.cl Y (M × (Pt → Option Y) × (Cu → Option Y))) : Prop :=
  (∃ k ∈ claims x.2.2, S.Accepted (J x.2.2.1) (T x.2.2.1) x.2.2.2 k ∧
    ¬ S.Dag x.2.1 (log x.2.2.1) (S.q0 x.2.2.2.2) (fun w => tab x.2.1 (S.bits w)) k) ∨ n < #(S.entries x.2.1)
/-- the probability that extraction fails -/
def risk [Fintype W] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)] {M : Type} [Fintype M] (log : M → Finset W) (J : M → Finset Pt)
    (T : M → Finset Cu) (claims : M × (Pt → Option Y) × (Cu → Option Y) → List (Kid St Cl W Blk Co)) (n : ℕ)
    (v : QueryPcd.Ix C S.cl Y M → ℂ) : ℝ := nn (cut (S.Fails log J T claims n) (S.final log J T v))
/-- x has a finite tree of witnesses that satisfy Φ under H -/
inductive Holds (H : W → Y) : St → Prop
  | mk {x} (c) : S.Phi H x c → (∀ k ∈ S.Z.kids x c, Holds H k.1) → Holds H x

/-- A request to the simulator: len round cells, tries included. Cell k holds a digest d, the nonce if prev k is none and
otherwise the digest drawn for cell prev k. Its challenges are those of coin k. -/
structure Ask (κ : ℕ) where
  len : ℕ
  cell : Fin κ → Dig → W
  prev : Fin κ → Option (Fin κ)
  coin : Fin κ → Blk → Y
  round : ∀ k d, S.Z.M.Round (cell k d) ∧ ¬ S.App (cell k d)
  inj : ∀ k d k' d', k.1 < len → k'.1 < len → cell k d = cell k' d' → k = k' ∧ d = d'
  first : ∀ k d, prev k = none → S.Z.M.kind (cell k d) = .first
  chain : ∀ k j, prev k = some j → j < k ∧ ∀ d d', S.Z.M.lk (cell k d) = S.Z.M.ty (cell j d') ∧
    S.Z.M.slot (cell k d) (S.Z.M.ty (cell j d')) = some d
variable {S} {κ : ℕ} {Non : Type} (nn : Non → Dig) (a : S.Ask κ)
def Ask.at (ω : Non × (Fin κ → Blk → Y)) (k : Fin κ) : W :=
  a.cell k ((a.prev k).elim (nn ω.1) fun j => S.Z.M.τ (ω.2 j S.i0))
def Ask.heads (ω : Non × (Fin κ → Blk → Y)) : Finset W := (univ.filter fun k : Fin κ => k.1 < a.len).image (a.at nn ω)
/-- The nonce is uniform, and each hash value is uniform given its challenge part. -/
def Ask.req [Fintype Non] (lg : Finset W) : Req S.cl Y (Finset W) (Non × (Fin κ → Blk → Y)) where
  μ ω := (Fintype.card Non : ℝ)⁻¹ * ∏ k, ∏ i, if S.Z.O.kap (ω.2 k i) = S.Z.O.kap (a.coin k i) then
    (#(univ.filter fun y => S.Z.O.kap y = S.Z.O.kap (a.coin k i)) : ℝ)⁻¹ else 0
  X ω := (a.heads nn ω).image some
  y ω _ p := if h : ∃ x : Fin κ × Blk, x.1.1 < a.len ∧ S.bits (S.Z.blk x.2 (a.at nn ω x.1)) = p.1 then
    ω.2 h.choose.1 h.choose.2 - S.Z.o (S.Z.blk h.choose.2 (a.at nn ω h.choose.1)) else 0
  nl ω := lg ∪ a.heads nn ω
variable (S) in
def ok [Fintype Non] (lg : Finset W) (r : Req S.cl Y (Finset W) (Non × (Fin κ → Blk → Y))) (k : ℕ) : Prop :=
  ∃ a : S.Ask κ, r = a.req nn lg ∧ a.len ≤ k
end Sys
end QueryPcd
