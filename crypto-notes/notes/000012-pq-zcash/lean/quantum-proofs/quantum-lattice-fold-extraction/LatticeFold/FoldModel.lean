import LatticeFold.ShortGame
import LatticeFold.ViewGame
import LatticeFold.Amplify
/-! The protocol, the prover, the extractor and the reductions of the extraction theorem. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical

/-- The finite sets of a protocol with r + 1 rounds and k columns: statements, digests, full preimages, the ring and
its modules of responses, commitments and claims, seeds, classes, work bits (with the value o0 for all zero), and the
part Z of a cell that only the earlier rounds read. -/
structure Sets where
  (r k : ℕ)
  (St Dg Msg Rg Zm Cm Ym Ω Cl O Z : Type)
  [fSt : Fintype St] [fDg : Fintype Dg] [fMsg : Fintype Msg] [fRg : Fintype Rg] [fZm : Fintype Zm] [fCm : Fintype Cm]
  [fΩ : Fintype Ω] [fO : Fintype O] [fZ : Fintype Z] [nΩ : Nonempty Ω] [nZ : Nonempty Z]
  [cRg : CommRing Rg] [aZm : AddCommGroup Zm] [aCm : AddCommGroup Cm] [aYm : AddCommGroup Ym]
  [mZm : Module Rg Zm] [mCm : Module Rg Cm] [mYm : Module Rg Ym]
  o0 : O
attribute [instance] Sets.fSt Sets.fDg Sets.fMsg Sets.fRg Sets.fZm Sets.fCm Sets.fΩ Sets.fO Sets.fZ Sets.nΩ Sets.nZ Sets.cRg
  Sets.aZm Sets.aCm Sets.aYm Sets.mZm Sets.mCm Sets.mYm

namespace Sets
variable (𝕊 : Sets)
/-- The value of a cell. The last round reads the work bits and the k seeds. -/
def Val := 𝕊.Z × 𝕊.O × (Fin 𝕊.k → 𝕊.Ω)
/-- The statement and the digests. -/
abbrev Head := 𝕊.St × (Fin (𝕊.r + 1) → 𝕊.Dg)
abbrev Msgs := Fin (𝕊.r + 1) → 𝕊.Msg
/-- A proof: statement and digests, full preimages, response. -/
abbrev Prf := 𝕊.Head × 𝕊.Msgs × 𝕊.Zm
def Pt := Fin (𝕊.r + 1) × 𝕊.St × (Fin (𝕊.r + 1) → Option 𝕊.Dg)
instance : Fintype 𝕊.Val := inferInstanceAs (Fintype (_ × _))
instance : Fintype 𝕊.Pt := inferInstanceAs (Fintype (_ × _))
instance : DecidableEq 𝕊.Val := Classical.decEq _
instance : DecidableEq 𝕊.Pt := Classical.decEq _
instance : Nonempty 𝕊.Val := ⟨(Classical.arbitrary _, 𝕊.o0, fun _ => Classical.arbitrary _)⟩
variable {𝕊}
/-- The point of round j: the round, the statement and the digests so far. -/
def pt (j : Fin (𝕊.r + 1)) (y : 𝕊.Head) : 𝕊.Pt := (j, y.1, fun i => if i ≤ j then some (y.2 i) else none)
/-- The challenges that the table g gives. -/
def chal (y : 𝕊.Head) (g : 𝕊.Pt → 𝕊.Val) : Fin (𝕊.r + 1) → 𝕊.Val := fun j => g (pt j y)
/-- The part (o, ω_j) of a cell, and the cell with that part replaced. -/
def get (j : Fin 𝕊.k) (v : 𝕊.Val) : 𝕊.O × 𝕊.Ω := (v.2.1, v.2.2 j)
def put (j : Fin 𝕊.k) (v : 𝕊.Val) (s : 𝕊.O × 𝕊.Ω) : 𝕊.Val := (v.1, s.1, Function.update v.2.2 j s.2)
end Sets
open Sets

/-- A protocol under one key. -/
structure Proto (𝕊 : Sets) (μ0 : ℝ) (ε : Fin 𝕊.r → ℝ) where
  valid : Fin (𝕊.r + 1) → 𝕊.Dg → 𝕊.Msg → Prop
  /-- the seed is not sent to ⊥ -/
  ok : 𝕊.Ω → Prop
  ch : 𝕊.Ω → 𝕊.Rg
  cls : 𝕊.Ω → 𝕊.Cl
  small : ∀ n, ((univ.filter fun ω => ok ω ∧ cls ω = n).card : ℝ) ≤ μ0 * Fintype.card 𝕊.Ω
  Com : 𝕊.Zm →ₗ[𝕊.Rg] 𝕊.Cm
  U : 𝕊.Msg → Fin 𝕊.k → 𝕊.Cm
  U0 : 𝕊.Msg → 𝕊.Cm
  Y : 𝕊.Msg → Fin 𝕊.k → 𝕊.Ym
  Y0 : 𝕊.Msg → 𝕊.Ym
  Ev : 𝕊.St → 𝕊.Msg → (Fin 𝕊.r → 𝕊.Val) → 𝕊.Zm →ₗ[𝕊.Rg] 𝕊.Ym
  Vis : 𝕊.St → 𝕊.Msgs → (Fin 𝕊.r → 𝕊.Val) → Prop
  Vl : 𝕊.Zm → (Fin 𝕊.k → 𝕊.Rg) → Prop
  Op : 𝕊.Zm × 𝕊.Rg → Prop
  unit : ∀ o, Op o → IsUnit o.2
  forks : ∀ z z' (ω : Fin 𝕊.k → 𝕊.Ω) j ω', ok (ω j) → ok ω' → cls (ω j) ≠ cls ω' → Vl z (fun i => ch (ω i)) →
    Vl z' (fun i => ch (Function.update ω j ω' i)) → Op (z - z', ch (ω j) - ch ω')
  Wit : 𝕊.St → 𝕊.Msg → (Fin 𝕊.k → 𝕊.Zm) → Prop
  Bad : Fin 𝕊.r → 𝕊.St → 𝕊.Msgs → (Fin 𝕊.r → 𝕊.Val) → (Fin 𝕊.k → 𝕊.Zm) → Finset 𝕊.Val
  past : ∀ j x M M' ρ ρ' W, (∀ i ≤ j.castSucc, M i = M' i) → (∀ i < j, ρ i = ρ' i) → Bad j x M ρ W = Bad j x M' ρ' W
  sparse : ∀ j x M ρ W, ¬ Wit x (M 0) W → ((Bad j x M ρ W).card : ℝ) ≤ ε j * Fintype.card 𝕊.Val
  lucky : ∀ x M ρ W, ¬ Wit x (M 0) W → Vis x M ρ →
    (∀ i, Com (W i) = U (M 0) i ∧ Ev x (M 0) ρ (W i) = Y (M (Fin.last _)) i) → ∃ j, ρ j ∈ Bad j x M ρ W

variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
namespace Proto
variable (P : Proto 𝕊 μ0 ε)
/-- The challenges c_i. -/
def c (v : 𝕊.Val) : Fin 𝕊.k → 𝕊.Rg := fun i => P.ch (v.2.2 i)
/-- U* = U₀ + Σ c_i U_i. -/
def star (M : 𝕊.Msgs) (v : 𝕊.Val) : 𝕊.Cm := P.U0 (M (Fin.last _)) + ∑ i, P.c v i • P.U (M 0) i
/-- The verifier, on the proof a and the challenges ρ. -/
def Acc (a : 𝕊.Prf) (ρ : Fin (𝕊.r + 1) → 𝕊.Val) : Prop :=
  (∀ j, P.valid j (a.1.2 j) (a.2.1 j)) ∧ (ρ (Fin.last _)).2.1 = 𝕊.o0 ∧ (∀ i, P.ok ((ρ (Fin.last _)).2.2 i)) ∧
    P.Vis a.1.1 a.2.1 (Fin.init ρ) ∧ P.Vl a.2.2 (P.c (ρ (Fin.last _))) ∧ P.Com a.2.2 = P.star a.2.1 (ρ (Fin.last _)) ∧
    P.Ev a.1.1 (a.2.1 0) (Fin.init ρ) a.2.2
      = P.Y0 (a.2.1 (Fin.last _)) + ∑ i, P.c (ρ (Fin.last _)) i • P.Y (a.2.1 (Fin.last _)) i
/-- The valid values of the game on responses, and of the view game. -/
def validZ (l : 𝕊.Cm × (Fin 𝕊.k → 𝕊.Rg)) (z : 𝕊.Zm) : Prop := P.Vl z l.2 ∧ P.Com z = l.1
def opens (u : 𝕊.Cm) (o : 𝕊.Zm × 𝕊.Rg) : Prop := P.Op o ∧ P.Com o.1 = o.2 • u
/-- The pair m holds another valid full preimage of the first or of the last digest of a. -/
def Collide (a : 𝕊.Prf) (m : 𝕊.Msg × 𝕊.Msg) : Prop :=
  (P.valid 0 (a.1.2 0) (a.2.1 0) ∧ P.valid 0 (a.1.2 0) m.1 ∧ m.1 ≠ a.2.1 0) ∨
    (P.valid (Fin.last _) (a.1.2 (Fin.last _)) (a.2.1 (Fin.last _)) ∧ P.valid (Fin.last _) (a.1.2 (Fin.last _)) m.2 ∧
      m.2 ≠ a.2.1 (Fin.last _))
end Proto
/-- The view of a pair. -/
def viewOf (o : 𝕊.Zm × 𝕊.Rg) : 𝕊.Zm := Ring.inverse o.2 • o.1

section seq
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X Lb : Type}
/-- Apply f 0, then f 1, and so on. -/
def seq : {n : ℕ} → (Fin n → E →ₗ[ℂ] E) → E →ₗ[ℂ] E
  | 0, _ => 1
  | _ + 1, f => seq (Fin.tail f) * f 0
/-- Make the measurements in order: stop with the output m on C j m, go on after P j, and stop otherwise. -/
def finder [Fintype X] : {n : ℕ} → (Fin n → E →ₗ[ℂ] E) → (Fin n → X → E →ₗ[ℂ] E) → Prog E E X
  | 0, _, _ => Prog.stop
  | _ + 1, P, C => (Prog.meas id (C 0)).add ((Prog.one () (P 0)).bind fun _ => finder (Fin.tail P) (Fin.tail C))
/-- The adversary in the view game: measure P j, end with the effect T₀ on rejection, send the label u j and the
register B j otherwise, and end with T₁ after the last column. -/
def viewer (T₀ T₁ : E →ₗ[ℂ] E) : {n : ℕ} → (Fin n → E →ₗ[ℂ] E) → (Fin n → Lb) → (Fin n → X → E →ₗ[ℂ] E) → Adv E X Lb n
  | 0, _, _, _ => .done T₁
  | _ + 1, P, u, B => .move Bool inferInstance (fun b => if b then P 0 else 1 - P 0) (fun b => if b then some (u 0) else none)
      (fun _ => B 0) fun b => if b then viewer T₀ T₁ (Fin.tail P) (Fin.tail u) (Fin.tail B) else .done T₀
end seq

/-- A protocol, a prover with its output map and the predicate Φ, and the thresholds and errors of the two
amplifications: (τ₀, β₀) for the freshness tests and (τ₁, β₁) for the forks. -/
structure Run (𝕊 : Sets) (μ0 : ℝ) (ε : Fin 𝕊.r → ℝ) (A : Type) [Fintype A] where
  P : Proto 𝕊 μ0 ε
  𝒜 : QuantumRewinding.Adv A 𝕊.Pt 𝕊.Val
  out : A → 𝕊.Prf
  Φ : A → Prop
  (τ0 β0 τ1 β1 : ℝ)

namespace Run
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)
abbrev Bs (_ : Run 𝕊 μ0 ε A) := Bas A 𝕊.Pt 𝕊.Val
/-- The prover's registers and the oracle's table. -/
abbrev S0 (_ : Run 𝕊 μ0 ε A) := Sp A 𝕊.Pt 𝕊.Val
/-- The ancillas I and K' of a fork. -/
abbrev N := Fin (𝔯.𝒜.q + 1) × (𝕊.O × 𝕊.Ω)
instance : NormedAddCommGroup 𝔯.S0 := PiLp.normedAddCommGroup _ _
instance : InnerProductSpace ℂ 𝔯.S0 := PiLp.innerProductSpace _
instance : FiniteDimensional ℂ 𝔯.S0 := inferInstance
abbrev X := Reg 𝔯.N 𝔯.S0
instance : NormedAddCommGroup 𝔯.X := PiLp.normedAddCommGroup _ _
instance : InnerProductSpace ℂ 𝔯.X := PiLp.innerProductSpace _
instance : FiniteDimensional ℂ 𝔯.X := inferInstance
/-- The target is accepted and Φ holds. -/
def good (b : 𝔯.Bs) : Prop := 𝔯.P.Acc (𝔯.out b.1) (chal (𝔯.out b.1).1 b.2) ∧ 𝔯.Φ b.1
/-- 𝒜_i. -/
def rest (i : ℕ) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0 := At 𝔯.𝒜.U 𝔯.𝒜.O 𝔯.𝒜.q i
/-- Π_y for a point y of round j. -/
def accAt (j : Fin (𝕊.r + 1)) (y : 𝕊.Pt) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0 := pj fun b => 𝔯.good b ∧ pt j (𝔯.out b.1).1 = y

/-- Attach the index register in the uniform state. -/
def idx : 𝔯.S0 →ₗ[ℂ] Reg (Fin (𝔯.𝒜.q + 1)) 𝔯.S0 := col fun _ => (((√(𝔯.𝒜.q + 1))⁻¹ : ℝ) : ℂ) • (1 : 𝔯.S0 →ₗ[ℂ] 𝔯.S0)
/-- Rewind to gate i, ask whether the cell y is uniform, and run forward. -/
def flatAt (y : 𝕊.Pt) : Reg (Fin (𝔯.𝒜.q + 1)) 𝔯.S0 →ₗ[ℂ] Reg (Fin (𝔯.𝒜.q + 1)) 𝔯.S0 :=
  blk fun i => fr (𝔯.rest i) (cell y (avg univ))
/-- F_j, the effect "the freshness test of round j fails": measure the point y, amplify, and see flatAt y reject. -/
def stale (j : Fin 𝕊.r) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0 := ∑ y,
  let W := amp 𝔯.τ0 𝔯.β0 (𝔯.idx ∘ₗ 𝔯.accAt j.castSucc y ∘ₗ 𝔯.idx†) (𝔯.flatAt y) ∘ₗ 𝔯.idx ∘ₗ 𝔯.accAt j.castSucc y
  W† ∘ₗ (1 - 𝔯.flatAt y) ∘ₗ W

/-- A projector that is diagonal in all registers but I. -/
def diag (p : 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop) : 𝔯.X →ₗ[ℂ] 𝔯.X := blk fun n => pj (p n.2)
/-- Attach I in the uniform state and K' in the state |0, +⟩. -/
def anc : 𝔯.S0 →ₗ[ℂ] 𝔯.X := col fun n =>
  (((if n.2.1 = 𝕊.o0 then (√((𝔯.𝒜.q + 1) * Fintype.card 𝕊.Ω))⁻¹ else 0 : ℝ) : ℂ)) • (1 : 𝔯.S0 →ₗ[ℂ] 𝔯.S0)
/-- Run forward from the gate that I names. -/
def fwd : 𝔯.X →ₗ[ℂ] 𝔯.X := blk fun n => 𝔯.rest n.1
/-- The projector on the uniform state of I. -/
def plusI : 𝔯.X →ₗ[ℂ] 𝔯.X where
  toFun ξ := WithLp.toLp 2 fun n => ((𝔯.𝒜.q + 1 : ℂ))⁻¹ • ∑ i, ξ (i, n.2)
  map_add' x y := by ext1 n; simp only [PiLp.add_apply, sum_add_distrib, smul_add]
  map_smul' c x := by ext1 n; simp only [PiLp.smul_apply, ← smul_sum, RingHom.id_apply]; exact smul_comm _ _ _
/-- Exchange K' with the part (o, ω_j) of the cell at the last point of y. -/
def swap (j : Fin 𝕊.k) (y : 𝕊.Head) : 𝔯.X →ₗ[ℂ] 𝔯.X where
  toFun ξ := WithLp.toLp 2 fun n => WithLp.toLp 2 fun b => ξ (n.1, get j (b.2 (pt (Fin.last _) y)))
    (b.1, Function.update b.2 (pt (Fin.last _) y) (put j (b.2 (pt (Fin.last _) y)) n.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- E'_j: the two seeds lie in different classes, I is uniform, and the outputs are accepted at y with the second seed. -/
def second (j : Fin 𝕊.k) (y : 𝕊.Head) : 𝔯.X →ₗ[ℂ] 𝔯.X :=
  (𝔯.diag fun s b => 𝔯.P.cls ((b.2 (pt (Fin.last _) y)).2.2 j) ≠ 𝔯.P.cls s.2) *
    (𝔯.swap j y * ((𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) * 𝔯.plusI) * 𝔯.swap j y)
/-- Run forward with the oracle's answer at the last point taken from K'. -/
def fwd' (j : Fin 𝕊.k) (y : 𝕊.Head) : 𝔯.X →ₗ[ℂ] 𝔯.X := 𝔯.swap j y * 𝔯.fwd * 𝔯.swap j y
/-- Amp_j: rewind, amplify, and run forward with the second seed. -/
def Amp (j : Fin 𝕊.k) (y : 𝕊.Head) : 𝔯.X →ₗ[ℂ] 𝔯.X :=
  𝔯.fwd' j y * amp 𝔯.τ1 𝔯.β1 (𝔯.fwd† ∘ₗ 𝔯.anc ∘ₗ 𝔯.accAt (Fin.last _) (pt (Fin.last _) y) ∘ₗ 𝔯.anc† ∘ₗ 𝔯.fwd)
    ((𝔯.fwd' j y)† * 𝔯.second j y * 𝔯.fwd' j y) * 𝔯.fwd†
/-- Fork column j, check for success and for p, and undo the fork. -/
def fork (j : Fin 𝕊.k) (y : 𝕊.Head) (p : 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop) : 𝔯.X →ₗ[ℂ] 𝔯.X :=
  (𝔯.Amp j y)† * (𝔯.second j y * 𝔯.diag p) * 𝔯.Amp j y
/-- The first and last full preimages in the outputs. -/
def ends (b : 𝔯.Bs) : 𝕊.Msg × 𝕊.Msg := ((𝔯.out b.1).2.1 0, (𝔯.out b.1).2.1 (Fin.last _))
/-- Eq, against the copy a. -/
def Same (a : 𝕊.Prf) (b : 𝔯.Bs) : Prop := 𝔯.ends b = (a.2.1 0, a.2.1 (Fin.last _))
/-- (z − z', c_j − c'_j). -/
def pair (a : 𝕊.Prf) (j : Fin 𝕊.k) (s : 𝕊.O × 𝕊.Ω) (b : 𝔯.Bs) : 𝕊.Zm × 𝕊.Rg :=
  (a.2.2 - (𝔯.out b.1).2.2, 𝔯.P.c (b.2 (pt (Fin.last _) a.1)) j - 𝔯.P.ch s.2)
/-- Π_j. -/
def forkEq (a : 𝕊.Prf) (j : Fin 𝕊.k) : 𝔯.X →ₗ[ℂ] 𝔯.X := 𝔯.fork j a.1 fun _ => 𝔯.Same a
/-- The outputs are accepted and equal a. -/
def holds (a : 𝕊.Prf) : 𝔯.X →ₗ[ℂ] 𝔯.X := 𝔯.diag fun _ b => 𝔯.good b ∧ 𝔯.out b.1 = a
/-- The extractor with the copy a and the measured views W: the forks, the way back, and Fin. -/
def extract (a : 𝕊.Prf) (W : Fin 𝕊.k → 𝕊.Zm) : 𝔯.X →ₗ[ℂ] 𝔯.X :=
  𝔯.holds a * (seq (𝔯.forkEq a))† * (seq fun j => 𝔯.fork j a.1 fun s b => 𝔯.Same a b ∧ viewOf (𝔯.pair a j s b) = W j)
    * 𝔯.holds a
/-- One run of the prover, with the ancillas attached. -/
def start : ℂ →ₗ[ℂ] 𝔯.X := LinearMap.toSpanSingleton ℂ _ (𝔯.anc 𝔯.𝒜.φ)
/-- The probability that Π accepts and the extractor does not succeed. -/
def fail : ℝ := ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2
  - ∑ a, ∑ W, if 𝔯.P.Wit a.1.1 (a.2.1 0) W then ‖𝔯.extract a W (𝔯.start 1)‖ ^ 2 else 0

/-- A collapsing game: run the prover, measure Π and f, send the label and the register h, and end with T. -/
def game {L Lb Y : Type} [Fintype L] (f : 𝔯.Bs → L) (lab : L → Lb) (h : 𝔯.Bs → Y) (T : L → 𝔯.X →ₗ[ℂ] 𝔯.X) :
    Game ℂ 𝔯.X Y Lb :=
  Prog.meas (fun l => ⟨lab l, fun m => 𝔯.diag fun _ b => h b = m, T l⟩) fun l => (𝔯.diag fun _ b => 𝔯.good b ∧ f b = l) ∘ₗ 𝔯.start
/-- The full preimages before round t. -/
def before (t : ℕ) (b : 𝔯.Bs) : Fin (𝕊.r + 1) → Option 𝕊.Msg := fun i => if (i : ℕ) < t then some ((𝔯.out b.1).2.1 i) else none
/-- Some fork rejects, collisions ignored. -/
def rejects (y : 𝕊.Head) : 𝔯.X →ₗ[ℂ] 𝔯.X :=
  1 - (seq fun j => 𝔯.fork j y fun _ _ => True)† * seq fun j => 𝔯.fork j y fun _ _ => True
/-- Step (i), the digest of round t. -/
def gameFork (t : Fin (𝕊.r + 1)) : Game ℂ 𝔯.X 𝕊.Msg 𝕊.Dg :=
  𝔯.game (fun b => ((𝔯.out b.1).1, chal (𝔯.out b.1).1 b.2, 𝔯.before t b)) (fun l => l.1.2 t) (fun b => (𝔯.out b.1).2.1 t)
    fun l => 𝔯.rejects l.1
/-- Step (i), the response. -/
def gameResp : Game ℂ 𝔯.X 𝕊.Zm (𝕊.Cm × (Fin 𝕊.k → 𝕊.Rg)) :=
  𝔯.game (fun b => ((𝔯.out b.1).1, chal (𝔯.out b.1).1 b.2, (𝔯.out b.1).2.1))
    (fun l => (𝔯.P.star l.2.2 (l.2.1 (Fin.last _)), 𝔯.P.c (l.2.1 (Fin.last _)))) (fun b => (𝔯.out b.1).2.2)
    fun l => 𝔯.rejects l.1
/-- Step (ii): the chance that the collision finder wins. Its first stage outputs a after one run. -/
def collide : ℝ := ∑ a, (finder (𝔯.forkEq a) fun j m => 𝔯.fork j a.1 fun _ b => ¬ 𝔯.Same a b ∧ 𝔯.ends b = m).pr
  (𝔯.P.Collide a) (𝔯.holds a (𝔯.start 1))
/-- The test Γ/(R − 1). -/
def staleAny : 𝔯.X →ₗ[ℂ] 𝔯.X := blk fun _ => (((𝕊.r : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, 𝔯.stale j
/-- Copy, fork, return and erase the copy, with no view measured. -/
def loop : 𝔯.X →ₗ[ℂ] 𝔯.X := ∑ a, 𝔯.holds a * (seq (𝔯.forkEq a))† * seq (𝔯.forkEq a) * 𝔯.holds a
/-- Step (iv). -/
def gameFirst : Game ℂ 𝔯.X 𝕊.Msg 𝕊.Dg :=
  𝔯.game (fun b => ((𝔯.out b.1).1.1, (𝔯.out b.1).1.2 0)) (fun l => l.2) (fun b => (𝔯.out b.1).2.1 0)
    fun _ => 𝔯.loop† * 𝔯.staleAny * 𝔯.loop
/-- Return along the forks, measure Fin and erase the copy. -/
def back : Reg 𝕊.Prf 𝔯.X →ₗ[ℂ] 𝔯.X := row fun a => 𝔯.holds a * (seq (𝔯.forkEq a))†
/-- Step (v): the chance of 1 in the view game where the challenger measures g. The adversary runs the prover,
measures Π, y₁ and M₁, writes the copy, forks, and ends with T₀ on a rejection and with T₁ otherwise. -/
def viewGame {V : Type} [Fintype V] (T₀ T₁ : Reg 𝕊.Prf 𝔯.X →ₗ[ℂ] Reg 𝕊.Prf 𝔯.X) (g : 𝕊.Zm × 𝕊.Rg → V) : ℝ :=
  ∑ l : 𝕊.St × 𝕊.Dg × 𝕊.Msg,
    (viewer T₀ T₁ (fun j => blk fun a => 𝔯.forkEq a j) (𝔯.P.U l.2.2) fun j o => blk fun a =>
      (𝔯.Amp j a.1)† * (𝔯.diag fun s b => 𝔯.pair a j s b = o) * 𝔯.Amp j a.1).val 𝔯.P.opens (fun _ => g)
    (col (fun a => if (a.1.1, a.1.2 0, a.2.1 0) = l then 𝔯.holds a else 0) (𝔯.start 1))
/-- The test "some step rejects". -/
def viewStop {V : Type} [Fintype V] (g : 𝕊.Zm × 𝕊.Rg → V) : ℝ := 𝔯.viewGame 1 (1 - 𝔯.back† ∘ₗ 𝔯.back) g
/-- The test "Fin passes and then Γ/(R − 1) outputs 1". -/
def viewStale {V : Type} [Fintype V] (g : 𝕊.Zm × 𝕊.Rg → V) : ℝ := 𝔯.viewGame 0 (𝔯.back† ∘ₗ 𝔯.staleAny ∘ₗ 𝔯.back) g
/-- The extractor on the event that the views W are not a witness. -/
def lost (W : Fin 𝕊.k → 𝕊.Zm) : 𝔯.X →ₗ[ℂ] 𝔯.X := ∑ a, if 𝔯.P.Wit a.1.1 (a.2.1 0) W then 0 else 𝔯.extract a W
/-- Step (vi), the test of round j and the digest of round t. -/
def gameLate (j : Fin 𝕊.r) (t : Fin (𝕊.r + 1)) : Game ℂ 𝔯.X 𝕊.Msg 𝕊.Dg :=
  𝔯.game (fun b => (pt j.castSucc (𝔯.out b.1).1, (𝔯.out b.1).1.2 t,
      (fun i : Fin 𝕊.r => if i < j then some (chal (𝔯.out b.1).1 b.2 i.castSucc) else none), 𝔯.before t b))
    (fun l => l.2.1) (fun b => (𝔯.out b.1).2.1 t) fun _ => ∑ W, (𝔯.lost W)† * (blk fun _ => 𝔯.stale j) * 𝔯.lost W
end Run
end LatticeFold
