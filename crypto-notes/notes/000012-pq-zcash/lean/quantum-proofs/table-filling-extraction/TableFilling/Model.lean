import QuantumRewinding.CountedFill
import QuantumRewinding.PotentialStep
import TimeFrameBounds
/-! The Fiat–Shamir argument over Merkle trees, provers on a purified oracle, the clock test, the extractor and its
games.  Rounds are numbered from 0. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical

section clock
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : ℕ)
/-- ⟨t| on the clock. -/
def bra (t : ℕ) : Reg (Fin (T + 1)) E →ₗ[ℂ] E := cmp (Fin.ofNat (T + 1) t)
/-- The edge (t, t + 1), and losing at time T. -/
def edge (Pi : E →ₗ[ℂ] E) (t : ℕ) : Reg (Fin (T + 1)) E →ₗ[ℂ] E :=
  if t < T then (((√2)⁻¹ : ℝ) : ℂ) • (bra T (t + 1) - bra T t) else (1 - Pi) ∘ₗ bra T T
/-- Π⁰ and Π¹. -/
def edges (Pi : E →ₗ[ℂ] E) (c : ℕ) : Reg (Fin (T + 1)) E →ₗ[ℂ] Reg (Fin (T + 1)) E :=
  ∑ t ∈ (range (T + 1)).filter (· % 2 = c), (edge T Pi t)† ∘ₗ edge T Pi t
/-- Π^g. -/
def marks (T0 : ℕ) (P : ℕ → E →ₗ[ℂ] E) : Reg (Fin (T + 1)) E →ₗ[ℂ] Reg (Fin (T + 1)) E :=
  ∑ t ∈ range (T0 + 1), (P t ∘ₗ bra T t)† ∘ₗ P t ∘ₗ bra T t
/-- The clock operator, in the frame of time T₀. -/
def clock (T0 : ℕ) (g : ℝ) (Pi : E →ₗ[ℂ] E) (P : ℕ → E →ₗ[ℂ] E) : Reg (Fin (T + 1)) E →ₗ[ℂ] Reg (Fin (T + 1)) E :=
  ((0.499 : ℝ) : ℂ) • (edges T Pi 0 + edges T Pi 1) + (g : ℂ) • marks T T0 P
/-- The history of a state. -/
def hist : E →ₗ[ℂ] Reg (Fin (T + 1)) E := col fun _ => (((√(T + 1))⁻¹ : ℝ) : ℂ) • 1
/-- The amplitude of rejection, T_L(cosh(A/L)(1 − 2H))/cosh A. -/
def reject (L : ℕ) (A : ℝ) (H : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (((Real.cosh A)⁻¹ : ℝ) : ℂ) • Polynomial.aeval (((Real.cosh (A / L) : ℝ) : ℂ) • (1 - 2 * H)) (Polynomial.Chebyshev.T ℂ L)
end clock
/-- ϑ_L. -/
def slope (L : ℕ) (A : ℝ) : ℝ := L * Real.tanh A / Real.tanh (A / L)
/-- c_A. -/
def tailc (A : ℝ) : ℝ := sSup ((fun X => X * Real.sinh √(A ^ 2 - X) ^ 2 / Real.cosh A ^ 2) '' Set.Icc 0 (A ^ 2))

/-- The first j entries. -/
def cut {n : ℕ} {α : Type} (j : ℕ) (f : Fin n → α) : Fin n → Option α := fun i => if i.1 < j then some (f i) else none

/-- The format: r rounds, g bits of grinding, at most t j openings of string j, paths of at most k hash inputs. -/
structure Fmt where
  (X Dat Ch Pos Sym Str Dg Dd Y Wit : Type)
  [fX : Fintype X] [fDat : Fintype Dat] [fCh : Fintype Ch] [nCh : Nonempty Ch] [fPos : Fintype Pos] [fStr : Fintype Str]
  [fDd : Fintype Dd] [fY : Fintype Y]
  (r g k : ℕ)
  t : ℕ → ℕ
  /-- positions of string j, empty if round j has no tree -/
  pl : ℕ → Finset Pos
  /-- the point (ctx, j, x, d₀, …, d_j) -/
  enc : Fin r × X × (Fin r → Option Dd) → Y
  /-- the length of a path, the top node that it must meet, the digest read from a hash input, the symbol -/
  len : ℕ → Pos → ℕ
  top : ℕ → (Fin r → Option Dat) → Pos → Dg
  sel : ℕ → Pos → ℕ → Str → Dg
  sym : ℕ → Pos → (Fin k → Str) → Sym
  pad : Str
  dflt : Sym
attribute [instance] Fmt.fX Fmt.fDat Fmt.fCh Fmt.nCh Fmt.fPos Fmt.fStr Fmt.fDd Fmt.fY

namespace Fmt
variable (F : Fmt)
/-- An answer of the oracle: g bits and a challenge. -/
abbrev Ans := (Fin F.g → Bool) × F.Ch
def valid : Finset F.Ans := univ.filter fun v => v.1 = fun _ => false
abbrev Path := Fin F.k → F.Str
abbrev Mu := Fin F.r → Option F.Dat
abbrev Pt := F.X × (Fin F.r → Option F.Dd)
/-- A transcript of the oracle proof without its strings: statement, direct data, last message, challenges. -/
abbrev IT := F.X × (Fin F.r → F.Dat) × F.Dat × (Fin F.r → F.Ch)
/-- A proof: statement, direct data, last message, round digests, paths. -/
abbrev Prf := F.X × (Fin F.r → F.Dat) × F.Dat × (Fin F.r → F.Dd) × (Fin F.r → F.Pos → F.Path)
/-- A proof with the oracle's answers at its points. -/
abbrev Tr := F.Prf × (Fin F.r → F.Ans)
abbrev View := F.X × F.Mu × (Fin F.r → Option F.Ch)
abbrev Tb := Bx F.Pos F.Path
abbrev St := (ℕ → F.Tb) × F.View
abbrev Strs := ℕ → F.Pos → F.Sym
structure Hyp : Prop where
  r1 : 1 ≤ F.r
  enc : Function.Injective F.enc
  len : ∀ j p, F.len j p ≤ F.k
variable {F}
def name (j : Fin F.r) (π : F.Prf) : F.Pt := (π.1, cut (j + 1) π.2.2.2.1)
def mu (j : ℕ) (τ : F.Tr) : F.Mu := cut (j + 1) τ.1.2.1
def it (τ : F.Tr) : F.IT := (τ.1.1, τ.1.2.1, τ.1.2.2.1, fun j => (τ.2 j).2)
/-- What precedes challenge j. -/
def view (j : ℕ) (ω : F.IT) : F.View := (ω.1, cut (j + 1) ω.2.1, cut j ω.2.2.2)
def op (τ : F.Tr) (j : ℕ) (p : F.Pos) : F.Path := if h : j < F.r then τ.1.2.2.2.2 ⟨j, h⟩ p else fun _ => F.pad
def lk (v : F.Path) (l : ℕ) : F.Str := if h : l < F.k then v ⟨l, h⟩ else F.pad
def chains (j : ℕ) (μ : F.Mu) : Chains F.Pos F.Path F.Str F.Dg :=
  { lk := lk, len := F.len j, d0 := F.top j μ, sel := F.sel j }
def syms (τ : F.Tr) : F.Strs := fun j p => F.sym j p (op τ j p)
/-- The strings that the tables hold. -/
def strs (tb : ℕ → F.Tb) : F.Strs := fun j p => (tb j p).elim F.dflt (F.sym j p)
end Fmt
open Fmt

/-- What a setup value fixes apart from the hashes: the verifier, the extra predicate, the relation, and the bad sets
and the extractor of hypothesis (R). -/
structure Iop (F : Fmt) where
  ver : F.IT → DTree F.Pos F.Sym
  extra : F.Tr → Prop
  rel : F.X → F.Wit → Prop
  Bad : Fin F.r → F.View → F.Strs → Finset F.Ch
  Ext : F.IT → F.Strs → F.Wit
/-- The bounds on the verifier's reads, and hypothesis (R) with errors e j. -/
structure Iop.Hyp {F : Fmt} (V : Iop F) (e : Fin F.r → ℝ) : Prop where
  reads : ∀ ω f j p, (V.ver ω).reads f j p → j < F.r ∧ p ∈ F.pl j
  card : ∀ ω f j, #{p | (V.ver ω).reads f j p} ≤ F.t j
  past : ∀ j v π π', (∀ i ≤ j.1, π i = π' i) → V.Bad j v π = V.Bad j v π'
  dens : ∀ j v π, (#(V.Bad j v π) : ℝ) ≤ e j * Fintype.card F.Ch
  sound : ∀ ω π, (V.ver ω).run π = true → (∀ j, ω.2.2.2 j ∉ V.Bad j (view j ω) π) → V.rel ω.1 (V.Ext ω π)

/-- The two hashes and a prover with work basis A.  Step t keeps the query register addr t, and if its flag is set it is
controlled on the cell of that point and on no other. -/
structure Run (F : Fmt) (A : Type) [Fintype A] where
  h : F.Str → F.Dg
  hd : F.Mu → F.Dd
  addr : ℕ → A → Option F.Y
  o : ℕ → Option F.Ans → Matrix A A ℂ
  uni : ∀ t, Uni (ctrl fun G : F.Y → F.Ans =>
    Matrix.of fun a a' => if addr t a = addr t a' then o t ((addr t a).map G) a a' else 0)

/-- The parameters: T₀ steps, T with the tail, the budget q, the test (L, A), χ, and Fill's error, epochs, window and
turns in each round. -/
structure Par where
  (T0 T L : ℕ)
  (q A χ : ℝ)
  ζ : ℕ → ℝ
  (J n C : ℕ → ℕ)

variable {F : Fmt} {A : Type} [Fintype A]
abbrev Sp (F : Fmt) (A : Type) := QuantumRewinding.Sp A F.Y F.Ans
instance : NormedAddCommGroup (Sp F A) := inferInstance
instance : InnerProductSpace ℂ (Sp F A) := inferInstance
instance : FiniteDimensional ℂ (Sp F A) := inferInstance
instance : Fintype F.Tb := inferInstance
instance : Fintype F.Tr := inferInstance
/-- All cells uniform, beside the state ψ. -/
def start (F : Fmt) (ψ : Reg A ℂ) : Sp F A :=
  WithLp.toLp 2 fun b => (((√(Fintype.card (F.Y → F.Ans)))⁻¹ : ℝ) : ℂ) * ψ b.1
/-- ϖ, κ and Φ. -/
def Fmt.ϖ (F : Fmt) : ℝ := 1 / 2 ^ F.g
def Par.κ (P : Par) (F : Fmt) : ℝ := RealClock.k0 P.T P.q F.r F.ϖ
def Par.Φ (P : Par) (F : Fmt) (b : ℝ) : ℝ := RealClock.Phi0 P.T P.q F.r F.ϖ b + 1000 * F.r
def Par.ν (P : Par) (F : Fmt) (j : ℕ) : ℝ := (1 + P.χ) * (F.r - j)
/-- The conditions on the parameters.  A round without a tree has no epoch. -/
structure Par.Ok (P : Par) (F : Fmt) : Prop where
  T0 : P.T0 ≤ P.T
  T : 4000 ≤ P.T
  q : P.q ≤ P.T
  A : 2 ≤ P.A
  L : P.A ≤ P.L
  χ : 0 < P.χ
  fill : ∀ j < F.r, (F.pl j = ∅ ∧ P.J j = 0 ∧ P.ζ j = 0) ∨
    GPar (P.ν F j) (P.ζ j) #(F.pl j) (F.t j) (P.J j) (P.n j) (P.C j)

namespace Run
variable (u : Run F A)
def step (t : ℕ) : Sp F A →ₗ[ℂ] Sp F A := ctrl fun G =>
  Matrix.of fun a a' => if u.addr t a = u.addr t a' then u.o t ((u.addr t a).map G) a a' else 0
/-- The first t steps. -/
def upto : ℕ → Sp F A →ₗ[ℂ] Sp F A
  | 0 => 1
  | t + 1 => u.step t * upto t
/-- The expected number of set flags in T₀ steps. -/
def queries (T0 : ℕ) (φ : Sp F A) : ℝ := ∑ t ∈ range T0, ‖pj (fun b => u.addr t b.1 ≠ none) (u.upto t φ)‖ ^ 2
/-- v is a valid path for position p of string j. -/
def path (j : ℕ) (μ : F.Mu) (p : F.Pos) (v : F.Path) : Prop :=
  (∀ l < F.len j p, u.h (lk v l) = (chains j μ).dig p l (pf lk l v)) ∧ ∀ l, F.len j p ≤ l → lk v l = F.pad
variable (V : Iop F)
/-- Π: the answers, digests and paths are valid, the verifier accepts, and the extra predicate holds. -/
def acc (τ : F.Tr) : Prop := (∀ j, τ.2 j ∈ F.valid) ∧ (∀ j : Fin F.r, τ.1.2.2.2.1 j = u.hd (mu j τ)) ∧
  (∀ j p, (V.ver (it τ)).reads (syms τ) j p → u.path j (mu j τ) p (op τ j p)) ∧
  (V.ver (it τ)).run (syms τ) = true ∧ V.extra τ
end Run
/-- The proof that the registers hold, with the contents of the cells at its points. -/
def tr (out : A → F.Prf) (b : Bas A F.Y F.Ans) : F.Tr := (out b.1, fun j => b.2 (F.enc (j, name j (out b.1))))
/-- The projector of a predicate on it. -/
def on (out : A → F.Prf) (p : F.Tr → Prop) : Sp F A →ₗ[ℂ] Sp F A := pj fun b => p (tr out b)
def opens (V : Iop F) (j : ℕ) (τ : F.Tr) : Finset F.Pos := {p | (V.ver (it τ)).reads (syms τ) j p}

namespace Run
variable (u : Run F A) (V : Iop F) (out : A → F.Prf) (P : Par)
/-- Π_b for b = (j, z). -/
def won (j : Fin F.r) (z : F.Pt) : Sp F A →ₗ[ℂ] Sp F A := on out fun τ => u.acc V τ ∧ name j τ.1 = z
/-- The clock test at b = (j, z) rejects. -/
def rej (j : Fin F.r) (z : F.Pt) : Sp F A →ₗ[ℂ] Reg (Fin (P.T + 1)) (Sp F A) :=
  reject P.L P.A (clock P.T P.T0 (RealClock.pg P.T P.q F.r F.ϖ) (u.won V out j z)
    fun t => fr (u.upto P.T0 * (u.upto t)†) (cell (F.enc (j, z)) (avg F.valid))) ∘ₗ hist P.T ∘ₗ u.won V out j z
/-- The energy F_j: copy y_j and μ_j, then fail the test. -/
def energy (j : Fin F.r) : Sp F A →ₗ[ℂ] Sp F A := ∑ z, ∑ μ,
  (u.rej V out P j z ∘ₗ on out (mu j · = μ))† ∘ₗ u.rej V out P j z ∘ₗ on out (mu j · = μ)
def H (j : ℕ) : Sp F A →ₗ[ℂ] Sp F A := ((1 + P.χ : ℝ) : ℂ) • ∑ i : Fin F.r with j ≤ i.1, u.energy V out P i
/-- ι: compute Π into a flag. -/
def flag : Sp F A →ₗ[ℂ] Reg Bool (Sp F A) := col fun c => on out fun τ => c = true ↔ u.acc V τ
variable {V} {e : Fin F.r → ℝ} (hV : V.Hyp e)
/-- The transcripts of round j extend the measured values and open only filled positions of earlier strings. -/
def supply (j : ℕ) (s : F.St) : Supply (Sp F A) (Reg Bool (Sp F A)) F.Tr F.Pos F.Path where
  J := u.flag V out
  V τ := blk fun c => if c = true then on out (· = τ) else 0
  s := {τ | view j (it τ) = s.2 ∧ ∀ i < j, ∀ p ∈ opens V i τ, s.1 i p ≠ none}
  pl := F.pl j
  opens := opens V j
  val τ := op τ j
  con x := by
    rw [flag, col_norm]
    exact (pj_orth (p := fun (c : Bool) b => c = true ↔ u.acc V (tr out b)) fun i j b x y =>
      Bool.eq_iff_iff.2 (x.trans y.symm)).sum_le _ _
  orth := ⟨fun _ => blk_proj fun _ => (pj_proj _).ite _, fun ω ω' ne => by
    rw [blk_mul]
    refine (congrArg blk (funext fun c => ?_)).trans blk_zero
    split_ifs
    · exact (pj_mul _ _).trans (pj_false fun b x => ne (x.1.symm.trans x.2))
    · simp⟩
  sub τ p hp := (hV.reads _ _ _ _ (mem_filter.1 hp).2).2
def fin (j : ℕ) (s : F.St) : FillIn (Sp F A) (Reg Bool (Sp F A)) F.Tr F.Pos F.Path F.Str F.Dg :=
  { S := u.supply out hV j s, ch := chains j s.2.2.1, H := u.H V out P j, ν := P.ν F j, ζ := P.ζ j, N := #(F.pl j),
    N' := F.t j, J := P.J j, n := P.n j, C := P.C j }
/-- Run the prover once and keep the accepted part. -/
def begin (V : Iop F) : Sp F A →ₗ[ℂ] Sp F A := on out (u.acc V) ∘ₗ u.upto P.T0
/-- The extractor up to Fill j: start, measure the statement and μ₀; then Fill, measure ρ_j and μ_(j+1). -/
def pre : ℕ → Prog (Sp F A) (Sp F A) F.St
  | 0 => Prog.meas (fun v => (fun _ _ => none, v)) fun v => on out (fun τ => view 0 (it τ) = v) ∘ₗ u.begin out P V
  | j + 1 => (pre j).bind fun s => (u.fin out P hV j s).gfill.bind fun tb =>
      Prog.meas (fun v => (Function.update s.1 j tb, v)) fun v => on out fun τ => view (j + 1) (it τ) = v
/-- The extractor, which is also the collision finder: all rounds, then measure the proof and its answers. -/
def extractor : Prog (Sp F A) (Sp F A) ((ℕ → F.Tb) × F.Tr) :=
  (u.pre out P hV F.r).bind fun s => Prog.meas (fun τ => (s.1, τ)) fun τ => on out (· = τ)
/-- The collapsing game on h of round j, epoch i and link l. -/
def treeGame (j i l : ℕ) : Game (Sp F A) (Reg Bool (Reg F.Tb (Reg Bool (Sp F A)))) F.Str F.Dg :=
  (u.pre out P hV j).bind fun s => (u.fin out P hV j s).ggame i l
/-- The collapsing game on the digest of round j: start, measure y_j, submit d_j and μ_j, run the test. -/
def digestGame (V : Iop F) (j : Fin F.r) : Game (Sp F A) (Sp F A) F.Mu F.Dd :=
  Prog.meas (fun x : F.Pt × F.Dd =>
      { dig := x.2, B := fun μ => on out (mu j · = μ)
        T := u.won V out j x.1 - (u.rej V out P j x.1)† ∘ₗ u.rej V out P j x.1 })
    fun x => on out (fun τ => name j τ.1 = x.1 ∧ τ.1.2.2.2.1 j = x.2) ∘ₗ u.begin out P V
/-- The output is an accepted proof, the verifier also accepts the tables, no challenge is bad for them, and Ext gives a
witness for the statement. -/
def witness (V : Iop F) (o : (ℕ → F.Tb) × F.Tr) : Prop := u.acc V o.2 ∧ (V.ver (it o.2)).run (strs o.1) = true ∧
  (∀ j, (o.2.2 j).2 ∉ V.Bad j (view j (it o.2)) (strs o.1)) ∧ V.rel o.2.1.1 (V.Ext (it o.2) (strs o.1))
/-- An entry of a table and the opened path hold two inputs with one hash, at the same index. -/
def coll (V : Iop F) (o : (ℕ → F.Tb) × F.Tr) : Prop := ∃ j p v l, o.1 j p = some v ∧ p ∈ opens V j o.2 ∧ l < F.len j p ∧
  lk v l ≠ lk (op o.2 j p) l ∧ u.h (lk v l) = u.h (lk (op o.2 j p) l)
end Run

end TableFilling
