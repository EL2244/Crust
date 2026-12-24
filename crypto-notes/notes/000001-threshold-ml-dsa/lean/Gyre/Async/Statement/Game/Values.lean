import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Statement.Circuit.Chunks
import Gyre.Async.Statement.Plan.Numbering
/-! # Values, commitments and constants

The game of `Statement/Model/Step` takes its ring of values, its hashes and its circuit as parameters. Here a value
has 3,584 places over a field `L`. A value of F_q or of a session's field stands in all places at once, and a chunk or
an opening fills its places with values of F_q. The module also fixes keys, the draws behind the commitment matrices
B1 and B2, and the helpers that place scalar forms in values. -/
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
/-- The game's values: 3,584 places, each holding an element of `L`. -/
abbrev V (L : Type) := Fin 3584 → L
instance (L : Type) : DecidableEq (V L) := Classical.decEq _
/-- The public key, with the vector t in full and the matrix that `rho` stands for. -/
structure Key where
  /-- The 32-byte seed of the public matrix. -/
  (rho : Fin 32 → Fin 256)
  /-- The matrix that `rho` stands for. -/
  (A : Arith.Mat)
  /-- The vector t in full, with 6 entries over F_q. -/
  (t : Vec 6 Fq)
/-- The random draws behind the commitment matrices B1 and B2. -/
abbrev Com := Fin 6 → Fin 14 → Fin 256 → Fq
/-- What is fixed before the game. -/
structure Setup (L : Type) [Field L] [Algebra Fq L] where
  /-- A power basis of `L` over F_q. It gives the powers of X in `L`, and its degree is the specification's e. -/
  (K : PowerBasis Fq L)
  /-- The committee that holds the key. -/
  (R : Committee ℕ)
  /-- Names the corrupt parties. -/
  (cor : ℕ → Bool)
  /-- A constant of bytes A2. -/
  (B w N : ℕ)
  /-- Gives the formatted message M' that a number stands for. -/
  (enc : ℕ → Bytes)
  /-- Picks the positions whose shares the output reveals. It takes as input the key, the commitment's draws, and the
  corrupt positions' shares and openings. -/
  shown : Key → Com → (ℕ → Vec 5 Fq × Vec 14 Fq) → List ℕ
/-- The inverses of 1 to 256 in F_q. -/
def nodes : Nodes Fq := ⟨256, fun k => (k : Fq)⁻¹, fun k h1 h2 => ZMod.coe_mul_inv_eq_one k
  (((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime q)).2 fun h => by
    have := Nat.le_of_dvd h1 h; unfold q at this; omega).symm)⟩
/-- Computes B1 r and then B2 r, where B1 = (1, b_2, ..., b_14) and B2 = [0 | I_5 | B'], as in the specification. -/
def Com.app {S : Type} [AddCommGroup S] [Module Fq S] (B : Com) (r : Vec 14 S) : Vec 6 S := fun c =>
  ∑ j, Arith.ringMul (fun e => if j.1 = 0 ∨ (c.divNat.1 ≠ 0 ∧ j.1 ≤ 5) then (if j.1 = c.divNat.1 ∧ e = 0 then 1 else 0)
    else B c.divNat j e) r j c.modNat
/-- Reads an opening of 3,584 bits as values of F_q, with 1 for a set bit and 0 otherwise. -/
def bits (r : Vec 14 Bool) : Vec 14 Fq := fun c => if r c then 1 else 0
variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (H : Bytes → Common.Out) (k : Key)
/-- Maps the game's values linearly to the places `lo` to `lo + len - 1` of B r. The map puts these in the first `len`
places and 0 in the places after them. -/
def Com.part (B : Com) (lo len : ℕ) : V L →ₗ[Fq] V L := LinearMap.pi fun c =>
  if c.1 < len then nth (B.app fun i => (LinearMap.proj (i : Fin 3584) : V L →ₗ[Fq] L)) (lo + c) else 0
/-- Puts values of F_q in the first places and 0 in the places after them. -/
def vec {n : ℕ} (v : Fin n → Fq) : V L := fun c => algebraMap Fq L (nth v c)
/-- The coefficient of X^0 of a value of K. -/
def Setup.sc : L →ₗ[Fq] Fq := p.K.basis.coord ⟨0, p.K.dim_pos⟩
/-- The values of F_q that a list of the game's values stands for. Each is the coefficient of X^0 at place 0. -/
def Setup.scalars (xs : List (V L)) : List Fq := xs.map fun x => p.sc (x 0)
/-- Counts for signing alone, so the counts of bytes A9 are trivial. Only signing sessions have steps, and they have 11
of them. The count and the lengths of an attempt are placeholders, and `Game.Setup.sizes` puts those of
bytes A8 in their place. -/
def Setup.sizes : Plan.Sizes ℕ (V L) :=
  { e := fun _ => p.K.dim, B := p.B, perAttempt := 115311, slots := 0, omegas := 0, clen := fun _ => 1, obits := 0,
    spares := 0, nsteps := fun s => if s.hd.kind = .sign then 11 else 0, isMul := fun _ j => j ≠ 3,
    len := fun _ τ j => τ * [88389, 5660, 2830, 1536, 9216].getD j 1536 }
/-- Describes how the game forms values. A uniform value is the value of F_q at place 0, and a value of K is the sum of e
of them times the powers of X. -/
def Setup.ways : Plan.Ways Fq (V L) :=
  ⟨p.sc ∘ₗ .proj 0, fun _ n => algebraMap L _ (p.K.gen ^ n), fun n c => if c.1 = n then 1 else 0, 2⁻¹, 0⟩
/-- Turns a scalar form of the signing circuit into a form of the game whose value stands in all places. -/
def Setup.lift (φ : Sv) : Form Fq (V L) Wire :=
  ⟨Algebra.linearMap Fq (V L) ∘ₗ φ.1 ∘ₗ (p.sc.compLeft (Fin 3584)).compLeft Wire, algebraMap Fq _ φ.2⟩
/-- Cuts a step's list `xs` into the lists of its calls, in order. Each call takes as many values as its size. -/
def split : List ((ℕ × ℕ) × Op Sv) → List Fq → (ℕ × ℕ → List Fq) → ℕ × ℕ → List Fq
  | [], _, a => a
  | (x, op) :: cs, xs, a => split cs (xs.drop (Forms.size op)) (Function.update a x (xs.take (Forms.size op)))
namespace Setup
variable (vals : List (Step × List (V L)))
/-- Computes mu of the message `m`. It takes the first 64 bytes of H applied to the first 64 bytes of H(pkEncode rho t),
followed by the formatted message. -/
def mu (m : ℕ) : Bytes := take 64 (H (take 64 (H (pkEncode k.rho k.t)) ++ p.enc m))
/-- What steps 6 and 7 of attempt `r` opened: E - 1, then psi, then psi'. Here psi' is psi without its first 1,280 values. -/
def late (r : ℕ) : List (List Fq) :=
  [p.scalars (valsAt vals (.w r)), p.scalars (valsAt vals (.psi r)), (p.scalars (valsAt vals (.psi r))).drop 1280]
/-- The values that Reveal calls open, each lifted to a form of the game. Other calls add nothing. -/
def shows (cs : List (Op Sv)) : List (Form Fq (V L) Wire) := cs.flatMap fun
  | .reveal _ v => List.ofFn fun i => p.lift (v i)
  | _ => []
end Setup
end Gyre.Async.Base
