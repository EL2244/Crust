import Gyre.Async.Proof.Digests.Move
import Gyre.Async.Statement.Game.Digests
/-! # From the tables of the game with digests to the tables of the target game

This module maps the tables of one run of the game with digests to tables of the target game. In each moving session,
it shifts the drawn keys between pairs of honest positions by their offsets, scaled by a lag. Calls that read those
keys are moved back, so both games see consistent values. The module also defines the processes that wrap holds in a
given state. -/
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (τ : Place (V L) → V L)
/-- The sessions whose keys move. In such a session the size `n` is at most 128, `f` is below `n`, and `Few p s` holds. -/
def Moves (s : Sd L) : Prop := s.n ≤ 128 ∧ s.f < s.n ∧ Few p s
/-- The move on the context `c` for the sessions in `Moves p`, with lag `p.lag`. Each key between honest positions loses
its offset from `τ`, multiplied by the lag. -/
def mover (c : Ctx Fq (V L) ℕ) : Mv Fq (V L) ℕ := ⟨c, Moves p, p.lag, fun s b i l => -diag (τ (.offset s b i l) 0)⟩
/-- Moves a leaf back. In a moving session, for a pair in `p.pair`, the leaf's holder `h` must be 0 or one of the
session's `positions`. The leaf's part then gains the lag of `h` times the offset from `τ`. Any other leaf is left
unchanged. -/
def back (lf : Leaf ℕ (V L)) : Leaf ℕ (V L) := if Moves p lf.sid ∧ p.pair lf.sid lf.i lf.l ∧ (lf.h = 0 ∨ lf.h ∈ lf.sid.positions) then
  { lf with part := lf.part + p.lag lf.sid lf.h • diag (τ (.offset lf.sid lf.b lf.i lf.l) 0) } else lf
/-- The table `ρ` with each drawn key of a pair in a moving session lowered by the lag times its offset from `τ`. Every
other place reads `ρ` at the place moved back by `back`. -/
def retable (ρ : Place (V L) → V L) : Place (V L) → V L
  | .key s b i l => fun c => ρ (.key s b i l) c - if Moves p s ∧ p.pair s i l then p.lag s c • τ (.offset s b i l) 0 else 0
  | x => ρ (onPlace (back p τ) x)
/-- The multiplication table `υ`, read at the call moved back by `back`. -/
def reMul (υ : MulCall (V L) → V L) (x : MulCall (V L)) : V L := υ (onMul (back p τ) x)
/-- The public functions and the tables of one run. The table `τ` holds the offsets. -/
structure Tabs (L : Type) where
  /-- The public functions of the run. -/
  (u : Public)
  /-- The hash function from bytes to circuit outputs. -/
  (H : Bytes → Common.Out)
  /-- The table of values at places, which also holds the offsets. -/
  (τ : Place (V L) → V L)
  /-- The table of answers to multiplication calls. -/
  (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ)
  /-- The table of pads, indexed by pad names. -/
  (π : PadName L → V L)
variable (t : Tabs L)
/-- The parameters of the game with digests. The game runs on the tables of `t`, with `plain t.τ` as its place table. -/
def first : Ctx Fq (V L) ℕ := p.game t.u t.H (plain t.τ) t.υ t.π
/-- The parameters of the target game on the new tables. Places use `retable p t.τ t.τ` and multiplication calls use
`reMul p t.τ t.υ`. The other tables come from `t`. -/
def second : Ctx Fq (V L) ℕ := p.game t.u t.H (retable p t.τ t.τ) (reMul p t.τ t.υ) t.π
/-- The move built from the offsets in `t.τ`, applied to the parameters of the game with digests. -/
def mv : Mv Fq (V L) ℕ := mover p t.τ (first p t)
/-- The processes that wrap holds when the game with digests is in the state `σ`. The function computes them from the
moved state after `p.hide`. -/
def held (σ : State ℕ (V L)) : List (Proc ℕ (V L)) := (p.hide ((mv p t).state σ)).procs
def serveS : (x : Call₂ (V L)) → State ℕ (V L) → x.Reply × State ℕ (V L) :=
  reply p t.H (plain t.τ) t.υ t.ς ((first p t).step .none)
def serveO : (x : Call₂ (V L)) → State ℕ (V L) → x.Reply × State ℕ (V L) :=
  p.reply t.H (retable p t.τ t.τ) (reMul p t.τ t.υ) t.ς ((second p t).step .none)
structure Fits : Prop where
  blind : Blind p
  good : (first p t).Good
end Gyre.Async.Digests
