import Gyre.Async.Quantum.Proof.Hashed.KeepBase
import Gyre.Async.Quantum.Proof.Hashed.Steps
import Gyre.Async.Quantum.Proof.Hashed.TurnBase
open Gyre.Async.Digests Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L]
def fill (p : Game.Setup L) (e : SaltName (V L) → ℕ) (s : Sd L) (st : Step) (j : ℕ) (hs : List (List (V L) × ℕ)) :
    List (List (V L) × ℕ) := hs.mapIdx fun k z => if p.pair s j (k + 1) then ([], e (s, st, j, k + 1)) else z
def paramsAt (p : Game.Setup L) (u : Public) (h : In (V L) → Ans L) (τ : Place (V L) → V L) (π : PadName L → V L)
    (e : SaltName (V L) → ℕ) (circ : Circ Fq (V L) ℕ) (strm : Sd L → ℕ → ℕ → ℕ → V L → Use → V L) : Ctx Fq (V L) ℕ :=
  { ({ p with cor := fun _ => true } : Game.Setup L).params u (inField sidOf (calls h τ))
      (inField (·.s) fun y => muls h { y with pf := { y.pf with hashes := fill p e y.s y.st y.j y.pf.hashes } }) π circ strm with
    cor := p.cor }
namespace Scene
variable (S : Scene L)
def mid : Ctx Fq (V L) ℕ :=
  paramsAt S.p S.u S.h S.τ S.π S.e (S.p.circuit S.u S.H) fun s b i l key v => S.τ (.stream s b i l key v)
abbrev dig : Digs ℕ (V L) := digs S.p S.h S.h
abbrev c₁ : Ctx Fq (V L) ℕ := first S.q S.t
abbrev go (σ : State ℕ (V L)) (y : Act ℕ (V L) × Way (V L)) : Option (State ℕ (V L)) :=
  move S.p S.τ S.ς (step S.dig S.c y.2) y.1 σ
structure Lifted : Prop where
  blind : Digests.Blind S.q
  good : S.c₁.Good
  rel : S.O.Rel S.mid S.c₁
  sound : Sound S.mid S.dig S.O
  reach : ∀ k ≤ S.l.length, S.c₁.Reachable .none (S.O.state (S.at' k).1)
  fit : ∀ k y pid b x, S.l[k]? = some y → named S.p S.τ S.ς (S.at' k).1 y.1 = some (.loc pid b) →
    (S.at' k).1.running pid = some x → Fit S.mid x y.2 S.dig S.O b ∧
      act S.dig S.c .none (S.c.auth (S.at' k).1) x y.2 b = act S.dig S.mid .none (S.mid.auth (S.at' k).1) x y.2 b
  step : ∀ k y a, S.l[k]? = some y → named S.p S.τ S.ς (S.at' k).1 y.1 = some a → S.Passes (S.at' k).1 y →
    S.c₁.step .none (S.O.act (S.at' k).1 a) (S.O.state (S.at' k).1) = (Hashed.step S.dig S.c y.2 a (S.at' k).1).map S.O.state
  move : ∀ k y, S.l[k]? = some y → S.Passes (S.at' k).1 y →
    (S.lift (S.at' k).1 y.1).bind (S.q.move S.τN S.ς (S.cN.step .none) · (S.N (S.at' k).1)) = (S.go (S.at' k).1 y).map S.N
  refuse : ∀ k y, S.l[k]? = some y → ¬ S.Passes (S.at' k).1 y → S.go (S.at' k).1 y = none
end Scene
theorem Scene.at_succ (S : Scene L) {k y} (h : S.l[k]? = some y) : S.at' (k + 1) =
    ((S.go (S.at' k).1 y).getD (S.at' k).1, reads S.p S.u S.H S.h S.τ S.ς S.π (.act y.1 y.2) (S.at' k).1 ++ (S.at' k).2) := by
  unfold Scene.at'
  rw [List.take_add_one, h, Option.toList_some, List.foldl_append]
  rfl
variable (L) in
def Lifting : Prop := ∀ S : Scene L, S.Ok → S.Lifted
end Gyre.Async.Hashed
