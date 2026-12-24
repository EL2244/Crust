import Graupel.Adaptive.Keys.Statement.Signer
import Graupel.Resets.Keys.Statement.Game
import Graupel.Resets.Statement.Front
import Graupel.Resets.Statement.Imitate
import Graupel.Resets.Statement.Outer
/-! # Graupel under copies, after influenced keys: the layers down to the sums

Each layer is a layer of Resets/Statement that also takes the choice and the change. The reductions to the PRF and to the
hash play the whole game. The layers front and imitate answer oracle calls alone before the change. They pass the choice
below and store the halves c0 of the reply. At the change they move their copies of the table, the handle and the keys,
and they pass the change below. The layers staged and through are those of Adaptive.Keys.Statement.Layers. -/
noncomputable section
namespace Graupel.Resets.After
export Graupel.Adaptive.After (Staged staged through named)
open Classical Finset Function Common Graupel.Proof Graupel.Falls
open Common (Layer Nothing)
open Graupel.Tamper (any)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The reduction to the PRF. It holds the keys of the source, and it returns the game's verdict under the rule. -/
def toPrf (signed : Rule E) : Layer (Given E) (Reply S) (Bytes × Sig) Unit PrfCall.Ans Bool :=
  let ora (z : Oracle) : Prog (PrfCall ⊕ Oracle) (Two PrfCall.Ans Oracle.Ans) z.Ans := call (Sum.inr z)
  { σ := Play E × Unit, Z := Oracle, V := Oracle.Ans, ν := Oracle.dist
    first _ := (fun y => (y.1, y.2, ())) <$> opening F T N C ora
    host := answering S F T N C ora fun p x u => (·, u) <$> match x with
      | .oracle z => ora z
      | .hash x => pure (F.hash x)
      | .prf j x => keyed F C (fun c => call (Sum.inl c)) p j x
    last f g := verdict C ora signed f g.1 }
/-- The reduction to the hash, which lists what honest processes hash and searches the list for a collision. -/
def toCollision : Layer (Given E) (Reply S) (Bytes × Sig) Unit Nothing (Option (HashInput E × HashInput E)) :=
  let ora (z : Oracle) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inl z))
  { σ := Play E × List (HashInput E), Z := Cell, V := Cell.Ans, ν := Cell.dist
    first _ := (fun y => (y.1, y.2, [])) <$> opening F T N C ora
    host := answering S F T N C ora (listing F C ora fun c => call (Sum.inr (Sum.inr c)))
    last _ g := pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) }
/-- **From processes to single attempts.** At the change the layer notes the handle and the changed table. -/
def front : Layer (Given E) (Reply S) (Bytes × Sig) Wide.Handed (Staged (Wide.Call.Reply (E := E)) Change S.Choice) Wide.Output :=
  through (V := Nothing) (σ := (Digest × Table) × List (Thin E)) (τ := Table) (fun e => e.elim)
    (fun x g => (fun r => (r.1, g.1, r.2)) <$> fronting (named F g.1.1) T N C g.1.2 x g.2)
    (fun f => if weight f.2.h ≤ 55 then some f else none) none
    (fun i => (fun y => ((y.1.1, fun j => (y.1.2 j).map bare), y.2.1)) <$> (Resets.front F T N C).first i)
    (fun x t => (·, t) <$> early (fun z => wide (.ora z)) x) fill id
    fun d t => ((handle F T N d (d.table t), d.table t), [])
instance (x : Wide.Call E) : Nonempty x.Reply := by
  cases x <;> first | infer_instance | exact ⟨(Oracle.dist _).support_nonempty.some⟩
/-- The rules before the change. Oracle calls alone are answered. -/
def beforeChange {Z σ : Type} {R : Z → Type} (P : Wide.Setting E) (c : Wide.Code R E σ) :
    (x : Wide.Call E) → Wide.Memory E × σ → Prog Z R (x.Reply × Wide.Memory E × σ)
  | .ora z, s => c.serve P (.ora z) s
  | x, s => pure (any x, s)
/-- The keys of pairs after the change. -/
def picked (d : Change) (K : Party × Party → Key) : Party × Party → Key := fun p => if p.1 ∈ C ↔ p.2 ∈ C then K p else d.keys p
/-- **From single attempts to sums.** At the change the layer notes the handle, the changed table and the picked keys. -/
def imitate : Layer Wide.Handed (Staged (Wide.Call.Reply (E := E)) Change S.Choice) Wide.Output (Wide.Public engine)
    (Staged Sums.Call.Reply Change S.Choice) Wide.Output :=
  through (σ := Wide.Setting E × Wide.Memory E × Wide.Store E) (τ := (Wide.imitate F T N C).σ) Wide.Cell.law
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> (Wide.imitating s.1).serve s.1 x s.2) id none (Wide.imitate F T N C).first
    (fun x s => let P : Wide.Setting E := ⟨⟨F, T, N, s.1.1⟩, C, s.1.2⟩
      (fun r => (r.1, s.1, r.2)) <$> beforeChange P (Wide.imitating P) x s.2)
    (fun b s => ((fill b s.1.1, s.1.2), s.2)) id
    fun d s => let t := d.table s.1.1; (⟨⟨named F (handle F T N d t), T, N, t⟩, C, picked C d s.1.2⟩, s.2)
end Graupel.Resets.After
