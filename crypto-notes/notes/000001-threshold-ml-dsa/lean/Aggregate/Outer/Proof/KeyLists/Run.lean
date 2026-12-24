import Aggregate.Outer.Proof.Cells.Unique
import Aggregate.Outer.Statement.BaseField
import Aggregate.Outer.Statement.Queries

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.CompileOuter

open Compressed (DB)
open Aggregate.Iop.Compile Aggregate.Iop.Chains

def IsChal {Row S : Type} : Iop Row S → Prop
  | .chal .. => True
  | _ => False

theorem head_free {U Y Row S : Type} {q : FlatQ U Y Row S} {ws : ℕ → ℕ → Row} {a a' m : ℕ → U}
    {y : Y} {tl : List ((ℕ → U) × Y)} {P : ℕ × ℕ → Prop} (h : IsChal q.iop)
    (h1 : q.Accepts ws ((a, y) :: tl) m) (h2 : ∀ p ∈ q.places ws ((a, y) :: tl) m, P p) :
    q.Accepts ws ((a', y) :: tl) m ∧ ∀ p ∈ q.places ws ((a', y) :: tl) m, P p := by
  cases q with
  | chal C μ take k => exact ⟨h1, h2⟩
  | _ => exact h.elim

theorem list_eq {T : Sorts} {G : Game T} {D : DB (Cell T) T.Val} {r : Run T} {l : T.Keys}
    (h : G.Accepted D r) (hst : ¬ G.system.sys.ST D) (hl : G.Ready D r.chain l) : r.list = l := by
  obtain ⟨hf, u, c', hu, hc, hfield⟩ := h.1.2.2 (.keys r.list) rfl
  have hc' : c' ∈ r.chain.cells := hc.resolve_left fun hh => by
    cases c' with
    | round => exact hh
    | _ => simp [Game.field, Cell.label] at hfield
  exact Cell.keys.inj ((root_unique T G D hst).2 _ _ _ hl.1 (.down (.own hc') hf hu hfield) hl.2.2 rfl)

end Aggregate.Iop.CompileOuter
