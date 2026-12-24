import Moulin.Engine.Party
import MoulinUnaided.Proof.EngineWitness.More
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.More
open Classical Finset
variable {G : Setup}
  {t : Moulin.Engine.Task G} {e e' : Echo} {i j h : Party G}
  {c : ℕ}

theorem mem_cast : j ∈ cast t ↔ j ∈ (t.old ∪ t.new) \ G.C := by
  simp only [cast, honest, List.mem_append, mem_sort, mem_sdiff, mem_union]; tauto
theorem cast_nodup (t : Moulin.Engine.Task G) : (cast t).Nodup := List.Nodup.append (sort_nodup _ _) (sort_nodup _ _) fun j a b =>
  (mem_sdiff.1 (mem_sdiff.1 ((mem_sort _).1 b)).1).2 (mem_sdiff.1 ((mem_sort _).1 a)).1
theorem cast_ne {c'} (hc : (cast t)[c]? = some j) (hi : (cast t)[c']? = some i) (ne : c' ≠ c) : i ≠ j := fun e => ne
  ((List.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1 (cast_nodup t)).1 (hi.trans (e ▸ hc.symm)))

end MoulinUnaided.Engine.Witness.More
