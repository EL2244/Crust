import Aggregate.Outer.Proof.Oracle.Unique
open Compressed

open Classical

namespace Aggregate.Iop.Oracle

variable {T : Sorts}

def Game.Recorded (G : Game T) (D : DB (Cell T) T.Val) (st : Start T) : Prop :=
  (∀ i < (G.msgPtrs st).length, (G.msgLists D st i).Nonempty) ∧
    ∀ p dg, G.Points D (.first st) p dg → G.shape st p ≠ none → (G.words D (.first st) p).Nonempty

namespace Game

variable (G : Game T) (D : DB (Cell T) T.Val)

variable {G D} {D' : DB (Cell T) T.Val}

theorem Recorded.view_eq [Fintype T.Val] {N : Nums} (hR : Rules G N) {st : Start T}
    (h : G.Recorded D st) (hW : D.Within D') (hst : ¬ G.system.ST D') :
    G.view D' (.first st) = G.view D (.first st) := by
  have step : ∀ {p dg ws}, G.Points D (.first st) p dg → ws ∈ G.words D' (.first st) p →
      ws ∈ G.words D (.first st) p := by
    intro p dg ws hp hws
    obtain ⟨ws₀, h₀⟩ := h.2 p dg hp (by
      obtain ⟨-, -, lab, -, hs, -⟩ := hws
      exact fun hn => by simp [Chain.start, hn] at hs)
    rwa [words_unique hst _ p hws (words_mono hW _ p h₀)]
  have pts : ∀ {p dg}, G.Points D' (.first st) p dg → G.Points D (.first st) p dg := by
    intro p dg hp
    induction hp with
    | cap hpre hc => exact .cap hpre hc
    | kid hp hr hk ih =>
      obtain ⟨dg₀, hp₀, hr₀⟩ := step ih ⟨_, hp, hr⟩
      exact .kid hp₀ hr₀ hk
  have hw : G.words D' (.first st) = G.words D (.first st) := funext fun p =>
    Set.Subset.antisymm (fun ws hws => step (pts hws.choose_spec.1) hws) (words_mono hW _ p)
  have hr : G.msgLists D' st = G.msgLists D st := funext fun i => by
    refine Set.Subset.antisymm (fun ρ hρ => ?_) (msgLists_mono hW st i)
    obtain ⟨ρ₀, h₀⟩ := h.1 i (by
      obtain ⟨-, u, -, hd⟩ := hρ
      exact (List.getElem?_eq_some_iff.mp hd).1)
    rwa [msgLists_unique hR hst st i hρ (msgLists_mono hW st i h₀)]
  simp only [view, Chain.vals, Chain.start, hw, hr]

end Game

end Aggregate.Iop.Oracle
