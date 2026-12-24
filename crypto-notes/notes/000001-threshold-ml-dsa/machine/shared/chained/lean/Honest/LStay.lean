import Honest.Links
import Honest.BFollow
import Honest.FPhase
/-! Phases chain. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
attribute [local irreducible] session phase Crew.after

theorem stays : Stays := by
  intro o U C k x d a wh un l
  dsimp only
  intro h0 hl hf
  have all : ∀ n, n ≤ l.length → ∃ un', Ready o U C.hd k x d a (session o U C 20).rs wh un' ((l.take n).flatMap (·.1)) n (C.after o U (l.take n)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨un, h0⟩
    | succ n ih =>
      intro hn
      obtain ⟨u, r⟩ := ih (by omega)
      generalize e : l[n]'(by omega) = z
      obtain ⟨I, M⟩ := z
      have g : l[n]? = some (I, M) := by rw [List.getElem?_eq_getElem (by omega), e]
      obtain ⟨f1, f2, f3, f4, f5⟩ := hf n I M g
      obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := (U.par C.hd).S) (by have := r.ok.1.1.S_len; omega)
      have eu := (r.partySlot i hi).2.2.2.2.2.2.2.2.2.2.1
      have Q := (phase_ok o U C.hd k x d a _ wh u _ n _ I M r (by omega) f1 (fun c hc => eu ▸ f2 i hi c hc) f3 f4).2
      have ln : (l.take n).length = n := by rw [List.length_take]; omega
      rw [List.take_add_one, g, Option.toList_some, after_snoc, ln, List.flatMap_append, List.flatMap_singleton]
      dsimp only at Q ⊢
      generalize ep : evalH o.H (picksOf _ _ _ _ _ _ _ _) = p at Q f5
      cases p with
      | none => exact ⟨_, Q.2⟩
      | some L =>
        have T := (Q (f5 L rfl)).2
        generalize selected x d _ = sel at T
        cases sel with
        | none => exact ⟨_, T⟩
        | some g => exact ⟨_, T.1⟩
  have := all l.length (Nat.le_refl _)
  rwa [List.take_length] at this
end Threshold.Moulin.Hon
