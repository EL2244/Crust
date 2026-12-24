import Rime.Estimates.Repair.Proof.CoverTop
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfIdeal
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfWalk
namespace Rime.Estimates.Repair.Still.Keygen
open Classical
theorem Prf.cov {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} (fit : Fit T C' ld w) : Prf.Cov C' ld := by
  have cv := (covered G C' fit.wide fit.sub).1
  refine ⟨Prf.honest_lead C' ld fit, fit.lead, cv.1, cv.2.2, fun C hC => ?_⟩
  cases e : dealer C with
  | some j =>
    refine ⟨j, rfl, fun a => ?_⟩
    have := List.find?_some e; simp at this; exact this (cv.2.1 C hC a)
  | none =>
    exfalso
    have h := List.find?_eq_none.1 e
    have s : (Finset.univ : Finset (Party G)) ⊆ C.1 := fun x _ => by simpa using h x (List.mem_finRange x)
    have := Finset.card_le_card s
    rw [C.2, Finset.card_univ, Fintype.card_fin] at this; have := fit.pos; have := fit.le; omega
theorem randoms (tl : Tools) : Randoms @toPrf := fun G T c C' ld _ B _ _ fit _ _ => by
  have a := (Prf.nine_le C' ld (Prf.cov fit) c B).trans (Prf.spare_le C' ld fit.count (Prf.cov fit) c B)
  have b := (Prf.le_drawn C' ld c B).trans (Prf.drawn_le C' ld fit.count c B)
  have := (abs_le.1 ((tl.prfs G.W.prf).1 (HiddenKey G) ((toPrf T c C' ld).run B))).2
  beta_reduce
  linarith
end Rime.Estimates.Repair.Still.Keygen
