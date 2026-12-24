import Rime.Reasons.Statement.Streams
/-! # Rime with reasons: the right sides read the named solvers alone -/
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Common Rime.Bound Rime.Keygen
theorem complete : Complete := fun ρ W U dl y weak B B' h m v N => by
  obtain ⟨hi, hr⟩ := h
  have e1 i : (toSigner W.identity i).run ((Shell.toEuf (signer ρ W)).run B) = (toSigner W.identity i).run ((Shell.toEuf _).run B') := (hi i).1
  have e2 i : (toSigner W.identity i).run ((Shell.toEuf (signer ρ W)).run ((Whole.toRec _).run B)) =
    (toSigner W.identity i).run ((Shell.toEuf _).run ((Whole.toRec _).run B')) := (hi i).2.1
  have e3 i d : Rime.Identity.forger (signer ρ W) i d B = Rime.Identity.forger (signer ρ W) i d B' := ((hi i).2.2 d).1
  have e4 i d : Rime.Identity.forger (signer ρ W) i d ((Whole.toRec _).run B) = Rime.Identity.forger (signer ρ W) i d ((Whole.toRec _).run B') :=
    ((hi i).2.2 d).2
  have e5 r j i : (toPair W.kem (ρ.n ^ 2) j i).run ((toKem (signer ρ W) (Model.claim weak) U dl).run ((upper U dl (signer ρ W) r).run B)) =
    (toPair W.kem (ρ.n ^ 2) j i).run ((toKem (signer ρ W) (Model.claim weak) U dl).run ((upper U dl (signer ρ W) r).run B')) := (hr r).1 j i
  have e6 r i : (toKey W.prf i).run ((toPrf (signer ρ W) (Model.claim weak) U dl).run ((upper U dl (signer ρ W) r).run B)) =
    (toKey W.prf i).run ((toPrf (signer ρ W) (Model.claim weak) U dl).run ((upper U dl (signer ρ W) r).run B')) := (hr r).2.1 i
  have e7 r : (Core.toKey (Core.Many.frame ρ W y.tries) (.claim weak)).run ((Core.Many.toIdeal U).run ((Share.toSums U).run ((toDealt (signer ρ W) U dl r).run B))) =
    (Core.toKey (Core.Many.frame ρ W y.tries) (.claim weak)).run ((Core.Many.toIdeal U).run ((Share.toSums U).run ((toDealt (signer ρ W) U dl r).run B'))) := (hr r).2.2.1
  have e8 r : (Core.toSis (Core.Many.frame ρ W y.tries)).run ((Core.Many.toIdeal U).run ((Share.toSums U).run ((toDealt (signer ρ W) U dl r).run B))) =
    (Core.toSis (Core.Many.frame ρ W y.tries)).run ((Core.Many.toIdeal U).run ((Share.toSums U).run ((toDealt (signer ρ W) U dl r).run B'))) := (hr r).2.2.2.1
  have e9 r : rename ((Core.toMu (Core.Many.frame ρ W y.tries)).run ((Core.Many.toIdeal U).run ((Share.toSums U).run ((toDealt (signer ρ W) U dl r).run B)))) =
    rename ((Core.toMu (Core.Many.frame ρ W y.tries)).run ((Core.Many.toIdeal U).run ((Share.toSums U).run ((toDealt (signer ρ W) U dl r).run B')))) := (hr r).2.2.2.2.1
  have w1 : decide (Model.claim weak = .weak) = weak := by cases weak <;> simp [Model.claim]
  have w2 : Model.claim weak ≠ .strong := by cases weak <;> simp [Model.claim]
  have M r v N : masked U y weak ((toDealt (signer ρ W) U dl r).run B) v N = masked U y weak ((toDealt (signer ρ W) U dl r).run B') v N := by
    unfold masked Core.Many.bound Core.endBound Core.unsetBound Core.endAdv
    simp only [e7, e8, e9]
  have R r v a b x : solvers.run (signer ρ W) (Model.claim weak) U dl B v a b r x = solvers.run (signer ρ W) (Model.claim weak) U dl B' v a b r x := by
    have a5 : (∑ j ∈ Finset.range ((setting ρ W).n ^ 2), ∑ i, cca (setting ρ W).W.kem ((toPair (setting ρ W).W.kem ((setting ρ W).n ^ 2) j i).run ((solvers.toKem (signer ρ W) (Model.claim weak) U dl).run ((upper U dl (signer ρ W) r).run B)))) =
        ∑ j ∈ Finset.range ((setting ρ W).n ^ 2), ∑ i, cca (setting ρ W).W.kem ((toPair (setting ρ W).W.kem ((setting ρ W).n ^ 2) j i).run ((solvers.toKem (signer ρ W) (Model.claim weak) U dl).run ((upper U dl (signer ρ W) r).run B'))) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => congrArg _ (e5 r j i)
    have a6 : (∑ i, prf (setting ρ W).W.prf ((toKey (setting ρ W).W.prf i).run ((solvers.toPrf (signer ρ W) (Model.claim weak) U dl).run ((upper U dl (signer ρ W) r).run B)) ())) =
        ∑ i, prf (setting ρ W).W.prf ((toKey (setting ρ W).W.prf i).run ((solvers.toPrf (signer ρ W) (Model.claim weak) U dl).run ((upper U dl (signer ρ W) r).run B')) ()) :=
      Finset.sum_congr rfl fun i _ => congrArg _ (congrFun (e6 r i) ())
    unfold Solvers.run
    simp only [a5, a6]
  have a1 : (∑ i, euf (setting ρ W).W.identity ((toSigner (setting ρ W).W.identity i).run ((solvers.toEuf (signer ρ W)).run B))) =
      ∑ i, euf (setting ρ W).W.identity ((toSigner (setting ρ W).W.identity i).run ((solvers.toEuf (signer ρ W)).run B')) :=
    Finset.sum_congr rfl fun i _ => congrArg _ (e1 i)
  have a2 : (∑ i, euf (setting ρ W).W.identity ((toSigner (setting ρ W).W.identity i).run ((Shell.toEuf (signer ρ W)).run ((Whole.toRec _).run B)))) =
      ∑ i, euf (setting ρ W).W.identity ((toSigner (setting ρ W).W.identity i).run ((Shell.toEuf (signer ρ W)).run ((Whole.toRec _).run B'))) :=
    Finset.sum_congr rfl fun i _ => congrArg _ (e2 i)
  have M' r v N : masked U y weak ((Keygen.toDealt (signer ρ W) U dl r).run B) v N = masked U y weak ((Keygen.toDealt (signer ρ W) U dl r).run B') v N := M r v N
  cases m
  · refine ⟨?_, ?_⟩
    · unfold terms Bound.termsMasked Bound.whole Solvers.terms
      simp only [w1, w2, if_false, M, R, a1]
    · unfold heading Whole.heading
      simp only [a2]
  · refine ⟨?_, ?_⟩
    · unfold terms Model.Identity.termsMasked Model.Identity.whole Model.Identity.keyed Model.Identity.identity
      simp only [w1, w2, if_false, M, R, e3]
    · unfold heading Model.Identity.heading Model.Identity.identity
      simp only [e4]
end Rime.Reasons
