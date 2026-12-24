import Refine.Stateless.Proof.RoundsOpen
import Refine.Stateless.Proof.RoundsBegin
import Refine.Stateless.Proof.RoundsChecks
import Refine.Stateless.Proof.RoundsFirst
import Refine.Stateless.Proof.RoundsSets
/-! # The claims on rounds -/
namespace Refine.Stateless
open nunatak_stateless

theorem rounds [nunatak_stateless.Ext] {O : Oracles} {T : Streams} {K : Keys} {e : Stateless.Party} {k : keys.Keys}
    (hw : Words64) (R : Runs O) (D : Draws T) (hm : K.Z.mac = O.mac) (hk : HoldsKeys K e k) : Rounds T O K e k where
  opens := Round.opens_spec hw R D
  begins := Round.begins D hk
  first := Round.first hw R D hm hk
  leads := Round.leads hw R D hm hk
  early r p v y r' := ⟨fun h => ⟨(Round.early r p v y r').1 h, Round.dealer_tops _ h⟩, fun hr h =>
    ⟨((Round.early r p v y r').2 hr h).1, ((Round.early r p v y r').2 hr h).2, (Round.evaluator_tops hr _ h).1,
      (Round.evaluator_tops hr _ h).2.1⟩⟩
  tops r p v o r' hn hx := ⟨fun h => (Round.evaluator_tops (by rw [hn]; omega) _ h).2.2 hn hx o rfl, fun h =>
    have a := Round.dealer_macs D hn _ h o rfl
    ⟨a.1, fun j u hj eu lu => by
      obtain rfl | rfl : j = 0#usize ∨ j = 1#usize := by scalar_tac
      exacts [a.2.1 u eu lu, a.2.2 u eu lu]⟩⟩
  deals := Round.deals
  binds := Round.binds R D hk
  takes r p o r' hn h j hj := by convert Round.takes r p o r' hn h j hj; rfl
  hears r p v o r' _ _ := Round.hears r p v o r'
  waits r p v _ _ h := by convert Round.waits (k := k) hw r p v h
  verdicts r p h₁ h₂ := by
    have := Round.verdicts D hk r p h₁ h₂
    by_cases c : r.role = .First <;> simp only [c, if_true, if_false] at this ⊢ <;> exact this
  masks r x y r' hx h := by
    have := Round.masks D r x y r' hx h
    by_cases c : r.role = .First <;> simp only [c, if_true, if_false] at this ⊢ <;> exact this
  done := Round.done
  shut := Round.shut
  step r d x p v y r₁ told hd hx ho hv hy := Round.step hw R D hm hk r d x p v y r₁ told hd hx ho hv (by convert hy)
  rounded r p v h r₁ hr hx hn hu := by convert Round.rounded hw r p v h r₁ hr hx hn (by convert hu)
  late := Round.late hw

end Refine.Stateless
