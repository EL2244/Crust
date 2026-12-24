import Refine.Nilas.Proof.Seeded.Rows
import Nilas.Proof.UQuantum
/-! # The forgers of identity keys, and the shadows -/
noncomputable section
namespace Refine.Nilas.Seeded
open Common Fips204 Finset Nilas.U.Dropped
open Refine.Nilas.Code

theorem seededForgers_of (hc : Carried) (hr : CarriedRules) (hs : SecureStock) : SeededForgers := by
  intro Y G Λ S sn n qS U w qI p ok hK hI hS F
  refine ⟨fun A hA => ?_, fun A q d hh caps hA h65 => ?_⟩
  · have m : Nilas.Moves Y.P Y.I (S.model (toCode sn A)) qS U w := moves_toModel _ _ (moves_toCode sn A hA)
    have s := sends_around (Λ := Λ) (sends hI n p fun i => (m i).1)
    refine ⟨fun pk => s (pk, default), fun k => Law.calls_map.2 ?_, fun q hq hN hU => ?_⟩
    · rw [← one_mul qS]
      refine Hop.calls_via (s _) ?_
      rintro (y | m)
      exacts [⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩]
    · have b := ((hs Y G Λ S n qS U w qI ok hK hI).1 _ _ (hc Y (S.calls hK) sn n q qS U w A ok hS hA hq).2 hN hU).2 p
      exact ⟨fun pk => (b.1 pk).1, b.2⟩
  obtain ⟨-, h2, h3⟩ := hr Y (S.calls hK) sn n qS U w A.shadow (Rules.quantum q d hh) ok hS hA
    ((Hop.rulesMeet _ _ _ _ _).2 A q d hh caps)
    (by simp only [Rules.quantum, Gains.quantum]; positivity) (by simp only [Rules.quantum, Gains.quantum]; positivity)
  have m : Nilas.Moves Y.P Y.I (S.model (toCode sn A.shadow)) qS U w := moves_toModel _ _ h2
  have g : ((Gains.quantum q d hh).under (max · 1) (qS + 2)).Bounds Nilas.Move.isOracle (S.model (toCode sn A.shadow)) :=
    (bounds_toModel _ _ _ h3).1
  have own := (Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ qS fun i => (m i).1.law).2.2 _ _ (own_ge n qS w qI)
    (own_toEuf hI n p (c := Sum.isLeft) (kH := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl) fun i => (m i).1)
  have g' := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_euf (P := Y.P) (I := Y.I) n p)).1
    ⟨(([], (0, 0), []), ⟨[], [], fun _ => none, 0, []⟩)⟩ _ _ _ own g
  rw [← Nilas.Layers.toEuf_eq] at g'
  rw [show Mldsa.par Y.ids = ml65 by rw [h65]; rfl]
  refine Refine.Nilas.Code.root_le (gains_around g') (sends_around (sends hI n p fun i => (m i).1)) ?_ ?_ ?_ <;> funext k μ <;>
    simp only [Gains.under, Gains.quantum, id, max_self] <;> push_cast <;> ring_nf

theorem shadows_of (ha : Nilas.Solvers) (hb : Nilas.U.Solvers) : Shadows := fun Y sn => by
  refine ⟨fun X O u x s hx => ?_, fun R A => ⟨fewQ_shadow R A, fun q d h c => ?_⟩, fun A qS U w hA => ⟨fun R i => ?_, fun R q hq i => ?_,
    fun mat n qI hI => ?_⟩⟩
  · cases x with
    | stream z => exact ⟨pure (u (.inl z)), trivial, rfl⟩
    | code x =>
      cases x <;> try cases hx
      next z => exact ⟨call z, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    | offer => cases hx
    | commit => cases hx
  · rw [fewQ_eq]; exact ⟨c.1, fun i => tmap_caps _ _ _ _ _ _ _ (c.2 i)⟩
  · exact ⟨calls_map _ _ _ _ (hA i).1, calls_map _ _ _ _ (hA i).2.1,
      leaves_map' _ _ _ (fun o e => by unfold Output.drop; split_ifs <;> exact e) _ (hA i).2.2⟩
  · exact calls_map _ _ _ _ (hq i)
  · have m := moves_toModel mat _ (moves_toCode sn A hA)
    have a := (ha Y.P Y.I Y.row.widths n U w qI hI).2.1 _ fun i => (m i).2.2
    have b := (hb Y.P Y.I Y.row.widths ShortLived.Many.sigma0 n U w qI hI).1 _ fun i => (m i).2.2
    exact ⟨a.1, a.2, b.2⟩
end Refine.Nilas.Seeded
