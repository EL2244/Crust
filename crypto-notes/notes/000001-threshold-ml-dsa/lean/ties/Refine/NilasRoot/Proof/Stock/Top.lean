import Refine.NilasRoot.Proof.Stock.Coins
import Refine.Nilas.Proof.Stock.Top
/-! # Under a root, with FIPS 204 as the identity scheme: the proof -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Fips204 Finset Refine.Nilas Refine.Nilas.Code

theorem secureStock_of (hc : Carried) (hs : SecureAtRows) : SecureStock := by
  intro Y G Λ S Z₀ _ root F W n q N U w w₀ qI A ok hK nd hA hI hV hw mat J D B test q' hN hU
  let C := S.calls hK
  have s := hs Y Z₀ root F C W n q N U w w₀ qI A ok nd hA hI hV hw hN hU
  obtain ⟨-, -, cnt⟩ := hc Y Z₀ root F C W n A ok nd
  have c : Nilas.Counted Y.P Y.I B q' N U w := (cnt q N U w w₀ qI hA hI hV hw).1
  have out : Nilas.outside Y.P Y.I n w B + 1.004 * stockTerms n U B ≤ mainTerms Λ G n U w 1.004 B :=
    add_le_add_left (add_le_add_left (sum_le_sum fun p _ =>
      (coinsUnseen Y Z₀ root F S.toOutside W mat n p A _).trans_le (euf_le hK _)) _) _
  refine ⟨s.trans (add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _), fun p => ?_⟩
  · show J.rootTerm D + Nilas.outside Y.P Y.I n w B + 1.004 * stockTerms n U B + _ ≤ _
    linarith
  have calls : ∀ pk, (forger Λ n p B pk).Calls (·.isLeft) (Nilas.calls Y.P n q' N w qI) ∧
      (forger Λ n p B pk).Calls (·.isRight) N := fun pk =>
    ⟨calls_around (fun _ _ => rfl) (fun pk => (calls_toEuf hI n p (kH := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun i => (c i).1) (fun i => (c i).2.1) pk).mono (by
        have := own_ge (Y := Y) n N w qI
        unfold Nilas.calls; unfold Nilas.own at this; omega)) pk,
    calls_around (fun _ _ => rfl) (fun pk => (calls_toEuf hI n p (kH := 0) (kS := 1) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun i => (c i).1) (fun i => (c i).2.1) pk).mono (by simp)) pk⟩
  refine ⟨calls, fun h65 hS => ?_⟩
  rw [show Mldsa.par Y.ids = ml65 by rw [h65]; rfl, standardIsReal]
  have b := (Fips204.derivedBack false false G Mldsa.used _ _ (fun pk => forger Λ n p B pk.1) (by decide) (by decide)
    (by decide) fun pk => calls pk.1).1
  have l := loss_le (G := G) hN hS
  exact b.trans ((add_le_add_right l _).trans_eq (add_assoc ..).symm)

theorem secureStockQuantum_of (hr : SecureAtRowsQuantum) : SecureStockQuantum := by
  intro Y G Λ S Z₀ _ root F W n N U w w₀ qI A q d h M ok hK nd caps hA hI hV hw mat J D B test h' hM hd hU hM'
  let C := S.calls hK
  have hv : (Rules.quantum q d h).Bounds Move.isOracle A.shadow := (Hop.rulesMeet _ _ _ _ _).2 A q d h caps
  have s := hr Y Z₀ root F C W n N U w w₀ qI A q d h M ok nd hA caps hI hV hw hM hd hU hM'
  have b := bounds_toJoin (C := C) (n := n) F W _ (fun i => (hA i).1) hV hv
  have out : Nilas.outside Y.P Y.I n w B + 1.006 * stockTerms n U B ≤ mainTerms Λ G n U w 1.006 B :=
    add_le_add_left (add_le_add_left (sum_le_sum fun p _ =>
      (coinsUnseen Y Z₀ root F S.toOutside W mat n p A.shadow _).trans_le (euf_le hK _)) _) _
  refine ⟨s.trans (add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _), fun p => ?_⟩
  · show J.rootTerm D + Nilas.outside Y.P Y.I n w B + 1.006 * stockTerms n U B + _ + _ ≤ _
    linarith
  obtain ⟨m, -, rr⟩ := ((under n F nd).2 (toJoin F W C.mat A.shadow)).2 N U w w₀ qI hI hw fun i => moves_toJoin (C := C) (n := n) F W (hA i) hV
  refine ⟨fun pk => sends_around (sends hI n p fun i => (m i).1) (pk, .replicate 6 (.replicate 256 0)), fun h65 => ?_⟩
  have g : ((((Rules.quantum q d h).under id (test * (N + 2))).under (max · 1) ((w₀ + test) * (N + 2))).toGains).Bounds
      Nilas.Move.isOracle B := (rr _ b).1
  have own := (Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ N fun i => (m i).1.law).2.2 _ _ (own_ge n N w qI)
    (own_toEuf hI n p (c := Sum.isLeft) (kH := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl) fun i => (m i).1)
  have g' := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_euf (P := Y.P) (I := Y.I) n p)).1
    ⟨(([], (0, 0), []), ⟨[], [], fun _ => none, 0, []⟩)⟩ _ _ _ own g
  rw [← Nilas.Layers.toEuf_eq] at g'
  rw [show Mldsa.par Y.ids = ml65 by rw [h65]; rfl]
  refine root_le (gains_around g') (sends_around (sends hI n p fun i => (m i).1)) ?_ ?_ ?_ <;> funext k μ <;>
    simp only [h', Rules.under, Rules.quantum, Gains.under, Gains.quantum, id, max_self] <;> push_cast <;> ring_nf
end Refine.NilasRoot.Code
