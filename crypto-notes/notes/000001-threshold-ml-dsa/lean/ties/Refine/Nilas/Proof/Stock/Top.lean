import Refine.Nilas.Proof.Stock.Calls
import Refine.Nilas.Proof.Stock.Solve
import Refine.Nilas.Proof.Game.Rules
import Refine.Nilas.Proof.Game.Coins
/-! # The bound on the code with FIPS 204 as its identity scheme -/
noncomputable section
namespace Refine.Nilas.Code
open Common Fips204 Finset

variable {Y : Setting} {G : Stream} {Λ : Layout}
theorem outside_le (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) (n U w : ℕ) (f : ℝ) (mat) (A : Adversary Y) :
    Nilas.outside Y.P Y.I n w (toModel mat A) + f * stockTerms n U (toModel mat A) ≤ mainTerms Λ G n U w f (toModel mat A) :=
  add_le_add_left (add_le_add_left (sum_le_sum fun p _ => (coinsUnseen Y mat n p A _).trans_le (euf_le hK _)) _) _
theorem own_ge (n qS w qI : ℕ) : n * (1 * qI) + (1 * (Y.P.T + 5 + qI) + 0) * qS ≤ Nilas.own Y.P n qS w qI := by
  unfold Nilas.own; nlinarith [Nat.zero_le (qS * Y.P.T), Nat.zero_le (n * Y.P.T), Nat.zero_le ((w + Y.P.T) * (12 + qI))]
theorem sends {qI qS : ℕ} (hI : Nilas.Bounded Y.I qI) (n p : ℕ) {B : Nilas.Adversary Y.P Y.I}
    (h : ∀ i, (B i).Calls (fun x => !x.isOracle) qS) : Sends Sum.isLeft (Nilas.toEuf Y.P Y.I n p B) qS := by
  rw [Nilas.Layers.toEuf_eq]
  refine (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_euf n p)).2.1 B qS ?_
  simpa using own_toEuf hI n p (c := fun x => !x.isLeft) (kH := 0) (kS := 1) (fun _ => le_rfl) (fun _ => le_rfl) h
theorem sends_around {F : Y.I.Forger (Bytes × Bytes)} {N : ℕ} (h : Sends Sum.isLeft F N) :
    Sends Sum.isLeft (fun pk : Bytes × Vector R 6 => around Λ F pk.1) N :=
  fun pk => by
    rw [← one_mul N]
    refine Hop.calls_via (h pk.1) ?_
    rintro (y | m)
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]

theorem stockCalls : StockCalls := fun _ _ _ S hK => ⟨S.calls hK, rfl, rfl⟩
theorem secureStock_of (h : SecureAtRows) : SecureStock := by
  intro Y G Λ S n qS U w qI ok hK hI
  obtain ⟨h1, h2⟩ := h Y (S.calls hK) n qS U w qI ok hI
  refine ⟨fun A q hA hN hU => ⟨(h1 A q hA hN hU).trans (add_le_add_left (ENNReal.ofReal_le_ofReal
      (add_le_add_left (outside_le hK n U w _ _ _) _)) _), fun p => ?_⟩,
    fun A q d hh N caps hA hN hd hU hN' => ⟨(h2 A q d hh N caps hA hN hd hU hN').trans (add_le_add_left (ENNReal.ofReal_le_ofReal
      (add_le_add_left (add_le_add_left (outside_le hK n U w _ _ _) _) _)) _), fun p h65 => ?_⟩⟩
  · have c : Nilas.Counted Y.P Y.I (S.model A) q qS U w := counted _ A hA
    have calls : ∀ pk, (forger Λ n p (S.model A) pk).Calls (·.isLeft) (Nilas.calls Y.P n q qS w qI) ∧
        (forger Λ n p (S.model A) pk).Calls (·.isRight) qS := fun pk =>
      ⟨calls_around (fun _ _ => rfl) (fun pk => (calls_toEuf hI n p (kH := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl)
        (fun i => (c i).1) (fun i => (c i).2.1) pk).mono (by
          have := own_ge (Y := Y) n qS w qI
          unfold Nilas.calls; unfold Nilas.own at this; omega)) pk,
      calls_around (fun _ _ => rfl) (fun pk => (calls_toEuf hI n p (kH := 0) (kS := 1) (fun _ => le_rfl) (fun _ => le_rfl)
        (fun i => (c i).1) (fun i => (c i).2.1) pk).mono (by simp)) pk⟩
    refine ⟨calls, fun h65 hS => ?_⟩
    rw [show Mldsa.par Y.ids = ml65 by rw [h65]; rfl, standardIsReal]
    have b := (Fips204.derivedBack false false G Mldsa.used _ _ (fun pk => forger Λ n p (S.model A) pk.1) (by decide) (by decide)
      (by decide) fun pk => calls pk.1).1
    have l := loss_le (G := G) hN hS
    exact b.trans ((add_le_add_right l _).trans_eq (add_assoc ..).symm)
  · have m : Nilas.Moves Y.P Y.I (S.model A.shadow) qS U w := moves_toModel _ _ hA
    have g : (Gains.quantum q d hh).Bounds Nilas.Move.isOracle (S.model A.shadow) :=
      (bounds_toModel _ _ _ ((Hop.rulesMeet _ _ _ _ _).2 A q d hh caps)).1
    have own := (Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ qS fun i => (m i).1.law).2.2 _ _ (own_ge n qS w qI)
      (own_toEuf hI n p (c := Sum.isLeft) (kH := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl) fun i => (m i).1)
    have g' := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_euf (P := Y.P) (I := Y.I) n p)).1
      ⟨(([], (0, 0), []), ⟨[], [], fun _ => none, 0, []⟩)⟩ _ _ _ own g
    rw [← Nilas.Layers.toEuf_eq] at g'
    rw [show Mldsa.par Y.ids = ml65 by rw [h65]; rfl]
    refine root_le (gains_around g') (sends_around (sends hI n p fun i => (m i).1)) ?_ ?_ ?_ <;> funext k μ <;>
      simp only [Gains.under, Gains.quantum, id, max_self] <;> push_cast <;> ring_nf
end Refine.Nilas.Code
