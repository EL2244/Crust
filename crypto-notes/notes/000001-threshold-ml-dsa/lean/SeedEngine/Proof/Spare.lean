import SeedEngine.Statement.Spare
import SeedEngine.Proof.Covers
import SeedEngine.Proof.Slots
import SeedEngine.Proof.CheckRing

/-! # Covers by Lagrange sums, reduction of packed places, and weights across slots -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Polynomial Points
open scoped ENNReal

/-- A Lagrange sum over enough points with unit differences gives the value of a polynomial. -/
theorem lagrange_eval {ι R : Type} [CommRing R] (x : ι → R) (T : Finset ι) (apart : ∀ i ∈ T, ∀ k ∈ T, i ≠ k → IsUnit (x i - x k))
    {g : R[X]} (hd : g.natDegree < #T) {v : ι → R} (hv : ∀ u ∈ T, v u = g.eval (x u)) (z : R) : lagrange x T v z = g.eval z := by
  rw [← Check.interpolate apart hd z]
  exact sum_congr rfl fun u hu => by rw [hv u hu, mul_comm]; rfl

/-- A map of rings keeps the inverse of a unit. -/
theorem map_ringInverse {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {a : R} (h : IsUnit a) :
    ρ (Ring.inverse a) = Ring.inverse (ρ a) := by
  obtain ⟨u, rfl⟩ := h
  rw [Ring.inverse_unit, show ρ u = Units.map ρ.toMonoidHom u from rfl, Ring.inverse_unit]
  rfl

section Reduce
variable {H R R' σ : Type} [CommRing R] [CommRing R'] [Fintype σ] {π : Points H R} {S : Slots π σ} {π' : Points H R'}
  {S' : Slots π' σ} {ρ : R →+* R'} (hx : ∀ j, ρ (π.x j) = π'.x j) (ha : ∀ s, ρ (S.a s) = S'.a s)
include hx ha

omit [Fintype σ] in
theorem map_decode (M : Finset H) (m : H → R) (s : σ) : ρ (S.decode M m s) = S'.decode M (fun j => ρ (m j)) s := by
  simp only [Slots.decode, Points.weight, map_sum, map_mul, map_prod]
  refine sum_congr rfl fun j _ => congrArg (· * _) (prod_congr rfl fun l hl => ?_)
  rw [map_ringInverse ρ (π.apart _ _ (mem_erase.1 hl).1.symm), map_sub, map_sub, hx, hx, ha]

theorem map_cover (M : Finset H) (F : Finset (Finset H)) (w : Finset H → R) (j : H) :
    ρ (S.cover M F w j) = S'.cover M F (fun B => ρ (w B)) j := by
  simp only [Slots.cover, Slots.word, map_sum, map_mul, map_prod, map_sub, hx, ha]
end Reduce

namespace Cover
variable {H R σ : Type} [Fintype H] [CommRing R] [Fintype R] [Fintype σ] {S : Covering H R σ} (P : S.Place → S.Label → H → R) {f : ℕ}

theorem step_direct (ok : S.Ok f) (c : S.Send) (s : S.Log) : Hidden.Shows (unif (Table S)) (Fits P s) (ans P c · s)
    ((S.direct (fun p g => S.slots.decode univ (P p g)) fun p g l => P p g l).answer c s) := by
  unfold ans; dsimp only [Covering.direct]
  split_ifs with h hl
  · exact (fresh P ok h hl).map fun m => (some m, s.note c m)
  · refine Hidden.shows_const fun w k => ?_
    have sub : Disjoint S.corrupt (s.earlier c) := disjoint_right.2 fun l hl => by
      obtain ⟨z, e⟩ := (mem_filter.1 hl).2
      exact (k _ _ _ _ e).1
    have pos : 0 < Fintype.card H := Fintype.card_pos_iff.2 ⟨c.j⟩
    rw [lagrange_eval _ _ ?_ (g := through S.pts univ (msg P w c.p c.g)) ?_ ?_, through_point _ _ (mem_univ _)]
    · rintro (i | i) - (k | k) - ne
      · exact S.slots.apart i k fun e => ne (e ▸ rfl)
      · exact S.slots.slot i k
      · exact (S.slots.slot k).symm i
      · exact S.pts.apart i k fun e => ne (e ▸ rfl)
    · have d := degree_through S.pts univ (msg P w c.p c.g)
      have := card_add_card_compl S.corrupt
      rw [card_disjSum, card_union_of_disjoint sub, card_univ]
      rw [card_univ] at d
      by_cases z : through S.pts univ (msg P w c.p c.g) = 0
      · rw [z, natDegree_zero]; omega
      · have := (natDegree_lt_iff_degree_lt z).2 d
        omega
    · rintro (i | l) hl
      · exact (congrFun (decode_msg P ok w c.p c.g) i).symm.trans (decode_eq ..)
      · rw [Sum.elim_inr, Sum.elim_inr, through_point _ _ (mem_univ _)]
        split_ifs with a
        · exact (msg_corrupt P w _ _ a).symm
        · obtain ⟨z, e⟩ := (mem_filter.1 ((mem_union.1 (inr_mem_disjSum.1 hl)).resolve_left a)).2
          rw [e, ← (k _ _ _ _ e).2]; rfl
  · exact Hidden.shows_const fun _ _ => rfl
end Cover

theorem coversDirect : CoversDirect := fun _ _ _ _ _ _ _ _ _ ok P _ A =>
  Hidden.law_eq (Cover.real_answer P) (fun c s w w' _ => Cover.next P c s w w') (Cover.step_direct P ok)
    (fun _ _ _ _ _ e => by cases e) A

theorem coversReduced : CoversReduced := fun H R R' σ _ _ _ _ _ _ S f ok π T ρ onto hx ha P α A => by
  simp only [map_decode hx ha]
  rw [← coversDirect H R' σ S f ok (fun p g l => ρ (P p g l)) α A]
  let φ : (S.Place → S.Label → Finset H → R) →+ (S.Place → S.Label → Finset H → R') :=
    ⟨⟨fun w p g B => ρ (w p g B), by funext p g B; simp⟩, fun w w' => by funext p g B; simp⟩
  have u := Check.unif_map_onto φ fun w => ⟨fun p g B => surjInv onto (w p g B), by funext p g B; exact surjInv_eq onto _⟩
  have run := lawWith_abs (h := (S.reduced T ρ P).answer) (h' := (S.real fun p g l => ρ (P p g l)).answer)
    (fun s => (φ s.1, s.2)) (fun c s => by
      dsimp only [Covering.reduced, Covering.real]
      rw [PMF.pure_map, map_add, map_cover hx ha]
      split_ifs <;> rfl) A
  refine ext_mean fun g => ?_
  rw [Env.mean_law, Env.mean_law]
  refine (mean_map _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
  rw [← u, mean_map]
  refine mean_congr _ fun w _ => Eq.trans ?_ (congrArg (mean · fun r => g r.1) (run (w, fun _ _ => none)))
  rw [mean_map]

theorem packedReduced : PackedReduced := fun H R R' σ _ _ _ π S π' S' ρ hx ha f M family w y τ hM hB hy => funext fun s => by
  rw [← map_decode hx ha, packed H R σ π S f M family w y τ hM hB hy]

theorem slotWeights : SlotWeights := fun H R σ I _ _ _ _ _ π S f T p δ hf hp => by
  have test (χ : σ → I → R) := slotTest H R σ π S f T (fun s j => ∑ i, χ s i * p s i j) (fun s => ∑ i, χ s i * δ s i) hf
    fun s => Shares.sum univ fun i _ => (hp s i).const_mul _
  refine ⟨fun hT ne => ?_, fun h0 χ => (test χ).2 (by funext s; simp [h0])⟩
  have := (blinds R (σ × I) fun a => δ a.1 a.2 * ∏ j ∈ T, Ring.inverse (S.a a.1 - π.x j)).2 (fun e => ne (funext₂ fun s i =>
    (IsUnit.prod_iff.2 fun j _ => (S.slot s j).ringInverse).mul_left_eq_zero.1 (congrFun e (s, i)))) 0
  refine le_trans (mean_ind_mono _ fun χ _ fits => ?_)
    ((mean_unif_congr (Equiv.curry σ I R).symm fun b => ind (∑ a, b a * (δ a.1 a.2 * ∏ j ∈ T, Ring.inverse (S.a a.1 - π.x j)) = 0)).trans_le
      (by convert this))
  rw [← (test χ).1 hT fits, Fintype.sum_prod_type]
  exact sum_congr rfl fun s _ => by rw [sum_mul]; exact sum_congr rfl fun i _ => (mul_assoc ..).symm

end SeedEngine.Proof
