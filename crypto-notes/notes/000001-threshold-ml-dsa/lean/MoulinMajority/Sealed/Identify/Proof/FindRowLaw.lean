import MoulinMajority.Sealed.Identify.Proof.FindRowBase
import MoulinMajority.Proof.Findings.AuditRunEnd
import MoulinMajority.Proof.LinkFindSoftRow
/-! # New dithers on fixed masks pass the rows of the audit -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Row
open Classical Finset Function Common
open MoulinMajority.Find (RowEvent rowDraw drawnAt)
open MoulinMajority.Linking.Soft (each_pmap avg_at avg_curry)
open Common.Hop.Key (avg_map)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

theorem attempts_le {t : Task G} (hb : t.Batch) : t.attempts ≤ 32 := by
  obtain ⟨ok, S, key, K, rfl⟩ := hb
  have := ok.2.2.2; dsimp only at this; simp only [Task.attempts]; omega
theorem committee_of {t : Task G} (ok : t.Ok) {i : Party G} (hi : i ∈ t.parties) : G.committee i = t.committee := by
  simpa [Setup.members] using ok.1 hi
theorem dithers_law (t : Task G) (Φ : (Party G → Fin 64 → Pair) → ℝ≥0∞) :
    avg (unif (Party G → Fin 64 → Octet)) (fun W => Φ fun i c => ditherOf t.roundingRow (nth (W i c))) =
      mean (each G.n fun _ => each 64 fun _ => dither t.roundingRow) Φ := by
  rw [← Byte.dither_law _ (Task.narrow_short t), each_pmap, Find.each_unif, each_pmap, Find.each_unif]
  show _ = avg _ _
  rw [avg_map]; exact congrArg₂ avg (by congr) rfl
theorem start_le (hG : G.Ok) {t : Task G} (hb : t.Batch) (e : Party G → ℕ → Pair) : Find.potential t ∅ e ≤ .ofReal rowChance := by
  have hR : #t.rounders ≤ 128 := (card_le_card fun j hj => Find.mem_old_of_rounder hj).trans ((card_le_card hb.1.1).trans (Linking.Count.card_on hG _))
  have hd : Chain.dithered ^ (64 * #t.rounders) ≤ 1.00001 := by
    rw [show 64 * #t.rounders = 4 * (16 * #t.rounders) by ring]; exact Chain.dithered_le (by omega)
  have hpos : 0 ≤ Chain.dithered := Chain.dithered_nonneg
  unfold Find.potential
  rw [sdiff_empty]
  refine (mul_le_mul' le_rfl (Find.completion_empty t (attempts_le hb) e)).trans ?_
  rw [← ENNReal.ofReal_pow hpos, ← ENNReal.ofReal_mul (pow_nonneg hpos _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : 0 ≤ 80 * Real.exp (-(2 * 8027 / 500)) := by positivity
  unfold rowChance
  nlinarith [mul_le_mul_of_nonneg_right hd he]
theorem spread : Spread := fun G o s hG hb => by
  let e (p : Party G × Fin 64) : Dig × Dig × Party G × Fin 64 := (seedOf o s p.1 p.2, s.h.rid, p.1, p.2)
  have inj : Injective e := fun a b h => by simp only [e, Prod.mk.injEq] at h; exact Prod.ext h.2.2.1 h.2.2.2
  let Ψ (d : Party G → Fin 64 → Pair) : ℝ≥0∞ := Find.potential s.t (∅ ∪ s.t.rounders) (drawnAt s.t s.t.rounders 0 (maskOf o s) d)
  have step (F : Fn G) : (avg (rowDraw s.t) fun r => ind (RowEvent s.t r (restOf o s F))) =
      Ψ fun i c => ditherOf s.t.roundingRow (nth (F (e (i, c)))) := by
    simp only [Ψ]
    rw [Find.potential_full _ _ (by simp)]
    refine congrArg (avg _) (funext fun r => ?_)
    have same : ∀ g, Find.rowSum s.t r (restOf o s F) g = Find.rowSum s.t r (drawnAt s.t s.t.rounders 0 (maskOf o s)
        fun i c => ditherOf s.t.roundingRow (nth (F (e (i, c))))) g := fun g =>
      sum_congr rfl fun n _ => sum_congr rfl fun i hi => by
        simp only [restOf, drawnAt, if_pos hi, dith, committee_of hb.1 (Find.mem_old_of_rounder hi)]; rfl
    exact if_congr (by simp only [RowEvent, same]) rfl rfl
  simp only [step]
  have a := avg_at (β := Octet) e inj fun W => Ψ fun i c => ditherOf s.t.roundingRow (nth (W (i, c)))
  have b := avg_curry (β := Octet) fun W : Party G → Fin 64 → Octet => Ψ fun i c => ditherOf s.t.roundingRow (nth (W i c))
  refine le_trans (le_of_eq ((a.trans b).trans (dithers_law s.t Ψ))) ?_
  exact (Find.potential_draw_set Find.residueLaw s.t (Task.thin hG hb.1) (maskOf o s) 0 s.t.rounders ∅ Subset.rfl (disjoint_empty_right _)).trans
    (start_le hG hb _)
end MoulinMajority.Sealed.Identify.Row
