import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Box.ManyLateBase
open Common Common.Hop Rime.Constants
noncomputable section
namespace Rime.Mldsa87.Box.Law
open Classical Finset Function Shared.Games Common
open Rime.Core (xp each_bind each_pmf_map each_pmf_pure mem_support_each)
open Rime.Mldsa87.Constants (wide onCoset centre gaussAt flagLaw)
open Rime.Constants (coin after)
open scoped ENNReal
variable {α β γ : Type} {ρ : Row} {h n : ℕ} {a : ℝ}
theorem pmf_ext {p q : PMF β} (e : ∀ G, mean p G = mean q G) : p = q := PMF.ext fun b => by
  have := e fun x => if x = b then 1 else 0
  simpa [mean] using this
abbrev seat (H : Finset (Fin n)) : Fin #H → Fin n := H.orderEmbOfFin rfl
theorem seat_inj (H : Finset (Fin n)) : Injective (seat H) := (H.orderEmbOfFin rfl).injective
theorem seat_mem (H : Finset (Fin n)) (r) : seat H r ∈ H := orderEmbOfFin_mem ..
theorem seat_onto {H : Finset (Fin n)} {j} (hj : j ∈ H) : ∃ r, seat H r = j := by
  have : j ∈ Set.range (H.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hj
  exact this
theorem all_seat {H : Finset (Fin n)} {P : Fin n → Prop} : (∀ j ∈ H, P j) ↔ ∀ r, P (seat H r) :=
  ⟨fun e r => e _ (seat_mem H r), fun e j hj => by obtain ⟨r, rfl⟩ := seat_onto hj; exact e r⟩
theorem sum_seat {M : Type} [AddCommMonoid M] (H : Finset (Fin n)) (f : Fin n → M) : ∑ j ∈ H, f j = ∑ r, f (seat H r) :=
  (sum_bij (fun r _ => seat H r) (fun _ _ => seat_mem ..) (fun _ _ _ _ e => seat_inj H e)
    (fun j hj => by obtain ⟨r, e⟩ := seat_onto hj; exact ⟨r, mem_univ _, e⟩) fun _ _ => rfl).symm
def spreadOut (H : Finset (Fin n)) (z : α) (x : Fin #H → α) : Fin n → α := extend (seat H) x fun _ => z
theorem spread_seat (H : Finset (Fin n)) (z : α) (x r) : spreadOut H z x (seat H r) = x r := (seat_inj H).extend_apply ..
theorem each_on (H : Finset (Fin n)) (p : Fin n → PMF α) (z : α) :
    (each n fun j => if j ∈ H then p j else pure z) = (each #H fun r => p (seat H r)).map (spreadOut H z) := pmf_ext fun G => by
  have := Core.Late.mean_each_comp (fun j => if j ∈ H then p j else pure z) (seat H) (seat_inj H) fun x => G (spreadOut H z x)
  simp only [seat_mem, if_true] at this
  rw [mean_map, ← this]
  refine mean_congr _ fun v hv => congrArg G (funext fun j => ?_)
  by_cases e : j ∈ H
  · obtain ⟨r, rfl⟩ := seat_onto e; exact (spread_seat H z (fun r => v (seat H r)) r).symm
  · have := mem_support_each hv j
    rw [if_neg e] at this
    rw [(PMF.mem_support_pure_iff ..).1 this, spreadOut, extend_apply' _ _ _ fun ⟨r, u⟩ => e (u ▸ seat_mem H r)]
variable (ρ) (l : Box.Law) (A : Mat) (c : Challenge) (N : Fin h → Pair) (Y : Fin h → Vec 8 Fq → Prop)
def sumR : PMF Pair := if l = .ideal then (each h fun r => member ρ l A (Y r) (Constants.centre ρ.L c (N r))).map fun z => ∑ r, ((z r).1 + (z r).2)
  else given (sumLaw ρ h c (∑ r, N r)) fun y => ∃ w : Fin h → Vec 8 Fq, (∀ r, Y r (w r)) ∧ image A y = ∑ r, w r
def planR : PMF ((Fin h → Bool) × Option Pair) :=
  if l = .real ∨ l = .near then (each h fun r => member ρ l A (Y r) 0).bind fun z =>
    (each h fun r => Constants.flagLaw ρ.Z ρ.L ρ.lnMZ c (N r) (z r).1).map fun f => (f, if ∀ r, f r then some (∑ r, ((z r).1 + (z r).2)) else none)
  else (each h fun r => flag ρ l A c (N r) (Y r)).bind fun f => if ∀ r, f r then (sumR ρ l A c N Y).map fun y => (f, some y) else pure (f, none)
theorem planLaw_rank (H : Finset (Fin ρ.n)) (N : Fin ρ.n → Pair) (Y : Fin ρ.n → Vec 8 Fq → Prop) : planLaw l A c H N Y =
    (planR ρ l A c (fun r => N (seat H r)) fun r => Y (seat H r)).map fun x => (spreadOut H false x.1, x.2) := by
  have rel : released l A c H N Y = sumR ρ l A c (fun r => N (seat H r)) fun r => Y (seat H r) := by
    unfold released sumR; split_ifs
    · rw [each_on, PMF.map_comp]; congr 1; funext z; simp only [comp, sum_seat H, spread_seat]
    · rw [sum_seat H]; congr 1; funext y
      refine propext ⟨fun ⟨w, p, e⟩ => ⟨fun r => w (seat H r), all_seat.1 p, e.trans (sum_seat H _)⟩, fun ⟨w, p, e⟩ =>
        ⟨spreadOut H 0 w, all_seat.2 fun r => by rw [spread_seat]; exact p r, by simp only [e, sum_seat H, spread_seat]⟩⟩
  unfold planLaw planR; split_ifs
  · rw [each_on, PMF.bind_map, PMF.map_bind]; congr 1; funext z
    rw [comp_apply, each_on, PMF.map_comp, PMF.map_comp]
    simp only [spread_seat]; congr 1; funext f
    simp only [comp, all_seat (H := H), sum_seat H, spread_seat]
  · rw [each_on, PMF.bind_map, PMF.map_bind]; congr 1; funext f
    simp only [comp, all_seat (H := H), spread_seat, rel]
    split_ifs
    · rw [PMF.map_comp]; rfl
    · exact (PMF.pure_map (fun x : (Fin #H → Bool) × Option Pair => (spreadOut H false x.1, x.2)) (f, none)).symm
variable {ρ l A c N Y}
theorem plan_of_rank (ha : 1 < a) {l' : Box.Law} {H : Finset (Fin ρ.n)} {N Y} {x : ℝ≥0∞}
    (e : Hop.moment a (planR ρ l A c (fun r => N (seat H r)) fun r => Y (seat H r))
      (planR ρ l' A c (fun r => N (seat H r)) fun r => Y (seat H r)) 1 ≤ x) :
    Hop.moment a (planLaw l A c H N Y) (planLaw l' A c H N Y) 1 ≤ x := by
  rw [planLaw_rank, planLaw_rank]; exact (Moment.moment_map ha ..).trans e

def Under (e : ℝ≥0∞) (p q : PMF α) : Prop := ∀ x, p x ≤ e * q x
variable {e e' : ℝ≥0∞} {p q r : PMF α}
theorem Under.of (u : Within e p q) : Under e p q := fun x => (u x).1
theorem Under.back (u : Within e p q) : Under e q p := fun x => (u x).2
theorem Under.refl (p : PMF α) : Under 1 p p := fun _ => (one_mul _).ge
theorem Under.trans (u : Under e p q) (v : Under e' q r) : Under (e * e') p r := fun x =>
  (u x).trans (by rw [mul_assoc]; exact mul_le_mul_right (v x) _)
theorem Under.mono (u : Under e p q) (v : e ≤ e') : Under e' p q := fun x => (u x).trans (mul_le_mul_left v _)
theorem Under.bind {k k' : α → PMF β} (u : Under e p q) (v : ∀ x, Under e' (k x) (k' x)) : Under (e * e') (p.bind k) (q.bind k') :=
  fun y => by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun x => (mul_le_mul' (u x) (v x y)).trans (mul_mul_mul_comm ..).le
theorem Under.map (u : Under e p q) (f : α → β) : Under e (p.map f) (q.map f) :=
  (u.bind (k := fun x => PMF.pure (f x)) fun _ => Under.refl _).mono (mul_one e).le
theorem Under.each {p q : Fin n → PMF α} (u : ∀ i, Under e (p i) (q i)) : Under (e ^ n) (Common.each n p) (Common.each n q) := fun x => by
  rw [each_apply, each_apply]
  exact (prod_le_prod' fun i _ => u i (x i)).trans (by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin])
theorem Under.moment (ha : 1 < a) {x : ℝ} (hx : 1 ≤ x) (u : Under (.ofReal x) p q) : Hop.moment a p q 1 ≤ xp (a * Real.log x) :=
  (Core.moment_of_le ha hx u 1).trans (by rw [show Common.avg q 1 = 1 from avg_const q 1, mul_one])
theorem filter_some [Fintype α] {Y : α → Prop} (hY : ∃ v, Y v) : (univ.filter Y).Nonempty :=
  hY.imp fun _ u => mem_filter.2 ⟨mem_univ _, u⟩
theorem given_unif [Fintype α] [Nonempty α] {Y : α → Prop} (hY : ∃ v, Y v) :
    given (unif α) Y = PMF.uniformOfFinset (univ.filter Y) (filter_some hY) := by
  have c0 : ((Fintype.card α : ℝ≥0∞))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have c1 : ((Fintype.card α : ℝ≥0∞))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)
  ext x
  rw [given_apply (hY.imp fun v u => ⟨u, by rwa [PMF.uniformOfFintype_apply]⟩), PMF.uniformOfFinset_apply]
  simp only [PMF.uniformOfFintype_apply, tsum_fintype, ← sum_filter, sum_const, nsmul_eq_mul, mem_filter, mem_univ, true_and]
  split_ifs
  · rw [ENNReal.mul_inv (.inr c1) (.inr c0), mul_assoc, ENNReal.inv_mul_cancel c0 c1, mul_one]
  · exact mul_zero _
def ahead (ρ : Row) (Y : Vec 8 Fq → Prop) : PMF (Vec 8 Fq × Pair) := (given (unif _) Y).bind fun w => (free ρ).map (w, ·)
theorem member_ahead (hl : l ≠ .real) (Y m) : member ρ l A Y m =
    (ahead ρ Y).bind fun z => (Constants.onCoset A (Constants.wide 1 ρ.V m) (z.1 - image A z.2)).map (·, z.2) := by
  simp only [member, if_neg hl, ahead, PMF.bind_bind, PMF.bind_map, comp_def]
theorem near_facts : 1 ≤ Box.near ∧ Box.near = Constants.ratio (2 ^ (-400 : ℤ)) ∧ (0 : ℝ) ≤ 2 ^ (-400 : ℤ) ∧ (2 : ℝ) ^ (-400 : ℤ) < 1 := by
  have h₀ : (0 : ℝ) < 2 ^ (-400 : ℤ) := by positivity
  have h₁ : (2 : ℝ) ^ (-400 : ℤ) < 1 := zpow_lt_one_of_neg₀ one_lt_two (by norm_num)
  exact ⟨(one_le_div (by linarith)).2 (by linarith), rfl, h₀.le, h₁⟩
end Rime.Mldsa87.Box.Law
