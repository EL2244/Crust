import Pingo.Statement.CompletesExact
import Pingo.Game.Honest.Seats
import Pingo.Game.Stock
import Pingo.Scores.Proof.Exact
import Pingo.Squares.Proof.Complete

/-! # Pingo, an honest run: exact draws are honest -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function MeasureTheory
open Common JointTest JointTest.Proof
open Pingo.Coin (Row rows delta)
open scoped ENNReal Matrix

/-! ## The nonce is measurable in the latent, under each matrix -/
section Measurable
variable {X β : Type} [MeasurableSpace X] [Countable β]
theorem measurable_given {k : X → PMF β} (hk : ∀ b, Measurable fun x => k x b) (E : β → Prop) (b : β) :
    Measurable fun x => given (k x) E b := by
  have m : Measurable fun x => (k x).toOuterMeasure {b | E b} := by
    simp only [PMF.toOuterMeasure_apply, Set.indicator_apply]
    exact Measurable.tsum fun y => by split_ifs; exacts [hk y, measurable_const]
  have e : (fun x => given (k x) E b) = fun x => if (k x).toOuterMeasure {b | E b} = 0 then k x b else
      (if E b then k x b else 0) * ((k x).toOuterMeasure {b | E b})⁻¹ := funext fun x => by
    by_cases z : (k x).toOuterMeasure {b | E b} = 0
    · rw [if_pos z, given_of_null z]
    · rw [if_neg z, given_apply z]
  rw [e]
  refine Measurable.ite (m (measurableSet_singleton 0)) (hk b) (Measurable.mul ?_ m.inv)
  split_ifs; exacts [hk b, measurable_const]
theorem measurable_gaussMat {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) {u : X → Fin d → ℝ} (hu : Measurable u) (y : Fin d → ℤ) :
    Measurable fun x => Lattice.gaussMat Q (u x) y := by
  have w (z : Fin d → ℤ) : Measurable fun x => Lattice.wt Q (u x) z := by
    simp only [Lattice.wt, Lattice.form, dotProduct, Matrix.mulVec]
    fun_prop
  have m : Measurable fun x => Lattice.lattice Q (u x) := Measurable.tsum w
  have e : (fun x => Lattice.gaussMat Q (u x) y) = fun x => if Lattice.lattice Q (u x) = ⊤ then (pure 0 : PMF (Fin d → ℤ)) y else
      Lattice.wt Q (u x) y / Lattice.lattice Q (u x) := funext fun x => by
    by_cases z : Lattice.lattice Q (u x) = ⊤
    · rw [if_pos z, Lattice.gaussMat, dif_neg fun h => h.2 z]
    · rw [if_neg z, Lattice.gaussMat_apply z]
  rw [e]
  exact Measurable.ite (m (measurableSet_singleton ⊤)) measurable_const ((w y).div m)
theorem measurable_nonce {d m : ℕ} {W : Type} (I : Images d W) (P : Glaze.Party d m) (y : Fin d → ℤ) :
    Measurable fun g => nonceLaw I P g y := by
  refine measurable_given (measurable_gaussMat _ (Measurable.of_eval fun i => ?_)) _ y
  simp only [Matrix.mulVec, dotProduct, Glaze.Party.head]
  fun_prop
variable [Inhabited β] {μ : Measure X} [IsProbabilityMeasure μ] {k : X → PMF β}
theorem look_ae {r : β × Measure X} (h : r ∈ (look μ k).support) {P : X → Prop} (a : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂r.2, P x := by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ((withDensity_absolutelyContinuous μ _).smul_left _).ae_le a
theorem mem_mix (hk : ∀ b, Measurable fun x => k x b) {b : β} (h : b ∈ (mix μ k).support) {P : X → Prop} (a : ∀ᵐ x ∂μ, P x) :
    ∃ x, P x ∧ b ∈ (k x).support := by
  by_contra! c
  refine h ((mix_apply μ hk b).trans (lintegral_eq_zero_of_ae_eq_zero (a.mono fun x hx => ?_)))
  simpa using c x hx
end Measurable

/-! ## The secrets -/
variable {r : Row} {x : Part} {c : Challenge}
theorem room_of (hx : x.Passes r) (hc : Fit c) : ‖(x.party r c).kc‖ ≤ Relation.dev r := by
  have p0 : (x.checked r).Passes 0 0 0 :=
    ⟨hx.1, hx.2.1, hx.2.2.1, by simpa using sq_nonneg _, by simpa using sq_nonneg _⟩
  have kc : ‖(x.party r c).kc‖ ^ 2 ≤ Relation.dev r ^ 2 := by
    rw [Part.party, Glaze.Proof.norm_kc_sq, Glaze.Proof.sq_kappa p0]
    exact (Glaze.Proof.avg_admissible (fit_admissible' hc) _).trans hx.2.2.2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Scores.Proof.dev_nonneg r) two_ne_zero).1 kc
/-- A radius in the shell of the rank gives honest secrets, whatever the direction and the score are. -/
theorem honest_of_shell {P : Relation.Public} (room : ‖(x.party r P.c).kc‖ ≤ Relation.dev r) {u : ℤ} (hu : 0 ≤ u ∧ u < 2 ^ 32)
    (hσ : 0 ≤ P.shift ∧ P.shift < 2 ^ 32) {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioc (max 8 (Scores.edge 257 (Scores.shell (Scores.rank u P.shift))))
      (Scores.reach 257 (Scores.shell (Scores.rank u P.shift)))) (a : Fin 257 → ℤ) (n : ℤ) (sums : Fin 13 → ℤ)
    (sent : P.sent = Coin.shown n (⟨x.kappa, a, u, ⌊2 ^ 112 * ϱ⌋, n, sums⟩ : Squares.Secrets).mask) :
    (⟨x.kappa, a, u, ⌊2 ^ 112 * ϱ⌋, n, sums⟩ : Squares.Secrets).Honest r P := by
  let v : Glaze.Vec 257 := EuclideanSpace.single 0 1
  let O := LinearIsometryEquiv.refl ℝ (Glaze.Vec 257)
  let θ := (x.party r P.c).padded (ϱ • O v)
  let e : Squares.Exact := ⟨x.kappa, v, u, ϱ, ⌊θ / delta⌋, sums⟩
  let P' : Relation.Public := { P with sent := Coin.shown e.n (∑ l : Fin 13, 2 ^ l.val * (sums l % 2) : ℤ) }
  have δ := Scores.Proof.delta_pos
  have d : e.Drawn r P' O (Scores.reach 257) (x.party r P.c) := by
    refine ⟨⟨rfl, rfl, rfl⟩, room, by simp [e, v], ⟨le_trans ?_ hϱ.1.le, hϱ.2⟩, ?_, hu, hσ, rfl⟩
    · refine max_le_max le_rfl (le_of_eq ?_)
      show (if Scores.shell (Scores.rank u P.shift) = 0 then 0 else Scores.reach 257 (Scores.shell (Scores.rank u P.shift) - 1)) = _
      split_ifs with z
      · rw [z, Scores.Proof.edge_zero (by norm_num)]
      · rw [Scores.reach, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 z)]
    · show |delta * ⌊θ / delta⌋ - θ| ≤ 1.001 * delta
      have a := (le_div_iff₀ δ).1 (Int.floor_le (θ / delta))
      have b := (div_lt_iff₀ δ).1 (Int.lt_floor_add_one (θ / delta))
      rw [abs_le]; constructor <;> nlinarith
  have h := (Squares.Exact.core Scores.Proof.ends' d).honest Scores.Proof.ends' a
  exact ⟨h.room, hu, hσ, h.radius, sent⟩

theorem exactDraws : ExactDraws := by
  rintro ⟨ρ, π, tw, D, X, deal, rules⟩ A x hr e
  obtain rfl : D = exact ρ tw := e
  intro fit hx w c _ hc a ha y hy n hn ϱ hϱ sums z
  haveI := Glaze.sphereLaw_prob (n := 257) (by norm_num)
  obtain ⟨u, hu, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨a', ha', ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
  obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  obtain ⟨n', hn', rfl⟩ := (PMF.mem_support_map_iff ..).1 hn
  haveI := look_prob _ Scores.Proof.measurable_direction a' ha'
  haveI : IsProbabilityMeasure (a'.2.map (·, (0 : ℝ))) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  haveI : IsProbabilityMeasure ((a'.2.map (·, (0 : ℝ))).map Prod.fst) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  haveI : IsProbabilityMeasure (radiusLaw (Scores.shell (Scores.rank u (tw.shift w)))) :=
    Scores.Proof.within'_prob _ (Scores.Proof.shell_lt _)
  haveI := look_prob _ (fun y => (measurable_nonce _ _ y).comp (Scores.Proof.measurable_latentOf _)) y' hy'
  haveI := look_prob _ (fun n => ((Scores.Proof.measurable_scoreLaw n).comp (Scores.Proof.measurable_padded _)).comp
    (Scores.Proof.measurable_latentOf _)) n' hn'
  have s := look_ae hn' (look_ae hy' (measurePreserving_snd.quasiMeasurePreserving.ae
    (ProbabilityTheory.ae_cond_mem (μ := Glaze.chiLaw 257) measurableSet_Ioc)))
  obtain ⟨t, ht, e⟩ := mem_mix (measurable_pure (Int.measurable_floor.comp (by fun_prop))) hϱ s
  obtain rfl := (PMF.mem_support_pure_iff ..).1 e
  have hu' : 0 ≤ u ∧ u < 2 ^ 32 := by
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    have := v.2
    simp only [Scores.ranks] at this
    omega
  exact honest_of_shell (P := publicOf c w _) (room_of hx hc) hu' (fit w).1 ht _ _ _ rfl

/-! ## Deals -/
variable {Γ : Family}
theorem roomy_of (hr : r ∈ rows) : Roomy r :=
  have s := Coin.Proof.rowSizes.2 r hr
  ⟨s.corrupt.2.1, s.active.2.1, (Relation.allTuned r hr).deviation⟩
theorem rowsRoomy : RowsRoomy := fun _ => roomy_of
theorem card_team (h : Γ.row.active ≤ Γ.row.T) (J : Job Γ) (n : ℕ) : #(J.L.team n) = Γ.row.active := by
  rw [Layout.team, card_map, actives_eq J.j, card_image_of_injective _ (seat_inj h J.j n), card_univ, Fintype.card_fin]
theorem sum_team {M : Type} [AddCommMonoid M] (L : Layout Γ) (n : ℕ) (f : Party Γ → M) :
    ∑ j ∈ Γ.actives n, f (L.S j) = ∑ i ∈ L.team n, f i := (sum_map _ L.S.toEmbedding f).symm
theorem properDeals : ProperDeals := fun Γ h deal J p off => by
  have ro := roomy_of p.row
  refine ⟨ro, fun d hd n => ?_⟩
  let A : Team Γ := ⟨J.L.team n, card_team ro.2.1 J n⟩
  have f := p.fits d hd
  refine ⟨?_, fun M j hj => exactDraws Γ M _ p.row p.draws p.twists (f.passes A _ (mem_map_of_mem _ hj))⟩
  rw [sum_team J.L n fun i => (d.2.2 i (J.L.team n)).share, off d hd A, ← f.shares A, sdiff_empty]
theorem stockDeals : StockDeals := fun ρ h tw K hr fit meet some => by
  refine ⟨roomy_of hr, rfl, fun J off d hd n => ?_⟩
  obtain ⟨d, hd', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  have pass : AllPass ρ d := given_passes (event_ne_zero_iff.2 (some.imp fun _ h => h.symm)) hd'
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (support_given_subset hd')
  have size := Coin.Proof.rowSizes.2 ρ hr
  have card := card_team size.active.2.1 J n
  refine ⟨?_, fun M j hj => exactDraws _ M _ hr rfl fit (pass _ card _ (mem_map_of_mem _ hj))⟩
  rw [off, Pi.zero_apply, Pi.zero_apply, add_zero]
  exact (sum_team J.L n fun i => (K.part s i (J.L.team n)).share).trans (Game.sum_shares K s _ (fun u => meet u _ card)
    (card.trans_lt ((size.active.2.1.trans size.corrupt.2.2.2).trans_lt (by norm_num))))
theorem stockUnbroken_of (u : Unbroken) : StockUnbroken := fun ρ h tw K hr fit meet some => by
  intro Γ J C off few a b m
  obtain ⟨ro, s, deals⟩ := stockDeals ρ h tw K hr fit meet some
  have : 2 * ρ.f + 1 ≤ ρ.T := ro.1
  exact u Γ J C ⟨ro, s, show #C < ρ.T by omega, a, b, m⟩ (deals J off)
end Pingo.Honest
