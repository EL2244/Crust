import MoulinHelped.Adaptive.OnBytes.Quantum.Phases.Cuts
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.All
/-! # The bounds in phases from the steps -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Phased
open Classical Common Finset Shared.Games Moulin.Proof Real
open _root_.Adaptive.Tables (Box)
open MoulinHelped.Adaptive.OnBytes.Linking (RingFair ReducedGains near_of)
open MoulinHelped.Linking.Join (near_trans)
open Common.Hop (tools)
variable {G : Setup} {α : Type} {k : Kit G} {w : Phase} {c s : ℝ} {q d h M : ℕ}

theorem targets_le (k : Kit G) : ((pairCells k).targets 2 : ℝ) ≤ (min k.r 2 : ℕ) * #k.pairs := by
  have one (γ : (pairCells k).Γ) : min (Fintype.card ((pairCells k).In γ)) 2 ≤ min k.r 2 := by
    refine min_le_min_right _ ((Fintype.card_le_of_injective (fun e : (pairCells k).In γ => e.1.2) fun a b e => ?_).trans_eq (Fintype.card_fin _))
    exact Subtype.ext (Prod.ext (a.2.trans b.2.symm) e)
  have := sum_le_card_nsmul univ _ _ fun γ _ => one γ
  rw [card_univ, Fintype.card_coe, smul_eq_mul, mul_comm] at this
  have e : (pairCells k).targets 2 ≤ min k.r 2 * #k.pairs := by unfold Box.Cells.targets; convert this
  exact_mod_cast e
theorem near_of_sq {p p' y e : ℝ} (h : p ≤ (√p' + y) ^ 2 + e) (p0 : 0 ≤ p') (y0 : 0 ≤ y) (e0 : 0 ≤ e) : Near p p' y e := by
  have a : √p' ≤ √(p' + e) := sqrt_le_sqrt (by linarith)
  have b := sq_sqrt p0
  have b' := sq_sqrt (add_nonneg p0 e0)
  refine sqrt_le_iff.2 ⟨add_nonneg (sqrt_nonneg _) y0, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left a y0]
theorem near_of_parts {p p' y y' a b c c' e f : ℝ} (h : p ≤ (√p' + y) ^ 2 + a + b + c + e + f) (p0 : 0 ≤ p') (y0 : 0 ≤ y) (hy : y ≤ y') (hc : c ≤ c')
    (e0 : 0 ≤ a + b + c' + e + f) : Near p p' y' (a + b + c' + e + f) := by
  have := pow_le_pow_left₀ (add_nonneg (sqrt_nonneg p') y0) (add_le_add (le_refl √p') hy) 2
  exact near_of_sq (by linarith) p0 (y0.trans hy) e0
theorem search_nonneg (k : Kit G) (q d n : ℕ) : 0 ≤ search k q d n := by unfold search; positivity
theorem ringed_near {last : α → Stand G → Box.X Bool} {A : Foe G α} (m : Met w k last A c s q d h M) : let B := (upper k last).run A.shadow
    Near ((ring k false).chance B) ((ring k true).chance B) (w.root k c q d (h + calls M)) (w.rest k c s q d (h + calls M)) := by
  obtain ⟨ok, caps, falls, spread, B0, w1, w2⟩ := m
  obtain ⟨meets, tabled, theirs, law⟩ := lifted_of upperShape G k α last A q d h M ok caps
  obtain ⟨pmeets, e1, e2⟩ := boxed G k α _ _ (side (upper k last)) q d _ meets
  obtain ⟨tw, cl, fl, few⟩ := tangles G k c s spread
  have len := ok.2.2.2
  have fair : ∀ pk, RingFair [] ((upper k last).run A.shadow pk) := by
    rw [upper_run]; exact (Linking.safeFair G k _).1 len (Linking.wireFair G k α last _ ok)
  have one := _root_.Adaptive.Tables.phases.2.1 _ _ _ _ (box k) _ _ _ q d _ pmeets tabled (pairCells k) 2 w.F w.B w.B' (· = true) few
    falls w1 w2
  simp only [card_spot, card_coins, Nat.cast_one] at one
  rw [e1, e2, law, fl] at one
  have u := unused_of namesRare G k c s α _ _ _ q d _ spread meets tabled
  rw [law (tableBox k true)] at u
  have r := realBox_le G k _ len fair
  have l := looseRing G k _ len fair
  have e := early G k c s _ _ spread fair len theirs
  obtain ⟨c0, s0⟩ := spread.nonneg
  have m0 := places_nonneg k
  have t0 : 0 ≤ unused k c q (h + calls M) := sq_nonneg _
  intro B
  have z1 := Hop.chance_nonneg (tableBox k true) B
  have κ0 := equalKeys_nonneg k
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have tw0 : 0 ≤ (box k).twins := ENNReal.toReal_nonneg
  have σ0 := search_nonneg k q d (h + calls M)
  have σ : ((pairCells k).targets 2 : ℝ) * (√((h + calls M : ℕ) * (1 / 2 ^ 256)) + 2 * √(d * q * (1 / 2 ^ 256))) ^ 2 ≤ search k q d (h + calls M) :=
    mul_le_mul_of_nonneg_right (targets_le k) (sq_nonneg _)
  have e0 : 0 ≤ w.B' + equalKeys k + search k q d (h + calls M) + places k * k.K.fail + (box k).twins :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg B0 κ0) σ0) (mul_nonneg m0 f0)) tw0
  have y : 2 * √((2 * (w.F : ℝ) + 1) * (w.B + (pairCells k).targets 2 * (√((h + calls M : ℕ) * (1 / 2 ^ 256)) + 2 * √(d * q * (1 / 2 ^ 256))) ^ 2)) ≤
      2 * √((2 * (w.F : ℝ) + 1) * (w.B + search k q d (h + calls M))) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl σ) (by positivity))) zero_le_two
  have b1 := near_of_parts one ENNReal.toReal_nonneg (mul_nonneg zero_le_two (sqrt_nonneg _)) y σ e0
  have j := near_trans b1 u e0 (mul_nonneg zero_le_two (sqrt_nonneg _)) (add_nonneg z1 t0)
  refine near_mono j r ?_ le_rfl
  have n0 : (calls M : ℝ) ≤ (h + calls M : ℕ) := by push_cast; linarith [(h.cast_nonneg : (0 : ℝ) ≤ h)]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n0 m0) c0
  unfold Phase.rest
  simp only [B, equalKeys] at *
  nlinarith
theorem terms_nonneg {last : α → Stand G → Box.X Bool} {A : Foe G α} (m : Met w k last A c s q d h M) :
    0 ≤ w.root k c q d (h + calls M) ∧ 0 ≤ w.rest k c s q d (h + calls M) := by
  obtain ⟨-, -, -, spread, B0, -⟩ := m
  obtain ⟨c0, s0⟩ := spread.nonneg
  have κ0 := equalKeys_nonneg k
  have m0 := places_nonneg k
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have t0 : 0 ≤ unused k c q (h + calls M) := sq_nonneg _
  have σ0 := search_nonneg k q d (h + calls M)
  refine ⟨add_nonneg (mul_nonneg zero_le_two (sqrt_nonneg _)) (mul_nonneg zero_le_two (sqrt_nonneg _)), ?_⟩
  unfold Phase.rest; generalize search k q d (h + calls M) = r at *; generalize unused k c q (h + calls M) = u at *
  generalize equalKeys k = κ at *; generalize places k = m at *; positivity
theorem channels_of (S : Linking.Steps) : ChannelsIdeal := fun G k α last A w c s q d h M out m => by
  have hv := (tools.meets _ _ _ _ ByteMove.isOra).2 A q d h m.2.1.1
  have r := ringed_near m
  rw [upper_run] at r
  have n := near_of S m.1 out hv m.2.1.2 (terms_nonneg m).1 (terms_nonneg m).2 r
  have p1 : 0 ≤ (Gains.quantum q d h).hideX 2 (calls M) (calls M / 2 ^ 512) := mul_nonneg zero_le_two (sqrt_nonneg _)
  have p2 : 0 ≤ (Gains.quantum q d h).hideE 2 (calls M) (calls M / 2 ^ 512) := by simp only [Gains.quantum]; positivity
  have p3 : 0 ≤ (Gains.quantum q d h).collide 2 (calls M) (1 / 2 ^ 512) := by simp only [Gains.quantum]; positivity
  simp only [max_eq_right p1, max_eq_right p2, max_eq_right p3] at n
  exact near_mono n le_rfl (le_of_eq (by ring)) le_rfl
theorem Close.mono {last : α → Stand G → Box.X Bool} {A : Foe G α} {x y : ℝ} (h' : Close w k last A c s q d h M x) (l : x ≤ y) :
    Close w k last A c s q d h M y := near_mono h' le_rfl (add_le_add l le_rfl) le_rfl
section
variable (ci : ChannelsIdeal) (sim : SimulatedFalls) (rg : ReducedGains)
include ci sim rg
theorem unforgeable_of : Unforgeable := fun G k A w c s q d h M m sz hn =>
  (ci G k Win _ A w c s q d h M (outward G false false).1 m).mono (by simpa only [advantage_false] using ideal_le sim rg m.1 m.2.1 sz hn false)
theorem secret_of : Secret := fun G k A w c s q d h M pre m sz hn =>
  (ci G k Win _ A w c s q d h M (outward G true false).1 m).mono ((ideal_le sim rg m.1 m.2.1 sz hn true).trans (add_le_add (loss_mono
    (fun κ => add_nonneg (advantage_true _ pre κ).1 (sq_nonneg _)) fun κ => add_le_add (advantage_true _ pre κ).2 le_rfl) le_rfl))
end
theorem many_mem {K T : Type} {RT : T → Type} {_ : Fintype K} {_ : Nonempty K} (N : Box K) (ι : Type) {_ : Fintype ι} (E : Env T RT) (D) (b) :
    0 ≤ N.many ι E D b ∧ N.many ι E D b ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one ..)⟩
theorem sum_le_pairs (k : Kit G) {f : {p // p ∈ k.pairs} → ℝ} (h : ∀ p, f p ≤ 1) : ∑ p, f p ≤ #k.pairs := by
  simpa [Fintype.card_coe] using sum_le_card_nsmul univ f 1 fun p _ => h p
theorem premises : Premises := fun G k α => by
  refine ⟨fun last A F n => ⟨Nat.cast_nonneg _, fun P _ => ⟨sum_le_pairs k fun p => ?_, fun _ => ?_⟩, sum_le_pairs k fun p => ?_⟩, fun S ψ l a F => ?_⟩
  · exact (sub_le_self _ (many_mem ..).1).trans (many_mem ..).2
  · rw [← sum_neg_distrib]
    exact sum_le_pairs k fun p => (neg_sub ..).trans_le ((sub_le_self _ (many_mem ..).1).trans (many_mem ..).2)
  · exact (sub_le_self _ (many_mem ..).1).trans (many_mem ..).2
  · unfold Falls
    induction l generalizing F with
    | nil => exact ⟨fun _ => Nat.zero_le _, fun _ _ => trivial⟩
    | cons h l ih =>
      exact ⟨fun u => by have := (u fun _ => []).1; have := (ih (F - 1)).1 fun i => (u i).2 none; simp at *; omega,
        fun u i => ⟨by simp at u ⊢; omega, fun _ => (ih (F - 1)).2 (by simp at u; omega) i⟩⟩
end MoulinHelped.Adaptive.OnBytes.Superposed.Phased
