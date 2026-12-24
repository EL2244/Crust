import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Ringed
import MoulinHelped.Adaptive.OnBytes.Proof.SharpJoin
import MoulinHelped.Adaptive.OnBytes.Proof.Top
import MoulinHelped.Adaptive.Proof.TopAll
/-! # The quantum bounds on bytes from the steps -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Shared.Games Moulin.Proof Real
open _root_.Adaptive.Tables (Box)
open MoulinHelped.Adaptive.OnBytes.Linking (ReducedGains near_of)
open Common.Hop (tools)
open Moulin.Proof.Chain (eCell)
open MoulinMajority.KeyOnly (fresh_small)
set_option exponentiation.threshold 6000
variable {G : Setup} {α : Type} {k : Kit G} {w : Walk} {c s : ℝ} {q d h M : ℕ}

theorem sigma_nonneg {s : ℝ} (h : 0 < s) : 0 ≤ Quantum.Weak.sigma s := by
  unfold Quantum.Weak.sigma; exact div_nonneg (sinh_nonneg_iff.2 h.le) (sqrt_nonneg _)
theorem terms_nonneg {last : α → Stand G → Box.X Bool} {A : Foe G α} (m : Met w k last A c s q d h M) :
    0 ≤ w.root k c q d (h + calls M) ∧ 0 ≤ w.rest k c s q d (h + calls M) := by
  obtain ⟨-, -, spread, ⟨⟨s0, B0, B0'⟩, -⟩, small⟩ := m
  obtain ⟨c0, s0'⟩ := spread.nonneg
  have κ0 := equalKeys_nonneg k
  have m0 := places_nonneg k
  have r0 : 0 ≤ w.rate k q d (h + calls M) := div_nonneg (by positivity) (sub_nonneg.2 small.le)
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have t0 : 0 ≤ unused k c q (h + calls M) := sq_nonneg _
  have σ0 := sigma_nonneg s0
  have e1 : 0 ≤ √(d : ℝ) + exp (w.J * w.s) - 1 := by
    have := one_le_exp (x := w.J * w.s) (by positivity); have := sqrt_nonneg (d : ℝ); linarith
  refine ⟨add_nonneg (mul_nonneg zero_le_two ?_) (mul_nonneg zero_le_two (sqrt_nonneg _)), ?_⟩
  · exact add_nonneg (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) σ0) (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)) (sqrt_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two e1) (sqrt_nonneg _))
  · unfold Walk.rest; generalize w.rate k q d (h + calls M) = r at *; generalize unused k c q (h + calls M) = u at *
    generalize equalKeys k = κ at *; generalize places k = m at *; positivity
theorem channels_of (S : Linking.Steps) (ringed : RingedQ) : ChannelsIdeal := fun G k α last A w c s q d h M out m => by
  have hv := (tools.meets _ _ _ _ ByteMove.isOra).2 A q d h m.2.1.1
  have r := ringed G k α last A w c s q d h M m
  rw [upper_run] at r
  have n := near_of S m.1 out hv m.2.1.2 (terms_nonneg m).1 (terms_nonneg m).2 r
  have p1 : 0 ≤ (Gains.quantum q d h).hideX 2 (calls M) (calls M / 2 ^ 512) := mul_nonneg zero_le_two (sqrt_nonneg _)
  have p2 : 0 ≤ (Gains.quantum q d h).hideE 2 (calls M) (calls M / 2 ^ 512) := by simp only [Gains.quantum]; positivity
  have p3 : 0 ≤ (Gains.quantum q d h).collide 2 (calls M) (1 / 2 ^ 512) := by simp only [Gains.quantum]; positivity
  simp only [max_eq_right p1, max_eq_right p2, max_eq_right p3] at n
  exact near_mono n le_rfl (le_of_eq (by ring)) le_rfl
theorem Close.mono {last : α → Stand G → Box.X Bool} {A : Foe G α} {x y : ℝ} (h' : Close w k last A c s q d h M x) (l : x ≤ y) :
    Close w k last A c s q d h M y := near_mono h' le_rfl (add_le_add l le_rfl) le_rfl
theorem ideal_le (sim : SimulatedFalls) (rg : ReducedGains) {A : Foe G Win} (ok : k.Ok) (caps : Caps A q d h M) (sz : Sized G (moves k M))
    (hn : q + d + h ≤ 2 ^ 256) (all : Bool) : let v := below q d h M; let N := moves k M
    (gameFalls (stock all false)).chance (reduced (k := k) A.shadow) ≤
      lossFalls G (advantage G all (reduced (k := k) A.shadow) · + v.search 1 (4096 * (N + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (N + 2)) (1 / 2 ^ 512) := by
  intro v N
  obtain ⟨u, sd⟩ := rg G k Win ok A.shadow _ M ((tools.meets _ _ _ _ ByteMove.isOra).2 A q d h caps.1) caps.2
  have m : 2 ^ 17 * (M + 2) ≤ N := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hN : N ≤ 2 ^ 90 := sz.2.2.2.2
  have := wins_of sim profilesFalls clashesFalls sz _ _ u sd (e := v.search 1 (4096 * (N + 2)) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, le_rfl⟩) all
  · simpa only [v, below, Gains.under, id, max_self, mul_zero, add_zero, mul_one, one_mul, show 2 ^ 3 = 8 from rfl] using this
  · simp only [v, below, Gains.under, id, max_self, mul_zero, add_zero, mul_one, one_mul, show 2 ^ 3 = 8 from rfl, Gains.quantum]
    have : (j : ℝ) ≤ (4096 * (N + 2) : ℕ) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    push_cast at this ⊢
    gcongr
  · simp only [Gains.under, Gains.quantum]; unfold eCell; positivity
  · have := fresh_small (n := 2 * q + (j + 8 * (M + 2) + 2 * h)) (by omega) sz.2.2.2.1
    simp only [Gains.under, id, max_self, mul_zero, add_zero, mul_one, one_mul, show 2 ^ 3 = 8 from rfl, Gains.quantum]; exact_mod_cast this
section
variable (ci : ChannelsIdeal) (sim : SimulatedFalls) (rg : ReducedGains)
include ci sim rg
theorem unforgeable_of : Unforgeable := fun G k A w c s q d h M m sz hn =>
  (ci G k Win _ A w c s q d h M (outward G false false).1 m).mono (by simpa only [advantage_false] using ideal_le sim rg m.1 m.2.1 sz hn false)
theorem secret_of : Secret := fun G k A w c s q d h M pre m sz hn =>
  (ci G k Win _ A w c s q d h M (outward G true false).1 m).mono ((ideal_le sim rg m.1 m.2.1 sz hn true).trans (add_le_add (loss_mono
    (fun κ => add_nonneg (advantage_true _ pre κ).1 (sq_nonneg _)) fun κ => add_le_add (advantage_true _ pre κ).2 le_rfl) le_rfl))
end
theorem counts_of (lifted : Lifted) (boxed : Boxed) : PlayerCounts := fun G k α last A q d h M ok caps =>
  let l := lifted G k α last A q d h M ok caps
  ⟨(boxed G k α _ _ (side (upper k last)) q d _ l.1).1, l.2.1⟩
end MoulinHelped.Adaptive.OnBytes.Superposed
