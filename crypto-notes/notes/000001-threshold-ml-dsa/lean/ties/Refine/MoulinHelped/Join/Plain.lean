import Refine.MoulinHelped.Join.Top
import Refine.MoulinHelped.Statement
import MoulinHelped.Proof.CleanBoundOnBytes
open Common MoulinMajority MoulinHelped.Clean MoulinHelped.CleanOnBytes MoulinHelped.ManyKeys
/-! # The bounds in closed form on the code -/
noncomputable section
namespace MoulinHelped.CleanOnBytes
open Finset Shared.Games Moulin.Proof Common _root_.Real
open MoulinHelped.Byte (near_final staged_collide core_mixed)
set_option exponentiation.threshold 6000
variable {G : Setup}
/-- The quantum bound for each player whose gains are those of n quantum calls in d layers and h classical calls. -/
theorem quantum_of' (k : Kit G) (M n d h : ℕ) (A : ByteAdversary G Win) (ok : k.Ok) (hs : Sizes G M) (hn : n + d + h ≤ 2 ^ 258)
    (hv : (Mix.mixed n d h).Bounds ByteMove.isOra A) (hM : Common.Sends ByteMove.isOra A M) :
    let c : ℝ := 2 * h + own M; let y := 4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own M / 2 ^ 512)
    Both k A ((√(c / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2) fun x =>
      (y + √(x + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 + 2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2 := by
  intro c x₀ b
  obtain ⟨hu, hs'⟩ := Byte.reduced_counts G k Win ok A _ M hv hM
  have C := (ManyKeys.security.2.1 G k 4096 ok (by norm_num) (by norm_num)).1 A (Mix.mixed n d h) M hv hM
  have x := sum_le (M := 2 ^ 30 * (M + 2)) hs.1 hs.2.1 (reduced (k := k) A) _ fun κ => (core_mixed G.caps n d h (2 ^ 3 * (M + 2))
    (1024 * (2 ^ 30 * (M + 2) + 2)) _ _).trans_le (Reduction.core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by have := hs.2.1; omega) hs.2.2.1
      (by have := hs.2.2.1; have := hs.2.2.2; show _ + (34 * (G.maxAttempts + _) + 74 + _ + _ + _) ≤ _; omega) _ le_rfl)
  obtain ⟨o1, o2⟩ := calls_own M
  have n0 : (0 : ℝ) ≤ 3 * n := by positivity
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have cp : 0 ≤ c := by positivity
  have K := KeyOnly.wins_of ok.1 (M := 2 ^ 30 * (M + 2)) hs.1 hs.2.1 hs.2.2.1 (by have := hs.2.2.2; omega) _ _ hu hs'
    (e := (√(c / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2)
    (fun j hj => by
      rw [staged_search]; simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat]
      have := search_own hj
      refine max_le (sq_nonneg _) ?_
      rw [mul_one_div, mul_one_div]
      gcongr
      simp only [c]; linarith)
    (fun j hj => by
      rw [(staged_fresh _ _ j G.maxAttempts _).1, (staged_fresh _ _ j G.maxAttempts _).2]
      have := KeyOnly.fresh_small (n := 2 * n + (j + 2 ^ 3 * (M + 2) + 2 * h)) (by have := hs.2.2.2; omega) hs.2.2.1
      refine ⟨by simp only [Mix.mixed, Gains.quantum]; unfold Chain.eCell; positivity, ?_, le_rfl⟩
      simp only [Mix.mixed, Gains.quantum]; exact_mod_cast this)
  have e := hashes_le (c := c) c0 (by simp only [c]; linarith) (c' := calls M + 2 * h) (by positivity) (by simp only [c]; linarith)
  have p1 := price_mono (b := 3 * d) (c := c) (x := calls M + 2 * h) n0 (by positivity) (by simp only [c]; linarith)
  have p2 : ((((Mix.mixed n d h).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1 (1024 * (2 ^ 30 * (M + 2) + 2))
      (1 / 2 ^ 512) ≤ Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512) := by
    rw [staged_collide]; simp only [Mix.mixed, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]
    exact price_mono n0 (by positivity) (by simp only [c]; linarith)
  have pc := price_nonneg (b := 3 * d) (x := c) n0 cp
  have p0 := price_nonneg (b := 3 * d) (x := calls M + 2 * h) n0 (by positivity)
  have fin (last) (z y : ℝ) (hy : y ≤ z + Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))
      (hc : Close' (k := k) last (Mix.mixed n d h) M A y) : (onBytes k last).chance A ≤
      (x₀ + √(z + kemTerms' (k := k) last A + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 +
        2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2 := by
    unfold Close' at hc
    simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num] at hc
    rw [max_eq_right p0] at hc
    have hx : max 0 (2 * √(2 * d * n * (2 / 2 ^ 256 : ℝ))) + 3 * max 0 (2 * √(2 * d * n * ((calls M : ℝ) / 2 ^ 512))) ≤ x₀ := by
      rw [max_eq_right (by positivity), max_eq_right (by positivity),
        show (2 * d * n * (2 / 2 ^ 256) : ℝ) = 2 ^ 2 * (d * n / 2 ^ 256) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      have : √(2 * d * n * ((calls M : ℝ) / 2 ^ 512)) ≤ √(2 * d * n * own M / 2 ^ 512) := by
        rw [mul_div_assoc]; gcongr
      simp only [x₀]; linarith
    have := near_final (B₁ := z + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512)
      (B₂ := 2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512)) hc (Byte.chance_nonneg _ _) hx (by linarith) le_rfl
    refine this.trans_eq ?_
    congr 3; ring
  have L (all) := (ManyKeys.linked G k Win (KeyOnly.stock all b) ok fun a _ _ => by cases a <;> rfl).1 A _ M hv hM
  cases b
  · exact ⟨fin _ _ _ (add_le_add x p2) C.2, fun all => fin _ _ _ ((K all).2.trans (add_le_add le_rfl p2)) (L all)⟩
  · exact ⟨fin _ _ _ (x.trans (le_add_of_nonneg_right pc)) C.1, fun all => fin _ _ _ ((K all).1.trans (le_add_of_nonneg_right pc)) (L all)⟩
end MoulinHelped.CleanOnBytes
namespace Refine.Helped
open Shared.Games Moulin.Proof Common Refine.Helped.Fed
theorem unforgeable_of (hT : Transfer) : Refine.MoulinHelped.Unforgeable := fun bits G k r M b ok laid sized reach sizes =>
  ⟨fun A n hn hM hc => ((hT bits G k ok laid sized).1 b r A M reach hM).trans
      (MoulinHelped.CleanOnBytes.againstClassical G k (2 * M) _ _ ok sizes hc (relay_calls k hn hM) (relay_sends k hM) b).1,
    fun A n d h hA hM hc => ((hT bits G k ok laid sized).1 b r _ M reach hM).trans
      (quantum_of' k (2 * M) n d _ _ ok sizes hc (mixed_under .. ▸ relay_gains k (Mix.claim _ _ _ _ _ A n d h hA) hM)
        (relay_sends k hM) b).1⟩
theorem fromKeyOnly_of (h : PartyClaim) : Refine.MoulinHelped.FromKeyOnly := fun bits G k r M all b ok laid sized reach sizes =>
  ⟨fun A n hn hM hc => (carried_stock h bits ok laid sized all b r A M reach hM).trans
      ((MoulinHelped.CleanOnBytes.againstClassical G k (2 * M) _ _ ok sizes hc (relay_calls k hn hM) (relay_sends k hM) b).2 all),
    fun A n d q hA hM hc => (carried_stock h bits ok laid sized all b r _ M reach hM).trans
      ((quantum_of' k (2 * M) n d _ _ ok sizes hc (mixed_under .. ▸ relay_gains k (Mix.claim _ _ _ _ _ A n d q hA) hM)
        (relay_sends k hM) b).2 all)⟩
end Refine.Helped
