import Graupel.Moves.Quantum.Proof.WalkTop
import Graupel.Moves.Quantum.Proof.WeakAcross
import Graupel.Moves.Quantum.Proof.WeakUnread
/-! # The step on capsules by weak tests, from its parts -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak
open Classical Finset Common Common.Threshold Adaptive.Tables Steady.Walk
open Adaptive.Tables.Box (Distinct symbols reach)
open Quantum.Textbook (pr_nonneg)

theorem walks (played : Played) : Walks := fun S E L kem F B q d h M n u sized cap σ rel δ γ s J a a' fails spread small s0 priced => by
  intro N A r x e
  have tame := (played S E L kem F B q d h M n u sized cap rel).2.2.2
  have hA (b) : (prover F n σ S rel b B).Meets Box.strings (Law.Plain (Box.queried fun _ => true) · 1) q d (strings n h) :=
    Walk.counts S E L kem F B q d h M n u sized cap σ rel b
  have hE : Quantum.Tabled (around L kem) fun _ => true := (Quantum.Lifting.mixtures.1 _ _ _).2 _
  have un := unread S E L kem F B n σ rel
  have ρ : (8 * d * q + (strings n h : ℕ)) * (((box L σ n).ν : ℕ) / Fintype.card Key : ℝ) < 1 := by
    rw [card_key, Nat.cast_one, mul_one_div, div_lt_one (by positivity)]; exact_mod_cast small
  have κ : (Fintype.card (box L σ n).E : ℝ) * (Fintype.card (box L σ n).E - 1) / Fintype.card Key = equal n := by rw [card_slots, card_key, equal]
  have R : Box.rate q d (strings n h : ℕ) (((box L σ n).ν : ℕ) / Fintype.card Key) (2 * ((1 : ℕ) + a') + equal n) = r := by
    have : (2 : ℝ) ^ 256 - (8 * d * q + strings n h) ≠ 0 := sub_ne_zero.2 (ne_of_gt (by exact_mod_cast small))
    rw [Box.rate, card_key, Nat.cast_one]; simp only [r, rate]; field_simp
  have reads (b w) (i : Box.Reads symbols (around L kem) (probe F σ n b B) q (strings n h) w a') :
      Box.Reads symbols (around L kem) (prover F n σ S rel b B) q (strings n h) w a' := by
    simpa only [Box.Reads, fun e c w => (un b symbols e c w).2] using i
  have r0 : 0 ≤ r := by have := rate_nonneg (b := 1) ρ (reads false 1 (priced false).2.2.2); rwa [κ, R] at this
  have walk (b) := walk_le (hA b) hE (pt := symbols) (by simp) s0 (B := a) (κ := equal n) (W := q * r)
    (by simpa only [Box.Walks, fun e c w => (un b symbols e c w).1] using (priced b).1)
    ((priced b).2.2.1.imp s0 fun y y0 i => by
      have := walk_named (hA b) hE (pt := symbols) (by simp) (b := 1) (one_slot σ n) ρ y0 (reads b _ i)
      simpa only [κ, R] using this)
  have calls (b) : wcalls symbols (around L kem) (prover F n σ S rel b B) 1 + (box L σ n).clashes ≤ e :=
    calls_le (hA b) hE (by simp) (by simpa only [Box.AtCalls, fun e c w => (un b symbols e c w).1] using (priced b).2.1) (by
      have := calls_named (hA b) hE (b := 1) (one_slot σ n) ρ (reads b _ (priced b).2.2.2)
      simpa only [κ, R] using this)
  have near := across S E L kem F B q d h M n u sized cap σ rel s J _ _ s0 (by positivity) walk
  let p {Z : Type} (pt : (box L σ n).State → (Fin 1 → (box L σ n).Place) → Twin kem → Z) (b) := Box.chance pt (around L kem) (prover F n σ S rel b B) id
  have p0 {Z : Type} (pt : _ → _ → _ → Z) (b) : 0 ≤ p pt b := pr_nonneg _ _
  have fl (b) := flat S E L kem F B q d h M n u sized cap σ rel b _ Box.State.point
  have c0 (b) : 0 ≤ wcalls symbols (around L kem) (prover F n σ S rel b B) 1 := pr_nonneg _ _
  have k0 : 0 ≤ (box L σ n).clashes := pr_nonneg _ _
  have tw0 : 0 ≤ (box L σ n).twins := pr_nonneg _ _
  have b0 : 0 ≤ badness (box L σ n) := pr_nonneg _ _
  have s0' : 0 ≤ slots n := card_slots σ n ▸ Nat.cast_nonneg _
  have x0 : 0 ≤ x := reach_nonneg s0 ..
  refine ⟨x0, by linarith [calls true, c0 true], ?_⟩
  have one : (level F 2 (Won F true)).chance A ≤ p Box.State.point false := by
    rw [← ENNReal.ofReal_le_ofReal_iff (p0 ..), eager E L kem F σ A _ n u tame 2 true le_rfl, fl]
    refine mean_mono _ fun z _ => ?_
    split
    exacts [mean_mono _ fun k m => (points E L kem F σ A _ n u tame z k.2 (rings_sent k m) ‹_›).1, mean_le_one _ fun _ => mean_ind_le_one ..]
  have three : p Box.State.point true ≤ (level F 3 (Won F false)).chance A + (box L σ n).twins := by
    have e : ENNReal.ofReal (box L σ n).twins = mean (unif (box L σ n).Coins) fun z => ind (¬ Distinct (shown σ z)) :=
      (ofReal_mean ..).trans (congrArg (mean · _) (unif_eq ..))
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Hop.chance_nonneg ..) tw0), ENNReal.ofReal_add (Hop.chance_nonneg ..) tw0,
      eager E L kem F σ A _ n u tame 3 false (by omega), fl, e, ← mean_add]
    refine mean_mono _ fun z _ => ?_
    split
    exacts [le_add_right (mean_mono _ fun k m => (points E L kem F σ A _ n u tame z k.2 (rings_sent k m) ‹_›).2), le_add_left (ind_pos ‹_›).ge]
  have g0 := (spread_le σ spread (Classical.arbitrary _) (Classical.arbitrary _)).1
  have tw : (box L σ n).twins ≤ N ^ 2 * γ / 4 := by
    refine (twins_le g0 fun sd c => (spread_le σ spread sd c).2).trans ?_
    rw [card_slots]
    have := slots_le n
    have : slots n ^ 2 ≤ N ^ 2 / 4 := by simp only [N]; push_cast; nlinarith
    nlinarith
  have fa := mul_le_mul_of_nonneg_left (fails_le σ n fails) s0'
  have bad : badness (box L σ n) ≤ (box L σ n).clashes + slots n * (box L σ n).fails + (box L σ n).twins := card_slots σ n ▸ badness_le
  have sum0 : 0 ≤ ∑ b, wcalls symbols (around L kem) (prover F n σ S rel b B) 1 := sum_nonneg fun b _ => c0 b
  refine (Real.sqrt_le_sqrt (one.trans (point_symbols _ _ _).1)).trans ((root_add (p0 ..) (add_nonneg (p0 ..) sum0) b0 (by linarith) near).trans
    (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  rw [Fintype.sum_bool]
  have : p symbols true ≤ p Box.State.point true + _ := (point_symbols _ _ _).2
  have : 0 ≤ N ^ 2 * γ := mul_nonneg (sq_nonneg _) g0
  linarith [calls true, calls false]
end Graupel.Reshare.Moves.Steady.Weak
