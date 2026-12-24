import Aggregate.Unregistered.Proof.Key.SigFullPair
import Aggregate.Unregistered.Statement.Key.SigFull

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

def back (j : ℕ) : ℕ :=
  if j < 6400 then
    if j % 256 < 120 then j
    else if j % 256 < 128 then (if j < 6144 then j + 376 else j + 136)
    else if j % 256 < 248 then j - 8
    else if j < 6144 then j + 256 else j + 16
  else if j < 6416 then j - 6160 else j

theorem back_at (j : ℕ) : back (sigAt j) = j := by
  unfold back sigAt sigStep
  simp only
  split_ifs <;> omega

theorem keeps_word {z z' : ℕ → W} (h : KeepsL z z') (j : ℕ) (a : 7168 ≤ j) (b : j < 8192) (c : j < 8160 ∨ 8176 ≤ j) :
    z' j = z j := BitVec.eq_of_getLsbD_eq fun s _ => h j s a b (by omega)

theorem inputs_keep {z z' : ℕ → W} (h : KeepsL z z') (g : SigInputs z) : SigInputs z' := by
  have hm : ∀ k n, k < 6 → n < 256 → mN z' k n = mN z k n := fun k n hk hn => by
    unfold mN; rw [keeps_word h _ ?_ ?_ ?_] <;> (unfold mw; rw [Sig.lb_eq]; omega)
  have hj : ∀ k n, k < 6 → n < 256 → jN z' k n = jN z k n := fun k n hk hn => by
    unfold jN; rw [keeps_word h _ ?_ ?_ ?_] <;> (unfold jw; rw [Sig.lb_eq]; omega)
  have hx : ∀ k n, k < 6 → n < 256 → xB z' k n = xB z k n := fun k n hk hn => by unfold xB; rw [hm k n hk hn]
  have hk : ∀ k n, k < 6 → n < 256 → kP z' k n = kP z k n := fun k n hk hn => by
    unfold kP; rw [hm k n hk hn, hj k n hk hn]
  have hh : hB z' = hB z := by funext k n; unfold hB; rw [hm k n k.isLt n.isLt]
  have hu : muIn z' = muIn z := by
    unfold muIn wbytes
    exact Shake.lanesBytes_congr fun l hl => keeps_word h (28 * 256 + 16 * 63 + l) (by omega) (by omega) (by omega)
  obtain ⟨w, c, hw, hc⟩ := g.sib
  refine ⟨fun k n a b e => ?_, by rw [hh]; exact g.hint, w, c, fun k n => ?_, by rw [hh, hu]; exact hc⟩
  · rw [hk k n a b]; rw [hx k n a b] at e; exact g.xk k n a b e
  · rw [hk k n k.isLt n.isLt, hx k n k.isLt n.isLt]; exact hw k n

theorem umask_bits : ∀ s < 64, Nat.testBit 0xcccccccccccccccc s = true → 2 ≤ s % 4 := by decide +kernel

theorem not_new (j s : ℕ) (a : 7168 ≤ j) (b : j < 8192) (c : ¬ (8160 ≤ j ∧ j < 8176 ∧ 2 ≤ s % 4)) :
    KK ix dm 1024 j s ∨ ¬ KK ix dm 8029 j s := by
  refine or_iff_not_imp_right.2 fun k => ?_
  obtain ⟨k1, -, k3⟩ := not_not.1 k
  refine ⟨k1, ?_, k3⟩
  by_contra g
  have e : ix j + 184 = j ∧ 8160 ≤ j ∧ j < 8176 := by
    rcases ix_cases j with g | g | g | g | g | g | g | g | g | g | g | g | g | g | g | g <;> omega
  have : dm (ix j) = 0xcccccccccccccccc := by
    unfold dm
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  rw [this] at k3
  exact c ⟨e.2.1, e.2.2, umask_bits s k1 k3⟩

theorem sig_of_defs {z : ℕ → W} (h : SigInputs z) (d : Defs (z ∘ sigAt)) : sigCirc.check z := by
  obtain ⟨h1, h2, w, c, h3, h4⟩ := h
  rw [← Sig.xB_eq, ← Sig.kP_eq] at h1
  rw [← Sig.hB_eq] at h2
  rw [← Sig.agrees_eq] at h3
  rw [← Sig.mu_eq, ← Sig.hB_eq] at h4
  exact (Sig.sig_check z).2 (check_of_defs _ d h1 h2 w c h3 h4)

end Aggregate.Circuit.Unregistered.SigFull

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Unregistered.SigFull

theorem sig_complete : SigComplete := by
  intro z₀ h
  obtain ⟨y, a, d⟩ := defs_tri.ext (z₀ ∘ sigAt)
  have hy : (y ∘ back) ∘ sigAt = y := by funext j; simp only [Function.comp_apply, back_at]
  have hk : KeepsL z₀ (y ∘ back) := by
    intro j s h1 h2 h3
    rw [← Sig.at_high (y ∘ back) j (by omega), hy, ← Sig.at_high z₀ j (by omega)]
    exact (a j s (not_new j s h1 h2 h3)).symm
  exact ⟨y ∘ back, sig_of_defs (inputs_keep hk h) (by rw [hy]; exact d), hk⟩

end Aggregate.Circuit.Unregistered
