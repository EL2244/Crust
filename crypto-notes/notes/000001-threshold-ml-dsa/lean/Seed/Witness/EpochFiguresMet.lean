import Seed.Witness.EpochFigures
import Seed.Witness.EpochPrinted
/-! # The premises of the epoch's figures can be met

The world on the specification's list, with one process a party and up to 512 keyed views, meets the premises of
Seed.epoch_real and the sizes of Seed.Witness.EpochFigures together. What stays a premise concerns the primitives alone:
the lengths of keys, coins and seeds, and the spread and failure rates of the KEMs. -/
noncomputable section
namespace Seed.Witness.EpochFigures
open Classical Finset Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World Seed.Witness.Printed

theorem figures_met (v : World) {N f T n : ℕ} {U V : Type} [Fintype U] [Fintype V] (row : U → V) (key : Fin n ↪ V)
    (H H') (h : Printed.Sizes N f T n 1) (hn : n ≤ 512) {γ : ℝ} (spread : Seed.Session.Real.Spread v.kem γ)
    (short : Fintype.card v.K = 2 ^ 256 ∧ Fintype.card v.Cn = 2 ^ 256 ∧ Fintype.card v.Bs = 2 ^ 256 ∧
      Fintype.card v.Gs = 2 ^ 256) (long : Fintype.card v.Sd = 2 ^ 512 ∧ Fintype.card v.Lg = 2 ^ 512)
    (kem : 0 ≤ γ ∧ γ ≤ 1 / 2 ^ 249 ∧ v.kem.fails ≤ 0.575 / 2 ^ 174 ∧ Timelock.fails v.keys.kem ≤ 0.575 / 2 ^ 174 ∧
      Timelock.failsStock v.keys.kem ≤ 0.575 / 2 ^ 174) :
    let w := world v N f T n 1 row key H H'
    let B := N.choose (f + 2); let B' := max B ((N + 1).choose (2 * f + 2)); let η : ℝ := 1 / 3329 ^ 36
    let q := 2 ^ 64
    w.Ok N B B' 1 (1 / 3329 ^ 21) η η γ ∧ Sizes w N B B' η η γ ⟨q, 2 ^ 43, 2 ^ 43, q, q, q, q, q, q, q⟩ := by
  intro w B B' η q
  have hN := h.parties.2
  have hf : f ≤ 42 := by have := h.parties; omega
  have s := sets_small hN f
  have e : (0 : ℝ) ≤ η := by positivity
  have hP : Fintype.card (pts N × Fin 1) = N := by simp [card_all hN]
  have hP' : Fintype.card w.Pr = N := (Fintype.card_congr (Equiv.refl _)).trans hP
  have hZ : Fintype.card Zp = 3329 := ZMod.card _
  refine ⟨(printed_fits v row key h H H' spread).1, ⟨hN, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, short, ⟨long.1, long.2, ?_, rfl⟩,
    ⟨(le_max_left ..).trans s, s, e, le_rfl, e, le_rfl⟩, kem, by simp [q], ⟨le_rfl, le_rfl⟩⟩
  · exact (show Fintype.card w.R = n from (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_fin n)).trans_le hn
  · omega
  · exact (show Fintype.card w.P = 3329 from (Fintype.card_congr (Equiv.refl _)).trans hZ).trans_le (by norm_num)
  · refine (card_le_univ _).trans ?_
    have : Fintype.card (w.Pr × (w.Pr ⊕ Zp)) ≤ 128 * (128 + 3329) := by
      rw [Fintype.card_prod, Fintype.card_sum, hP', hZ]
      exact Nat.mul_le_mul hN (by omega)
    exact ((Fintype.card_congr (Equiv.refl _)).trans_le this).trans (by norm_num)
  · refine (card_le_card_of_injOn (t := range 43 ×ˢ pts N ×ˢ pts N)
      (fun c : Fin (f + 2) × Zp × Zp => (c.1.val, c.2)) (fun c hc => ?_)
      fun a _ b _ e => Prod.ext (Fin.ext (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2).trans ?_
    · obtain ⟨a, b, d, -⟩ := (Uq.mem_filter'.1 hc).2
      exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (a.trans hf)), mem_product.2 ⟨b, d⟩⟩
    · rw [card_product, card_product, Finset.card_range, card_all hN]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hN)).trans (by norm_num)
  · exact (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_fin (2 ^ 384))
end Seed.Witness.EpochFigures
