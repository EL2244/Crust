import LowerBounds.Aggregate.Sharp.Statement
import LowerBounds.Aggregate.Sharp.Proof.Rate
import LowerBounds.Aggregate.Seeded.Proof.Size
/-! # The size bounds with the sharper constant -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common Common.Regularity
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 7000
variable {N L : ℕ} {M : Type}

theorem passes65_sharp_holds : Passes65Sharp := by
  refine le_trans (Pr_mono fun p hp g => ?_) (Pr_bad.trans (by norm_num))
  rcases hp with hp | ⟨L, x, hp⟩
  · exact absurd (Sharp.rate_ge_15 g) (not_le.2 hp)
  · exact absurd (Sharp.returns_le g L x) (not_le.2 hp)

theorem Holds.returns_sharp {A : Scheme Key W1 Seed Signature M Dig N} {w : Lens A.Ω (World N M)} (h : Holds A w) :
    A.Returns signer L (1 / 2 ^ (6142.5 : ℝ)) (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) := fun j => by
  let l : Lens ((A.Ω × (W1 → Seed)) × (Fin L → Nonce)) (Parts × (W1 → Seed)) :=
    Lens.fst.comp (w.comp (World.parts j)).beside
  have h1 := (l.Pr_get fun p => ¬ Good (toKey p.1) p.2).trans_le Pr_bad
  refine Pr_mono_inst h1 fun p hp g => ?_
  obtain ⟨s, -, hs⟩ := hp
  have g' : Good (A.key p.1.1 j) p.1.2 := by rw [h.key_eq]; exact g
  exact absurd (Sharp.returns_le g' L _) (not_le.2 hs)

/-- The error terms of the general bound fit into those of `p`. -/
theorem finish_sharp {T Q QV R len : ℕ} {δ ε p : ℝ} (hL : L ≤ 13107)
    (hp : p = 1 - δ - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255) (hp0 : 0 < p)
    (key : ∀ p' : ℝ, p' = 1 - (δ + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512)) - N * N / 2 ^ 255 -
      N * (ε + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512) + (L * (1 / 2 ^ 295) + (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) +
        L * Q * (1 / 2 ^ 6000) + (Q + N) * (1 / 2 ^ 255))) → 0 < p' →
      Long T QV len (Real.logb 2 (1 / (1 / 2 ^ (6142.5 : ℝ)))) p') : Long T QV len 6142.5 p := by
  rw [one_div_one_div, Real.logb_rpow two_pos (by norm_num)] at key
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have l0 : (L : ℝ) ≤ 13107 := by exact_mod_cast hL
  have a1 : (L : ℝ) * (1 / 2 ^ 295) + (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) ≤ 1 / 2 ^ 54 :=
    (add_le_add_left (mul_le_mul_of_nonneg_right l0 (by positivity)) _).trans (by norm_num)
  have a2 : (L : ℝ) * Q * (1 / 2 ^ 6000) ≤ Q * (1 / 2 ^ 255) := by
    rw [mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right l0 (by positivity)).trans (by norm_num)) q0
  have a3 : (N : ℝ) * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ N * (N + R) * (1 / 2 ^ 255) :=
    mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have ar := arith δ ε n0 q0 r0 (show (0 : ℝ) ≤ 1 / 2 ^ 255 by positivity) a3 (mul_le_mul_of_nonneg_left a1 n0)
    (mul_le_mul_of_nonneg_left a2 n0) (mul_le_mul_of_nonneg_left a3 n0)
  simp only [mul_one_div _ ((2 : ℝ) ^ 255)] at ar key
  rw [← hp] at ar
  exact Long.mono (key _ rfl (hp0.trans_le ar)) hp0 ar

theorem size65_sharp_holds : Size65Sharp := by
  intro M Ω₀ _ N L A e pick T Q QV R len δ ε hT hL hp hS hR hSound p hp0
  have hH := hedging_holds signer A pick R T Q QV len δ ε hR hSound
  simp only [card_Rho, card_Dig] at hH
  refine finish_sharp (N := N) (δ := δ) (ε := ε) (Q := Q) (R := R) hL rfl hp0 fun p' e' hp' => ?_
  subst e'
  exact size_of_returns signer A.scheme pick L T Q QV len _ _ _ _ _ _ _ _ hT (by positivity) (by positivity) hH
    (hS.holds.digests hp) hS.holds.spread hS.holds.returns_sharp hp'

theorem size65_seeded_sharp_holds : Size65SeededSharp := by
  intro M Ω₀ _ N L A e pick T Q QV R len δ ε hT hL hp hS hR hSound p hp0
  have hH := seeding_holds signer A pick R T Q QV len δ ε hR hSound
  simp only [card_Rho, card_Dig] at hH
  refine finish_sharp (N := N) (δ := δ) (ε := ε) (Q := Q) (R := R) hL rfl hp0 fun p' e' hp' => ?_
  subst e'
  exact size_of_returns signer A.scheme pick L T Q QV len _ _ _ _ _ _ _ _ hT (by positivity) (by positivity) hH
    ((hS.holds A e).digests hp) (hS.holds A e).spread (hS.holds A e).returns_sharp hp'

namespace Holds
variable {A : Scheme Key W1 Seed Signature M Dig N} {w : Lens A.Ω (World N M)} (h : Holds A w)
include h

/-- A signer fails `L` times, or returns a value of weight above `2^-6142.5`, with small probability. -/
theorem late_or_heavy_sharp (j : Fin N) : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L =>
    ¬ (A.sigs signer z j).isSome ∨ ∃ s, A.sigs signer z j = some s ∧ 1 / 2 ^ (6142.5 : ℝ) < signer.returns L (A.key z.ω j)
      (fun w => z.H (A.mu z.ω j, w)) (signer.point (signer.pub (A.key z.ω j)) s)) ≤
    1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 + (14 / 15) ^ L := by
  have h4 := late (A := A) (L := L) (fun ω _ => A.mu ω j) j (α := 1 / 15) (by norm_num)
  rw [show (1 : ℝ) - 1 / 15 = 14 / 15 by norm_num] at h4
  refine (Pr_mono fun z hz => ?_).trans ((Pr_or _ _).trans (add_le_add (h.bad (fun ω _ => A.mu ω j) j) h4))
  exact or_iff_not_imp_left.2 fun g => ⟨Sharp.rate_ge_15 (not_not.1 g),
    hz.resolve_right fun ⟨s, _, hs⟩ => absurd (Sharp.returns_le (not_not.1 g) L _) (not_le.2 hs)⟩

theorem past_cap_sharp [Fintype M] {pick : Rho → M} (hp : Injective pick) {T Q QV R len : ℕ} {δ ε p : ℝ} (hT : 0 < T)
    (hL : L ≤ 13107)
    (hC : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L => A.AllSign signer z ∧ ¬ A.Succeeds signer T Q QV len z) ≤
      δ + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512))
    (hF : ∀ j, (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L => A.Framed signer pick j z ∧ A.AllBut signer j z) ≤
      ε + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512))
    (e : p = 1 - δ - N * (14 / 15) ^ L - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255) (hp0 : 0 < p) :
    Long T QV len 6142.5 p := by
  refine finish_sharp (N := N) (L := L) (δ := δ + N * (14 / 15) ^ L) (ε := ε) (Q := Q) (R := R) hL (by rw [e]; ring) hp0
    fun p' e' hp' => ?_
  have key := A.long_unless signer pick (L := L) hT (m := 1 / 2 ^ 6000) (b := 1 / 2 ^ (6142.5 : ℝ)) (by positivity)
    (by positivity) hC hF (h.digests hp) h.spread h.late_or_heavy_sharp
  generalize ((14 : ℝ) / 15) ^ L = x at *
  generalize (1 : ℝ) / 2 ^ 6000 = m at *
  generalize (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 = b at *
  generalize (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 = c at *
  have e2 : p' = 1 - (δ + N * (N + R) * c) - N * N / 2 ^ 255 - N * (ε + N * (N + R) * c +
    (L * (1 / 2 ^ 295) + (b + x) + L * Q * m + (Q + N) * (1 / 2 ^ 255))) := by rw [e']; ring
  rw [e2] at hp' ⊢
  exact key hp'
end Holds

theorem size65_uncapped_sharp_holds : Size65UncappedSharp := by
  intro M Ω₀ _ N L A e pick more T Q QV R len δ ε hT hL hp hS hR hSound p hp0
  have c1 := hSound.complete
  rw [sub_le_comm, ← Pr_not] at c1
  have c2 := A.complete_all signer (F := Rho) R T Q QV len hR
  have f2 := fun j => A.framed_all signer pick R hR j
  simp only [card_Rho, card_Dig] at c2 f2
  exact hS.holds.past_cap_sharp hp hT hL
    (c2.trans (add_le_add_left ((Pr_mono fun q hq h => hq.2 (A.scheme.succeeds_of_or signer _ _ hq.1 h)).trans c1) _))
    (fun j => (f2 j).trans (add_le_add_left ((Pr_mono fun q hq => A.scheme.framedOn_or signer pick _ j _
      (fun i hi h => by simp only [Hedged.signU, update_of_ne hi]; exact Option.or_of_isSome h) hq.1 hq.2).trans
        (hSound.unframed j)) _)) rfl hp0

theorem size65_seeded_uncapped_sharp_holds : Size65SeededUncappedSharp := by
  intro M Ω₀ _ N L A e pick more T Q QV R len δ ε hT hL hp hS hR hSound p hp0
  have c1 := hSound.complete
  rw [sub_le_comm, ← Pr_not] at c1
  have c2 := A.complete_to signer (F := Rho) (A.scheme.AllSign signer) (fun _ _ h => h) hR T Q QV len
  have f2 := fun j => A.framed_to signer pick (A.scheme.AllBut signer j) (fun _ _ h => h) hR j
  simp only [card_Rho, card_Dig] at c2 f2
  exact (hS.holds A e).past_cap_sharp hp hT hL
    (c2.trans (add_le_add_left ((Pr_mono fun q hq h => hq.2 (A.scheme.succeeds_of_or signer _ _ hq.1 h)).trans c1) _))
    (fun j => (f2 j).trans (add_le_add_left ((Pr_mono fun q hq => A.scheme.framedOn_or signer pick _ j _
      (fun i _ h => Option.or_of_isSome h) hq.1 hq.2).trans (hSound.unframed j)) _)) rfl hp0

set_option exponentiation.threshold 14000 in
theorem capTerm_sharp_holds : CapTermSharp := by
  constructor <;> rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  · exact_mod_cast (by decide +kernel : 14 ^ 814 * 2 ^ 81 ≤ 15 ^ 814)
  · exact_mod_cast (by decide +kernel : 14 ^ 13107 * 2 ^ 1304 ≤ 15 ^ 13107)
end LowerBounds.Aggregate.MLDSA
