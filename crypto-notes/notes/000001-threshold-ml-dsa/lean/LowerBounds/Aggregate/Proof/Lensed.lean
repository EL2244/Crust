import LowerBounds.Aggregate.Proof.World
import LowerBounds.Aggregate.Witness.Designs
/-! # The facts on ML-DSA-65 for any scheme whose coins hold a uniform world

`World.lean` proves these facts for hedged designs. Here the scheme is any whose coins hold a world of `Size65` as a part,
which is what other ways of deriving keys and nonces reduce to. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset Common Common.Regularity
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 14000

/-- An event of the key and of the oracle under a digest that the oracle does not fix has the probability that it has for a
fresh oracle. -/
theorem Scheme.Pr_rowOn {K Y W C S M D F : Type} {N L : ℕ} (A : Scheme K W C S M D N) [Fintype Y] [Fintype W] [Fintype C]
    [Fintype D] [Fintype F] [Nonempty Y] [Nonempty C] [Nonempty F] (g : A.Ω → F → D) (E : K → (W → C) → Prop) (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => E (A.key z.ω j) fun w => z.H (g z.ω z.f, w)) =
      Pr fun p : A.Ω × (W → C) => E (A.key p.1 j) p.2 := by
  let d : D := A.mu (Classical.arbitrary _) j
  let Φ : Coins A.Ω (D × W) C A.R Y F N L → Coins A.Ω (D × W) C A.R Y F N L := fun z =>
    { z with H := fun q => z.H (Equiv.swap d (g z.ω z.f) q.1, q.2) }
  have hΦ : Involutive Φ := fun z => by simp [Φ]
  rw [← (Coins.worldRow d : Lens (Coins A.Ω (D × W) C A.R Y F N L) _).Pr_get, ← Pr_bij hΦ.bijective]
  exact Pr_congr fun z => by simp [Φ, Coins.worldRow]

namespace MLDSA
variable {N L : ℕ} {M : Type} [Fintype M]

/-- The coins of the scheme `A` hold a world, which gives keys and digests, and the list of messages is fixed. -/
structure Holds (A : Scheme Key W1 Seed Signature M Dig N) (w : Lens A.Ω (World N M)) : Prop where
  key : ∀ ω, A.key ω = (w.get ω).key
  digest : ∀ ω, A.digest ω = (w.get ω).digest
  msg : ∀ ω ω', A.msg ω = A.msg ω'

namespace Holds
variable {A : Scheme Key W1 Seed Signature M Dig N} {w : Lens A.Ω (World N M)} (h : Holds A w)
include h

theorem digests {pick : Rho → M} (hp : Injective pick) : A.Digests pick (N * N / 2 ^ 255) (1 / 2 ^ 255) := by
  refine ⟨?_, fun j guess => ?_⟩
  · let ms := A.msg (Classical.arbitrary _)
    have hm : ∀ (ω : A.Ω) j, A.mu ω j = (w.get ω).digest j (ms j) := fun ω j => by
      rw [Scheme.mu, h.digest, show A.msg ω = ms from h.msg _ _]
    calc _ ≤ Pr fun ω : A.Ω => ∃ i j, i ≠ j ∧ (w.get ω).digest i (ms i) = (w.get ω).digest j (ms j) :=
          Pr_mono fun ω hω => by
            obtain ⟨i, j, h1, h2⟩ := not_injective_iff.1 hω
            exact ⟨i, j, h2, by rw [← hm, ← hm, h1]⟩
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) / 2 ^ 255 :=
          (Pr_exists_fin _).trans (sum_le_sum fun i _ => (Pr_exists_fin _).trans (sum_le_sum fun j _ => by
            by_cases hij : i = j
            · exact (Pr_mono (F := fun _ => False) fun ω hω => hω.1 hij).trans (Pr_false.trans_le (by positivity))
            · exact (Pr_mono fun ω hω => hω.2).trans ((w.Pr_get fun v =>
                v.digest i (ms i) = v.digest j (ms j)).trans_le (Pr_same hij _ _))))
      _ = _ := by simp; ring
  · have := Pr_guess (fun (ω : A.Ω) f => (w.get ω).digest j (pick f))
      (fun f => w.comp (World.muAt j (pick f))) (fun _ _ => rfl) (fun ω f d f' hf => by
        simp only [Lens.comp, Lens.get_set]
        exact update_of_ne (fun e => hf (hp (congrArg Prod.snd e))) _ _) guess
    rw [card_Rho, card_Dig] at this
    simp only [h.digest]
    exact this.trans (by norm_num)

omit [Fintype M] in
theorem key_eq (ω : A.Ω) (j : Fin N) : A.key ω j = toKey ((w.comp (World.parts j)).get ω) := congrFun (h.key ω) j

omit [Fintype M] in
theorem spread : A.Spread signer (1 / 2 ^ 6000) (1 / 2 ^ 295) := fun j => by
  let l : Lens (A.Ω × Nonce) Mat := Lens.fst.comp ((w.comp (World.parts j)).comp Lens.fst)
  refine le_trans (Pr_mono fun p hp hA => ?_) ((l.Pr_get fun A => ¬ fine A ≤ 1 / 2 ^ 100).trans_le Pr_fine)
  have hA' : fine (A.key p.1 j).A ≤ 1 / 2 ^ 100 := by rw [h.key_eq]; exact hA
  generalize A.key p.1 j = k at hp hA'
  have h1 := mass_le k (signer.commit k p.2)
  have c0 : 0 ≤ cellShare := pow_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) _
  have h2 : cellShare * (1 + fine k.A) ≤ cellShare * 2 :=
    mul_le_mul_of_nonneg_left (add_le_add_right (hA'.trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)) 1 |>.trans
      (by norm_num)) c0
  rw [mul_comm cellShare 2] at h2
  unfold Signer.mass at hp
  rw [signer_commit] at hp h1
  exact absurd (h1.trans (h2.trans cellShare_le)) (not_le.2 hp)

omit [Fintype M] in
theorem returns : A.Returns signer L (1 / 2 ^ 6140) (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) := fun j => by
  let l : Lens ((A.Ω × (W1 → Seed)) × (Fin L → Nonce)) (Parts × (W1 → Seed)) :=
    Lens.fst.comp (w.comp (World.parts j)).beside
  have h1 := (l.Pr_get fun p => ¬ Good (toKey p.1) p.2).trans_le Pr_bad
  refine Pr_mono_inst h1 fun p hp g => ?_
  obtain ⟨s, -, hs⟩ := hp
  have g' : Good (A.key p.1.1 j) p.1.2 := by rw [h.key_eq]; exact g
  exact absurd (returns_le g' L _) (not_le.2 hs)

omit [Fintype M] in
/-- Key and oracle row are good, under any digest that the oracle does not fix, but for a small share. -/
theorem bad (g : A.Ω → Rho → Dig) (j : Fin N) : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L =>
    ¬ Good (A.key z.ω j) fun w => z.H (g z.ω z.f, w)) ≤ 1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 :=
  (A.Pr_rowOn (F := Rho) (L := L) (Y := Nonce) g (fun k g => ¬ Good k g) j).trans_le (Pr_mono_inst
    (((w.comp (World.parts j)).beside.Pr_get fun p : Parts × (W1 → Seed) => ¬ Good (toKey p.1) p.2).trans_le Pr_bad)
    fun p hp g => hp (by rw [h.key_eq]; exact g))

omit [Fintype M] h in
/-- At a pass rate of `α` or more, a signer with private nonces fails `L` times with probability at most `(1 - α)^L`. -/
theorem late (g : A.Ω → Rho → Dig) (j : Fin N) {α : ℝ} (hα : α ≤ 1) :
    (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L => α ≤ signer.rate (A.key z.ω j) (fun w => z.H (g z.ω z.f, w)) ∧
      ¬ (A.sigOn signer z j (g z.ω z.f)).isSome) ≤ (1 - α) ^ L :=
  (Coins.nonces.comp (Lens.at j)).Pr_le fun z => by
    simp only [Lens.comp, Lens.at, Coins.nonces, Scheme.sigOn, update_self]
    by_cases hr : α ≤ signer.rate (A.key z.ω j) fun w => z.H (g z.ω z.f, w)
    · exact (Pr_mono fun ys hy => hy.2).trans (Pr_none signer _ _ hr _)
    · exact (Pr_mono (F := fun _ => False) fun ys hy => hr hy.1).trans (Pr_false.trans_le (pow_nonneg (sub_nonneg.2 hα) _))

omit [Fintype M] in
/-- A signer fails `L` times, or returns a value of weight above `2^-6140`, with small probability. -/
theorem late_or_heavy (j : Fin N) : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L => ¬ (A.sigs signer z j).isSome ∨
    ∃ s, A.sigs signer z j = some s ∧ 1 / 2 ^ 6140 < signer.returns L (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w))
      (signer.point (signer.pub (A.key z.ω j)) s)) ≤ 1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 + (81 / 82) ^ L := by
  have h4 := late (A := A) (L := L) (fun ω _ => A.mu ω j) j (α := 1 / 82) (by norm_num)
  rw [show (1 : ℝ) - 1 / 82 = 81 / 82 by norm_num] at h4
  refine (Pr_mono fun z hz => ?_).trans ((Pr_or _ _).trans (add_le_add (h.bad (fun ω _ => A.mu ω j) j) h4))
  exact or_iff_not_imp_left.2 fun g => ⟨rate_ge_82 (not_not.1 g),
    hz.resolve_right fun ⟨s, _, hs⟩ => absurd (returns_le (not_not.1 g) L _) (not_le.2 hs)⟩

omit [Fintype M] in
theorem fails_sharp (g : A.Ω → Rho → Dig) (j : Fin N) : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L =>
    ¬ (A.sigOn signer z j (g z.ω z.f)).isSome) ≤ 1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 + (81 / 82) ^ L := by
  have h4 := late (A := A) (L := L) g j (α := 1 / 82) (by norm_num)
  rw [show (1 : ℝ) - 1 / 82 = 81 / 82 by norm_num] at h4
  exact (Pr_mono fun z hz => or_iff_not_imp_left.2 fun g => ⟨rate_ge_82 (not_not.1 g), hz⟩).trans
    ((Pr_or _ _).trans (add_le_add (h.bad g j) h4))

omit [Fintype M] in
/-- With private nonces a signer fails `L` times on a digest, listed or picked, with small probability. -/
theorem fails_at (g : A.Ω → Rho → Dig) (j : Fin N) : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L =>
    ¬ (A.sigOn signer z j (g z.ω z.f)).isSome) ≤ 1 / 2 ^ 54 + (81 / 82) ^ L :=
  (h.fails_sharp g j).trans (add_le_add_left (by norm_num) _)

omit [Fintype M] in
/-- With private nonces a signer fails 13,107 times on a digest, listed or picked, with probability at most `3 · 2^-55`. -/
theorem fails (g : A.Ω → Rho → Dig) (j : Fin N) : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N 13107 =>
    ¬ (A.sigOn signer z j (g z.ω z.f)).isSome) ≤ 3 / 2 ^ 55 := by
  have h4 := late (A := A) (L := 13107) g j (α := 1 / 82) (by norm_num)
  rw [show (1 : ℝ) - 1 / 82 = 81 / 82 by norm_num] at h4
  have a1 : ((81 : ℝ) / 82) ^ 13107 ≤ 1 / 2 ^ 55 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (by decide +kernel : 81 ^ 13107 * 2 ^ 55 ≤ 82 ^ 13107)
  exact (Pr_mono fun z hz => or_iff_not_imp_left.2 fun g => ⟨rate_ge_82 (not_not.1 g), hz⟩).trans
    ((Pr_or _ _).trans ((add_le_add (h.bad g j) (h4.trans a1)).trans (by norm_num)))
end Holds

omit [Fintype M] in
/-- The last step of `Size65`: the error terms of the general bound fit into those of `p`. -/
theorem finish {T Q QV R len : ℕ} {δ ε p : ℝ} (hT : 0 < T) (hL : L ≤ 13107)
    (hp : p = 1 - δ - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255) (hp0 : 0 < p)
    (key : ∀ p' : ℝ, p' = 1 - (δ + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512)) - N * N / 2 ^ 255 -
      N * (ε + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512) + (L * (1 / 2 ^ 295) + (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) +
        L * Q * (1 / 2 ^ 6000) + (Q + N) * (1 / 2 ^ 255))) → 0 < p' → Long T QV len (Real.logb 2 (1 / (1 / 2 ^ 6140))) p') :
    Long T QV len 6140 p ∧ (1 / 8 ≤ p → (QV = T → 8 * 767 * T ≤ len) ∧ (QV ≤ 2 ^ 64 * T → 8 * 759 * T ≤ len)) := by
  have e1 : Real.logb 2 (1 / (1 / 2 ^ 6140)) = 6140 := by
    rw [one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [e1] at key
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
  have hl := Long.mono (key _ rfl (hp0.trans_le ar)) hp0 ar
  exact ⟨hl, fun h8 => ⟨fun hq => bytes (k := 0) hl hT h8 (by norm_num) (by omega),
    fun hq => bytes (k := 64) hl hT h8 (by norm_num) hq⟩⟩
end MLDSA
end LowerBounds.Aggregate
