import LowerBounds.Generic.Dispersed.Proof.Worlds
import LowerBounds.Generic.Dispersed.Proof.Hops
import LowerBounds.Generic.Dispersed.Proof.Dispersal
import LowerBounds.Generic.Dispersed.Proof.Standard
/-! # The term for the stream, and the assembly of Theorem 1 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal
namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) {τ : Type} (A : ω.Opener) (Λ : Stock S) (ε : ℝ)

/-- `Z_j` on the coins of the two fresh runs. -/
def score {ω : Wrap S F} (C : Finset (Fin ω.N)) (k : S.Γ.PK × S.Γ.SK) (j : ℕ) (r : (Bytes × S.Γ.Sig) × ω.Book) (c c' : S.Coins) : ℝ :=
  if Event Λ C k.1 j r then (if r.2.Holds k.1 r.1.1 j (some r.1.2) then 1 else -ε) -
    (if S.signMu k.2 c (S.rep k.1 r.1.1) = some r.1.2 ∧ S.signMu k.2 c' (S.rep k.1 r.1.1) = some r.1.2 then factor ε else 0) else 0
/-- The chance that the distinguisher accepts, given the final pair and the book. -/
def accept (j : ℕ) : ω.Test := fun k r => mean (unif S.Coins) fun c => mean (unif S.Coins) fun c' =>
  min (.ofReal ((score Λ ε A.corrupt k j r c c' + ε + factor ε) / (1 + ε + factor ε))) 1

theorem stream_mean (hS : S.Hedged) (Qm : ℕ) [NeZero Qm] (g : Blocks F τ) (t : τ) :
    (mean (lawWith g (ω.toStream Λ A ε Qm) t) fun r => ind r.1) =
      mean (unif (Fin Qm)) fun j => ω.avg A (some j.val) g t (ω.accept A Λ ε j) := by
  rw [toStream, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun j => ?_)
  rw [mean_lawWith_seq, lawWith_empty, mean_map]
  refine mean_congr _ fun k hk => ?_
  have e1 : (fun m => lawWith g ((S.Γ.sign k.2 m).via (·.elim))) = drawn k.1 (coinLaw k.2) := by
    funext m u; rw [lawWith_empty, hS k hk]; rfl
  have e2 : (fun x => lawWith g (call (R := fun _ => Fin 136 → F) x)) = g := by funext x u; exact lawWith_call _ _ _
  rw [mean_lawWith_seq, ideal_mean, e1, e2]
  refine congrArg _ (funext fun eta => congrArg _ (funext fun ks => congrArg _ (funext fun r => ?_)))
  simp only [mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_sample, accept]
  refine congrArg _ (funext fun c => congrArg _ (funext fun c' => ?_))
  rw [mean_ind_eq]
  simp only [biased, PMF.ofFintype_apply, if_true, score, Event]
  congr

variable {ε} (hε : 0 < ε)
include hε
theorem factor_pos : 0 < factor ε := by unfold factor; positivity
theorem accept_eq (j : ℕ) (k r) : .ofReal (1 + ε + factor ε) * ω.accept A Λ ε j k r +
    (.ofReal ε * other A.corrupt k.1 Λ j r + .ofReal (factor ε) * twice A.corrupt k.1 (coinLaw k.2) Λ j r) =
    same A.corrupt k.1 Λ j r + .ofReal (ε + factor ε) := by
  have hc := factor_pos hε
  have hL : 0 < 1 + ε + factor ε := by positivity
  rw [twice, hit_sq, accept, ← mean_mul, ← mean_mul, ← mean_mul, add_comm (_ * other ..), ← add_assoc, ← mean_add, ← mean_add_const,
    ← mean_const (unif S.Coins) (_ + _)]
  refine congrArg _ (funext fun c => ?_)
  rw [← mean_mul, ← mean_mul, ← mean_mul, ← mean_add, ← mean_add_const, ← mean_const (unif S.Coins) (same .. + _)]
  refine congrArg _ (funext fun c' => ?_)
  have key : ∀ z : ℝ, 0 ≤ z + ε + factor ε → z ≤ 1 → ENNReal.ofReal (1 + ε + factor ε) *
      min (.ofReal ((z + ε + factor ε) / (1 + ε + factor ε))) 1 = .ofReal (z + ε + factor ε) := fun z h0 h1 => by
    rw [min_eq_left (ENNReal.ofReal_le_one.2 ((div_le_one hL).2 (by linarith))), ← ENNReal.ofReal_mul hL.le, mul_div_cancel₀ _ hL.ne']
  unfold score same other
  by_cases e : Event Λ A.corrupt k.1 j r
  · by_cases h : r.2.Holds k.1 r.1.1 j (some r.1.2) <;>
    by_cases t : S.signMu k.2 c (S.rep k.1 r.1.1) = some r.1.2 ∧ S.signMu k.2 c' (S.rep k.1 r.1.1) = some r.1.2 <;>
    simp only [e, h, t, if_true, if_false, ind, and_self, not_true, not_false_iff, and_false, mul_one, mul_zero, add_zero, zero_add] <;>
    rw [key _ (by linarith) (by linarith)]
    · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) hc.le, ← ENNReal.ofReal_add zero_le_one (by linarith)]
      congr 1; ring
    · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
      congr 1; ring
    · rw [← ENNReal.ofReal_add (by linarith) hc.le, ← ENNReal.ofReal_add (by linarith) hε.le]
      congr 1; ring
    · rw [← ENNReal.ofReal_add (by linarith) hε.le]
      congr 1; ring
  · simp only [e, if_false, ind, false_and, mul_zero, zero_mul, add_zero, zero_add]
    simpa using key 0 (by linarith) zero_le_one
omit hε in
theorem accept_le_one (j k r) : ω.accept A Λ ε j k r ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => min_le_right _ _
theorem avg_accept (j : ℕ) (g : Blocks F τ) (t : τ) : .ofReal (1 + ε + factor ε) * ω.avg A (some j) g t (ω.accept A Λ ε j) +
    (.ofReal ε * ω.avg A (some j) g t (fun k => other A.corrupt k.1 Λ j) +
      .ofReal (factor ε) * ω.avg A (some j) g t fun k => twice A.corrupt k.1 (coinLaw k.2) Λ j) =
    ω.avg A (some j) g t (fun k => same A.corrupt k.1 Λ j) + .ofReal (ε + factor ε) := by
  rw [← avg_mul, ← avg_mul, ← avg_mul, ← avg_add, ← avg_add, ← ω.avg_const A (some j) g t (.ofReal (ε + factor ε)), ← avg_add]
  exact congrArg _ (funext fun k => funext fun r => ω.accept_eq A Λ hε j k r)

omit hε in
theorem avg_apart (hω : ω.Sized) (j : ℕ) (φ : ω.Test) (hφ : ∀ k r, ¬ Event Λ A.corrupt k.1 j r → φ k r = 0) :
    ω.avg A none noBlocks () φ = mean (unif (Key F)) fun wk => ω.avg A (some j) (ω.keyBlocks wk) () φ := by
  unfold avg
  rw [mean_comm (unif (Key F)) (law S.Γ.keygen)]
  refine congrArg _ (funext fun k => ?_)
  rw [mean_comm (unif (Key F)) (unif (Key F))]
  refine congrArg _ (funext fun eta => ?_)
  rw [mean_comm (unif (Key F))]
  exact congrArg _ (funext fun ks => ω.apart A.corrupt ks (drawn k.1 (coinLaw k.2)) k.1 hω j (φ k) (hφ k) _ ())

/-- One number: `Same_j` against `Other_j`, `Twice_j` and the gap of the distinguisher. -/
theorem same_le (hω : ω.Sized) (j : ℕ) : (ω.avg A none noBlocks () fun k => same A.corrupt k.1 Λ j).toReal ≤
    ε * (ω.avg A none noBlocks () fun k => other A.corrupt k.1 Λ j).toReal +
    factor ε * (ω.avg A none noBlocks () fun k => twice A.corrupt k.1 (coinLaw k.2) Λ j).toReal +
    (1 + ε + factor ε) * ((mean (unif (Key F)) fun wk => ω.avg A (some j) (ω.keyBlocks wk) () (ω.accept A Λ ε j)).toReal -
      (ω.avg A (some j) (fresh _ _) (fun _ => none : BlockTable F) (ω.accept A Λ ε j)).toReal) := by
  have hc := factor_pos hε
  have hL : 0 < 1 + ε + factor ε := by positivity
  have real := congrArg (mean (unif (Key F))) (funext fun wk => ω.avg_accept A Λ hε j (ω.keyBlocks wk) ())
  simp only [mean_add, mean_mul, mean_const] at real
  rw [← ω.avg_apart A Λ hω j (fun k => same A.corrupt k.1 Λ j) fun k r h => ind_neg fun e => h e.1,
    ← ω.avg_apart A Λ hω j (fun k => other A.corrupt k.1 Λ j) fun k r h => ind_neg fun e => h e.1,
    ← ω.avg_apart A Λ hω j (fun k => twice A.corrupt k.1 (coinLaw k.2) Λ j) fun k r h => by rw [twice, ind_neg h, zero_mul]] at real
  have ideal := ω.avg_accept A Λ hε j (fresh _ _) (fun _ => none : BlockTable F)
  have le : ω.avg A (some j) (fresh _ _) (fun _ => none : BlockTable F) (fun k => same A.corrupt k.1 Λ j) ≤
      .ofReal ε * ω.avg A (some j) (fresh _ _) (fun _ => none : BlockTable F) (fun k => other A.corrupt k.1 Λ j) +
      .ofReal (factor ε) * ω.avg A (some j) (fresh _ _) (fun _ => none : BlockTable F)
        fun k => twice A.corrupt k.1 (coinLaw k.2) Λ j := by
    rw [← avg_mul, ← avg_mul, ← avg_add]
    exact mean_mono _ fun k _ => mean_mono _ fun eta _ => mean_mono _ fun ks _ => ω.hit A.corrupt ks k.1 (coinLaw k.2) Λ hε j _
  have t1 : ∀ {τ : Type} hide (g : Blocks F τ) t, ω.avg A hide g t (fun k => same A.corrupt k.1 Λ j) ≠ ⊤ := fun _ _ _ =>
    ω.avg_ne_top A _ _ _ fun _ _ => ind_le_one _
  have t2 : ∀ {τ : Type} hide (g : Blocks F τ) t, ω.avg A hide g t (fun k => other A.corrupt k.1 Λ j) ≠ ⊤ := fun _ _ _ =>
    ω.avg_ne_top A _ _ _ fun _ _ => ind_le_one _
  have t3 : ∀ {τ : Type} hide (g : Blocks F τ) t, ω.avg A hide g t (fun k => twice A.corrupt k.1 (coinLaw k.2) Λ j) ≠ ⊤ :=
    fun _ _ _ => ω.avg_ne_top A _ _ _ fun _ _ => ω.twice_le_one Λ _
  have t4 : ω.avg A (some j) (fresh _ _) (fun _ => none : BlockTable F) (ω.accept A Λ ε j) ≠ ⊤ :=
    ω.avg_ne_top A _ _ _ (ω.accept_le_one A Λ j)
  have t5 : (mean (unif (Key F)) fun wk => ω.avg A (some j) (ω.keyBlocks wk) () (ω.accept A Λ ε j)) ≠ ⊤ :=
    mean_ne_top _ fun _ => ω.avg_le_one A _ _ _ (ω.accept_le_one A Λ j)
  have m := fun (x : ℝ) {y : ℝ≥0∞} (h : y ≠ ⊤) => ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := x)) h
  have conv : ∀ {a o w s : ℝ≥0∞}, a ≠ ⊤ → o ≠ ⊤ → w ≠ ⊤ → s ≠ ⊤ → .ofReal (1 + ε + factor ε) * a + (.ofReal ε * o + .ofReal (factor ε) * w) =
      s + .ofReal (ε + factor ε) → (1 + ε + factor ε) * a.toReal + (ε * o.toReal + factor ε * w.toReal) = s.toReal + (ε + factor ε) :=
    fun ha ho hw hs h => by
      have := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_add (m _ ha) (ENNReal.add_ne_top.2 ⟨m _ ho, m _ hw⟩), ENNReal.toReal_add (m _ ho) (m _ hw),
        ENNReal.toReal_add hs ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hL.le, ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by positivity)] at this
  have r1 := conv t5 (t2 _ _ _) (t3 _ _ _) (t1 _ _ _) real
  have r2 := conv t4 (t2 _ _ _) (t3 _ _ _) (t1 _ _ _) ideal
  have r3 := Common.toReal_le_add (m _ (t2 _ _ _)) (m _ (t3 _ _ _)) le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal hc.le] at r3
  linarith

omit hε in
theorem keyed_stream (hS : S.Hedged) (Qm : ℕ) [NeZero Qm] : Qm * keyed ω.stream (ω.toStream Λ A ε Qm) =
    ∑ j ∈ range Qm, ((mean (unif (Key F)) fun wk => ω.avg A (some j) (ω.keyBlocks wk) () (ω.accept A Λ ε j)).toReal -
      (ω.avg A (some j) (fresh _ _) (fun _ => none : BlockTable F) (ω.accept A Λ ε j)).toReal) := by
  have fin : ∀ g : ℕ → ℝ≥0∞, (∀ j, g j ≠ ⊤) → Qm * (mean (unif (Fin Qm)) fun j => g j).toReal = ∑ j ∈ range Qm, (g j).toReal :=
    fun g hg => by
      rw [mean_unif, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_sum fun (j : Fin Qm) _ => hg j,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne Qm)), Fin.sum_univ_eq_sum_range fun j => (g j).toReal]
  rw [keyed, pr_closed, pr_random, mean_lawWith_sample_seq, sum_sub_distrib, mul_sub,
    ← fin _ fun j => mean_ne_top _ fun _ => ω.avg_le_one A _ _ _ (ω.accept_le_one A Λ j),
    ← fin _ fun j => ω.avg_ne_top A _ _ _ (ω.accept_le_one A Λ j), ← ω.stream_mean A Λ ε hS, mean_comm]
  congr 3
  refine congrArg _ (funext fun wk => ?_)
  rw [lawWith_via, ← ω.stream_mean A Λ ε hS]
  rfl

theorem core_le (hΛ : Λ.Fits) (hω : ω.Sized) (Qm : ℕ) [NeZero Qm] (hA : ω.Values A Qm) :
    Env.closed.Pr (ω.last A) ≤ ω.core Λ A ε Qm := by
  have hc := factor_pos hε
  have h1 := ω.last_le A Λ hΛ hA
  have h2 := ω.forged_le A Λ hΛ
  have h3 := ω.other_le A Λ hA
  have h4 := ω.twice_le A Λ hΛ hA
  have h5 := sum_le_sum fun j (_ : j ∈ range Qm) => ω.same_le A Λ hε hω j
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← ω.keyed_stream A Λ hΛ.1] at h5
  have h6 := mul_le_mul_of_nonneg_left (h3.trans h2) hε.le
  have h7 := mul_le_mul_of_nonneg_left h4 hc.le
  rw [core, mul_assoc _ (Qm : ℝ)]
  linarith
end Wrap

theorem opens : Opens := fun _ Λ _ _ _ ω A _ Qm _ hΛ hω hε hA =>
  (ω.hops_le A hΛ.1).trans (add_le_add (ω.core_le A Λ hε hΛ hω Qm hA) le_rfl)
theorem unforgeable : Unforgeable := fun S Λ F _ _ ρ E _ B' Qs Qm _ δ ε B D hΛ hP hB hε => by
  obtain ⟨h1, h2⟩ := disperses S F ρ E B' Qs Qm δ B D hP hB
  exact h1.trans (add_le_add (opens S Λ F ρ.toWrap _ ε Qm hΛ hP.1 hε h2) le_rfl)
theorem atStandard : Standard := by
  intro X b F _ _ ρ E _ B' Qs Qm _ B D hf hω hN hE hC hD hφ hB A
  have h := unforgeable _ (stock X b) F ρ E B' Qs Qm (1 / 2 ^ 193) (1 / 16) B D (standardFits X b).1
    ⟨hω, hN, hE, hC, hD, by positivity, fun φ hm => ⟨(hφ φ hm).1, ?_⟩⟩ hB (by norm_num)
  · rw [Wrap.core, show Wrap.factor (1 / 16) = 289 / 64 by norm_num [Wrap.factor]] at h
    rw [← hf]
    refine h.trans (le_of_eq ?_)
    norm_num [stock, A]
  · have : ((2 ^ 192 * φ.np * spread ρ.N ρ.f φ.g * φ.κ * B' : ℕ) : ℝ) ≤ φ.Bsm := by exact_mod_cast (hφ φ hm).2
    push_cast at this
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith

end LowerBounds.Generic.Dispersed
