import GyreHelped.Proof.Blame.LazyBound
import GyreHelped.Proof.Blame.GoodTop
/-! # Public blame: from bounds on a served run to soundness and completeness

The game draws its setting and then serves the adversary's run. A bound on an event of the served run's final state, for
every setting, is a bound on the event in the game. A false sum against the hidden rows is a false sum against the true
messages, by Lagrange's identity. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped ENNReal

variable {N r : ℕ}

/-- The run of an adversary's program `p` served by the parties with the true preprocessing. -/
def served (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)
    (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)) :
    (W H expandA).Prog ((Bytes × Sig) × (State N r × Hidden)) :=
  p.serve (parties (fun y => call y) Γ (trueEngine Γ.a.2 sh)) ([], 0)

/-- In a served run with at most `nb` batches, an honest coordinator takes a false message with chance at most `nb q^-r`. -/
def CoBound : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r nb : ℕ) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)
  (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)), Γ.C.card < Γ.T →
  p.Calls (Sum.elim (fun _ => false) Ask.isBatch) nb →
  mean (law (served H expandA Γ sh p)) (fun v => ind (BadCo Γ v.2.1)) ≤ nb * ((q : ℝ≥0∞) ^ r)⁻¹

/-- In a served run with at most `nb` batches, a signer takes a false sum with chance at most `nb T q^-r`. -/
def SgBound : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N r nb : ℕ) (Γ : Setting N) (sh : Fin N → Vec 5 Fq)
  (p : Prog ((W H expandA).Q ⊕ Ask N r) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)), Γ.C.card < Γ.T →
  p.Calls (Sum.elim (fun _ => false) Ask.isBatch) nb →
  mean (law (served H expandA Γ sh p)) (fun v => ind (BadS Γ v.2.1)) ≤ nb * (Γ.T * ((q : ℝ≥0∞) ^ r)⁻¹)

theorem law_bind_true {α : Type} (p : LowerBounds.Exact.Plain α) (f : α → LowerBounds.Exact.Plain Prop) :
    law (p >>= f) True = mean (law p) fun a => law (f a) True := by
  rw [LowerBounds.Exact.law_bind, PMF.bind_apply]; rfl

theorem law_pure_true (P : Prop) : law (pure P : LowerBounds.Exact.Plain Prop) True = ind P := by
  rw [LowerBounds.Exact.law_pure, PMF.pure_apply]
  by_cases h : P
  · rw [ind_pos h, if_pos (eq_true h).symm]
  · rw [ind_neg h, if_neg fun e : True = P => h (e ▸ trivial)]

/-- **A bound on the served run is a bound in the game.** -/
theorem play_le {H : Bytes → Out} {expandA : Rho → Mat} (T nb : ℕ) (F : Forger H expandA N r)
    (hF : ∀ x held, (F.rest x held).Calls (Sum.elim (fun _ => false) Ask.isBatch) nb)
    (Bad : Setting N → State N r → Prop) {c : ℝ≥0∞}
    (hc : ∀ (Γ : Setting N) sh p, Γ.T = T → Γ.C.card < Γ.T → p.Calls (Sum.elim (fun _ => false) Ask.isBatch) nb →
      mean (law (served H expandA Γ sh p)) (fun v => ind (Bad Γ v.2.1)) ≤ c) :
    law (play T F fun f => Bad f.Γ f.st) True ≤ c := by
  unfold play
  refine (law_bind_true _ _).le.trans (mean_le _ fun a _ => ?_)
  refine (law_bind_true _ _).le.trans (mean_le _ fun s _ => ?_)
  refine (law_bind_true _ _).le.trans (mean_le _ fun Cx _ => ?_)
  obtain ⟨C, x⟩ := Cx
  dsimp only
  by_cases hT : T ≤ C.card
  · rw [if_pos hT]; exact (law_pure_true False).le.trans (by simp)
  · rw [if_neg hT]
    refine (law_bind_true _ _).le.trans (mean_le _ fun coef _ => ?_)
    refine (law_bind_true _ _).le.trans (le_trans (le_of_eq (mean_congr _ fun v _ => ?_))
      (hc ⟨H, a, image a.2 s, T, C⟩ (Layer.shamir (modq s.1) coef) _ rfl (not_le.1 hT) (hF x _)))
    obtain ⟨out, st, X⟩ := v
    exact law_pure_true _

theorem toReal_le_div {x : ℝ≥0∞} {k : ℕ} (h : x ≤ k * ((q : ℝ≥0∞) ^ r)⁻¹) : x.toReal ≤ k / (q : ℝ) ^ r := by
  have hq : (q : ℝ≥0∞) ^ r ≠ 0 := pow_ne_zero _ (by norm_num [q])
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (ENNReal.inv_ne_top.2 hq)) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    div_eq_mul_inv]

/-- At the end of a run, the true sum of a row is the hidden row with the key's term. -/
theorem truth_eq_sumTrue {f : Final N r} (h : Reach f) (hN : N < q) {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (hf : find f.st b a = some (B, t)) (row : Row) (c : Fin 256 → ℤ) : sumTrue B t row c = f.truth b a row c := by
  obtain ⟨hb, ha⟩ := find_some hf
  have hB := h.real b B hb
  have k := (h.more b B hb).att a t ha
  obtain ⟨coef, hcoef⟩ := h.share
  have hc : #B.S = f.Γ.T - 1 + 1 := by have := h.few; rw [hB.card]; omega
  rw [sumTrue, sum_messages hB.pub k.pub, hcoef, Layer.lagrange hN hc]
  rfl

theorem badS_of_not_tookTrue {f : Final N r} (h : Reach f) (hN : N < q) (hn : ¬ f.TookTrue) : BadS f.Γ f.st := by
  by_contra hb
  refine hn fun b a B t hf i row M hM => ?_
  by_contra e
  exact hb ⟨b, a, B, t, i, row, M, hf, hM, by rw [truth_eq_sumTrue h hN hf]; exact e⟩

/-- **An honest coordinator takes a false message with chance at most `q^-r` for each batch.** -/
theorem badC_le (hCo : CoBound) (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r)
    (hF : F.Bounds nb n) : (W H expandA).Pr (play T F BadC) ≤ nb / (q : ℝ) ^ r :=
  toReal_le_div (play_le T nb F (fun x held => (hF x held).1) BadCo fun Γ sh p _ hT hp => hCo H expandA N r nb Γ sh p hT hp)

/-- **A signer takes a false sum with chance at most `T q^-r` for each batch.** -/
theorem tookFalse_le (hSg : SgBound) (H : Bytes → Out) (expandA : Rho → Mat) (N r T nb n : ℕ) (F : Forger H expandA N r)
    (hF : F.Bounds nb n) (hN : N < q) : (W H expandA).Pr (play T F fun f => ¬ f.TookTrue) ≤ nb * T / (q : ℝ) ^ r := by
  refine (play_mono T F (goal' := fun f => BadS f.Γ f.st) fun f _ h hn => badS_of_not_tookTrue h hN hn).trans ?_
  have := toReal_le_div (k := nb * T) (r := r) (play_le T nb F (fun x held => (hF x held).1) BadS
    fun Γ sh p hΓ hT hp => (hSg H expandA N r nb Γ sh p hT hp).trans_eq (by rw [hΓ, Nat.cast_mul, mul_assoc]))
  rwa [Nat.cast_mul] at this

/-- **Soundness**, from the bound on the served run. -/
theorem soundness_of_bound (hCo : CoBound) : Soundness := soundness_of (badC_le hCo)

/-- **Completeness**, from the two bounds on the served run. -/
theorem completeness_of_bounds (hCo : CoBound) (hSg : SgBound) : Completeness :=
  completeness_of (fun H expandA N r T nb n F hF _ => badC_le hCo H expandA N r T nb n F hF) (tookFalse_le hSg)
end GyreHelped.Blame
