import Flurry.Proof.UnreadStep
import Common.MLDSA
import Common.Oracle
import Common.Basic
import Common.Dist
import Common.Prog
import Common.Tools.Mean
/-! # The step Laws: the sampler's distributions against the exact Gaussians -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q σ φ : Type} {R : Q → Type}

/-- The Opens that the limit U still allows. -/
def left (m : Mem G) : ℕ := G.U - m.opened.length
/-- A step other than Open keeps the history of Opens. -/
theorem opened_keeps (c : Code G σ R) (rho : Rho) (A : Mat) (x : Call G) (hx : x.writes = false) (m : Mem G) (K : σ) :
    Leaves (fun r => r.2.1.opened = m.opened) ((step c rho A x).run (m, K)) := by
  have h0 : (m.refused x).opened = m.opened := by
    cases x <;> first | rfl | (simp only [Mem.refused]; split_ifs <;> rfl)
  have h : ALeaves (fun _ => True) (inner c rho A m x) fun a _ => ∀ v ∈ a, v.2.opened = m.opened := by
    have b {α} (p : Act σ R α) {f : α → Act σ R (x.Value × Mem G)}
        (hf : ∀ a, ALeaves (fun _ => True) (f a) fun a _ => ∀ v ∈ a, v.2.opened = m.opened) :
        ALeaves (fun _ => True) (p >>= f) fun a _ => ∀ v ∈ a, v.2.opened = m.opened :=
      (ALeaves.any p).bind hf fun _ _ _ h => by cases h
    have e (v : x.Value × Mem G) (hv : v.2.opened = m.opened) :
        ALeaves (R := R) (fun _ : σ => True) (pure v) fun a _ => ∀ v ∈ a, v.2.opened = m.opened :=
      .pure _ fun _ _ _ h => by cases h; exact hv
    cases x with
    | «open» => simp [Call.writes] at hx
    | reveal => simp [Call.writes] at hx
    | g y => rw [inner_h]; exact b _ fun _ => e _ rfl
    | h y => rw [inner_f]; exact b _ fun _ => e _ rfl
    | finish κ sp sum =>
      refine b _ fun k => ?_
      cases k.done with
      | none => exact b _ fun _ => b _ fun _ => b _ fun _ => e _ rfl
      | some d => exact e _ rfl
    | _ => unfold inner; repeat first | exact e _ rfl | refine b _ fun _ => ?_
  rw [step_run]
  refine leaves_bind' (h K trivial) ?_
  rintro ⟨_ | v, s⟩ hv
  · exact h0
  · exact hv v rfl

variable (g : (z : Bytes ⊕ Own G) → Plain G z) (A : Mat) (rho : Rho) {k0 : ℝ≥0∞} {lp lp' : PMF Pair} {ln ln' : ℕ → PMF Pair}
theorem over_redrawn_open (b : Bool) (m : Mem G) (o : ℕ) (k : Key G) (K : Mid G) (F : Option Seed × Mid G → ℝ≥0∞) :
    amean g ((redrawn A b lp ln).open m o k) K F = mean (unif Seed) fun sp => mean lp fun s => F (some sp,
      (K.write True (.piece k.grp k.i) sp (k.ds k.i, k.body - ofPlain (image A s))).piece o k s) := by
  refine (over_sample ..).trans (congrArg _ (funext fun sp => (over_sample ..).trans (congrArg _ (funext fun s => ?_))))
  exact over_modify ..
theorem over_redrawn_reveal (b : Bool) (m : Mem G) (τ k a ct) (K : Mid G) (F : Option Seed × Mid G → ℝ≥0∞) :
    amean g ((redrawn A b lp ln).reveal m τ k a ct) K F = mean (unif Seed) fun sd => mean (ln #k.D) fun x => F (some sd,
      { K.write True (k.token k.i) sd (a.cm, a.sw - tokenPad A k x) with x := update K.x τ x }) := by
  refine (over_sample ..).trans (congrArg _ (funext fun sp => (over_sample ..).trans (congrArg _ (funext fun s => ?_))))
  exact over_modify ..
theorem amean_le {α : Type} {p : Act (Mid G) (Plain G) α} {K : Mid G} {F F' : Option α × Mid G → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ r, F r ≤ c * F' r) : amean g p K F ≤ c * amean g p K F' := by
  rw [amean, amean, ← mean_mul]; exact mean_mono _ fun r _ => h r

/-- One step costs the factor of its draw: an Open takes it from the Opens left, and a Reveal from its count. -/
theorem law_step (hk : 1 ≤ k0) (hp : ∀ x, lp x ≤ k0 * lp' x) (hn : ∀ T x, ln T x ≤ k0 * ln' T x) (x : Call G)
    (m : Mem G) (K : Mid G) (F : x.Reply × Mem G × Mid G → ℝ≥0∞) :
    mean (atFixed g (guard (redrawn A true lp ln)) rho A x (m, K)) (fun r => k0 ^ left r.2.1 * F r) ≤
      k0 ^ (x.isReveal.toNat + left m) * mean (atFixed g (guard (redrawn A true lp' ln')) rho A x (m, K)) F := by
  by_cases hx : x.writes = false
  · have e : atFixed g (guard (redrawn A true lp ln)) rho A x = atFixed g (guard (redrawn A true lp' ln')) rho A x := by
      unfold atFixed; rw [step_redrawn_other A rho x hx]
    rw [e, ← mean_mul]
    refine mean_mono _ fun r hr => ?_
    have := fx_leaves g (opened_keeps (guard (redrawn A true lp' ln')) rho A x hx m K) r hr
    rw [left, this]
    exact mul_le_mul_left (pow_le_pow_right₀ hk (Nat.le_add_left ..)) _
  cases x with
  | «open» o e sum =>
    rw [mean_open, mean_open]
    simp only [Call.isReveal, Bool.toNat_false, zero_add]
    cases m.offers o with
    | none => exact le_rfl
    | some a =>
      simp only [Option.elim_some]
      split_ifs with ok
      · refine amean_le g ?_
        rintro ⟨_ | kid, s⟩
        · exact le_rfl
        simp only [Option.elim_some, over_guard_open]
        split_ifs
        · rw [over_redrawn_open, over_redrawn_open, ← mean_mul]
          refine mean_mono _ fun sp _ => ?_
          have hl : left m = left (m.afterOpen o (newKey e a sum kid)) + 1 := by
            have := ok.2.2.2.2
            simp only [left, Mem.afterOpen, List.length_cons]; omega
          simp only [Option.elim_some]
          rw [mean_mul, hl, pow_succ k0, mul_assoc]
          exact mul_le_mul_right (mean_law_le hp _) _
        · exact le_rfl
      · exact le_rfl
  | reveal κ τ salt S L sum msg =>
    have one (y : ℝ≥0∞) : k0 ^ left m * y ≤ k0 ^ (1 + left m) * y :=
      mul_le_mul_left (pow_le_pow_right₀ hk (Nat.le_add_left ..)) _
    rw [mean_reveal, mean_reveal]
    simp only [Call.isReveal, Bool.toNat_true]
    rcases m.keys κ with _ | k
    · exact one _
    simp only [Option.elim_some]
    rcases k.done with _ | d
    · exact one _
    rcases m.tokens τ with _ | a
    · exact one _
    simp only [Option.elim_some]
    split_ifs
    · refine amean_le g ?_
      rintro ⟨_ | mu, s⟩
      · exact one _
      simp only [Option.elim_some, over_guard_reveal]
      split_ifs
      · exact one _
      · rw [over_redrawn_reveal, over_redrawn_reveal, ← mean_mul]
        refine mean_mono _ fun sd _ => ?_
        simp only [Option.elim_some]
        rw [show left (m.afterReveal κ τ k d.1 a msg ⟨k.kid, mu, salt, S, L, sum⟩) = left m from rfl, mean_mul, add_comm 1,
          pow_succ k0, mul_assoc]
        exact mul_le_mul_right (mean_law_le (hn _) _) _
    · exact one _
  | _ => exact absurd rfl hx

theorem law_worth (hk : 1 ≤ k0) (hp : ∀ x, lp x ≤ k0 * lp' x) (hn : ∀ T x, ln T x ≤ k0 * ln' T x)
    (fin : φ → Mem G × Mid G → ℝ≥0∞) (p : Prog (Call G) Call.Reply φ) : ∀ n s, p.Calls Call.isReveal n →
    worth (atFixed g (guard (redrawn A true lp ln)) rho A) fin p s ≤
      k0 ^ (n + left s.1) * worth (atFixed g (guard (redrawn A true lp' ln')) rho A) fin p s := by
  induction p with
  | ret f => intro n s _; simpa using le_mul_of_one_le_left' (one_le_pow₀ hk)
  | draw l k ih => intro n s h; simp only [worth_draw]; rw [← mean_mul]; exact mean_mono _ fun b _ => ih b n s (h b)
  | ask x k ih =>
    rintro n ⟨m, K⟩ ⟨h1, h2⟩
    simp only [worth_ask]
    refine le_trans (mean_mono _ fun r _ => ih r.1 _ r.2 (h2 r.1)) ?_
    simp only [pow_add, mul_assoc]
    rw [mean_mul]
    refine (mul_le_mul_right (law_step g A rho hk hp hn x m K _) _).trans (le_of_eq ?_)
    rw [pow_add, mul_assoc, ← mul_assoc (k0 ^ (n - _)), ← pow_add, Nat.sub_add_cancel h1]

theorem laws_hold : Laws := by
  intro G eS fit E 𝒜 qS qD v hs
  have hk : 1 ≤ ENNReal.ofReal (1 + eS) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [fit.small.1])
  refine (chance_le (.ofReal (1 + eS) ^ (G.U + v)) 0 fun g => ?_).trans (le_of_eq (add_zero _))
  rw [add_zero, mean_game, mean_game, ← mean_mul]
  refine mean_mono _ fun A _ => ?_
  rw [← mean_mul]
  refine mean_mono _ fun K _ => ?_
  rw [← mean_mul]
  refine mean_mono _ fun rho _ => ?_
  rw [add_comm G.U, ends_eq g (guard (sampled A true)) rho A (c' := guard (gaussian A)) rfl]
  exact law_worth g A rho hk fit.piece fit.nonce _ (𝒜 rho A) v (.empty, K) (hs rho A).2.2
end Flurry
