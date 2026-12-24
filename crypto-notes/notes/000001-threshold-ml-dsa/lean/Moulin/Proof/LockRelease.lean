import Moulin.Proof.LockHybrid
import Moulin.Proof.LockAlgebra
import Moulin.Proof.Release
/-! # The first step: real locks against the hybrid ones

One attempt at a time, as for the cover. Round 2 shows `Δ v - φ` less a corrupt part, and `φ` makes it uniform, so we
name it `u` and draw the keys given `u`. At round 3 the check value is `Δ (v - v') + (δ̃ - u)`. On a clean reply it is 0 and
the locks open exactly as in the hybrid game. Otherwise it is 0 with probability `P^-3` at most, and when it is not 0 both
locks are uniform. The seed and its stream are read alike in both games. -/
noncomputable section
namespace Moulin.Locks
open Classical Common Finset Function Moulin.Proof
open scoped ENNReal

section Param
variable {Q σ ι θ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) [DecidableEq ι]
/-- `close_of_step` for state distributions with a parameter that a step may change. -/
theorem close_of_step_param (i : ι) (μ μ' : θ → PMF σ) (ε : ℝ≥0∞)
    (step : ∀ (x : Q) (k : R x → Prog (ι × Q) (fun x => R x.2) Prop) (s : ι → σ) (t : θ),
      (∀ r s' t', Close ε (mean (μ t') fun a => win (par h) (k r) (update s' i a))
        (mean (μ' t') fun a => win (par h) (k r) (update s' i a))) →
      Close ε (mean (μ t) fun a => mean (h x a) fun r => win (par h) (k r.1) (update s i r.2))
        (mean (μ' t) fun a => mean (h x a) fun r => win (par h) (k r.1) (update s i r.2)))
    (A : Prog (ι × Q) (fun x => R x.2) Prop) (s : ι → σ) (t : θ) :
    Close ε (mean (μ t) fun a => win (par h) A (update s i a)) (mean (μ' t) fun a => win (par h) A (update s i a)) := by
  induction A generalizing s t with
  | ret a => exact .rfl' (by simp only [win_ret, mean_const])
  | draw p k ih => simp only [win_draw]; rw [mean_comm (μ t), mean_comm (μ' t)]; exact .mean p fun b => ih b s t
  | ask x k ih =>
    obtain ⟨j, x⟩ := x
    by_cases e : j = i
    · subst e
      simp only [win_ask, par, mean_map, update_self, update_idem]
      exact step x k s t fun r s' t' => ih r s' t'
    · simp only [win_ask, par, mean_map, update_of_ne e, update_comm (Ne.symm e)]
      rw [mean_comm (μ t), mean_comm (μ' t)]; exact .mean _ fun r => ih r.1 _ t
end Param

variable {ρ : Row} {m : ℕ} (hm : m ≤ 2 ^ 32) (hρ : ρ ∈ [Row.small, Row.large]) (p : Fin m)
include hm

/-- When no row of either lock is 0, both locks are uniform. -/
theorem locks_uniform (δ : F) (f : Fin 2 → Fp) (h : ∀ l, δ ≠ 0 ∨ f l ≠ 0) (c : Fin 2 → Fin (2 * m) → F)
    (G : (Fin 2 → Fin (2 * m) → F) → ℝ≥0∞) :
    mean (unif (Fin 2 → Fin (2 * m + 2) → F)) (fun Δ => G fun l => gather m (fun j => Δ l j * element δ (f l) j) + c l) =
      mean (unif _) G := by
  let M : (Fin 2 → Fin (2 * m + 2) → F) →+ (Fin 2 → Fin (2 * m) → F) :=
    AddMonoidHom.mk' (fun Δ l => gather m fun j => Δ l j * element δ (f l) j) fun a b => by
      funext l ι; simp only [gather, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  have hs : Surjective M := fun τ => by
    choose Δ hΔ using fun l => gather_onto hm (h l) (τ l)
    exact ⟨Δ, funext fun l => hΔ l⟩
  rw [← mean_unif_equiv (Equiv.addRight c) G]
  exact mean_unif_onto M hs fun W => G (W + c)

/-- When lock `l₀` is 0 under all keys and no row of the other lock is 0, lock `l₀` is its constant and the other is
uniform. -/
theorem lock_one (δ : F) (f : Fin 2 → Fp) (l₀ : Fin 2) (h0 : ∀ Δ : Fin (2 * m + 2) → F,
    gather m (fun j => Δ j * element δ (f l₀) j) = 0) (h1 : ∀ l, l ≠ l₀ → δ ≠ 0 ∨ f l ≠ 0) (c : Fin 2 → Fin (2 * m) → F)
    (G : (Fin 2 → Fin (2 * m) → F) → ℝ≥0∞) :
    mean (unif (Fin 2 → Fin (2 * m + 2) → F)) (fun Δ => G fun l => gather m (fun j => Δ l j * element δ (f l) j) + c l) =
      mean (unif (Fin (2 * m) → F)) fun W => G fun l => if l = l₀ then c l₀ else W := by
  obtain ⟨l₁, hl₁, hall⟩ : ∃ l₁, l₁ ≠ l₀ ∧ ∀ l, l ≠ l₀ → l = l₁ := ⟨l₀ + 1, by fin_cases l₀ <;> decide,
    fun l hl => by fin_cases l₀ <;> fin_cases l <;> simp_all⟩
  let M : (Fin 2 → Fin (2 * m + 2) → F) →+ (Fin (2 * m) → F) :=
    AddMonoidHom.mk' (fun Δ => gather m fun j => Δ l₁ j * element δ (f l₁) j) fun a b => by
      funext ι; simp only [gather, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  have hs : Surjective M := fun τ => by
    obtain ⟨Δ, hΔ⟩ := gather_onto hm (h1 l₁ hl₁) τ
    exact ⟨fun _ => Δ, hΔ⟩
  have e (Δ : Fin 2 → Fin (2 * m + 2) → F) : (fun l => gather m (fun j => Δ l j * element δ (f l) j) + c l) =
      fun l => if l = l₀ then c l₀ else M Δ + c l₁ := funext fun l => by
    by_cases hl : l = l₀
    · subst hl; rw [if_pos rfl, h0, zero_add]
    · rw [if_neg hl, hall l hl]; rfl
  simp only [e]
  rw [← mean_unif_equiv (Equiv.addRight (c l₁)) (fun W => G fun l => if l = l₀ then c l₀ else W)]
  exact mean_unif_onto M hs fun W => G fun l => if l = l₀ then c l₀ else W + c l₁
omit hm in
include hρ in
theorem real_locks (v : Fp) (cel : Fin 120) (C : Shares m) (u : F) (v' : Fp) (δ₂ : F) (ks : F × F)
    (K : F × (Fin 2 → Fin (2 * m + 2) → F)) :
    (fun l => (total v cel (K.1, algebraMap Fp F v * K.1 - u, K.2) - C).lock ρ v' δ₂ l + place p ks) =
    fun l => gather m (fun j => K.2 l j * element (algebraMap Fp F (v - v') * K.1 + (δ₂ - u))
      ((lockPoly (set ρ v' l)).eval (arg cel l : Fp)) j) + (place p ks - C.lock ρ v' δ₂ l) := by
  funext l
  have h7 := (oneOpens ρ hρ v' cel cel.2 l).2.1
  rw [lock_sub, ((sums m ρ v' δ₂ l).2 v cel (K.1, algebraMap Fp F v * K.1 - u, K.2) h7).2]
  have e : algebraMap Fp F v * K.1 - u + δ₂ - algebraMap Fp F v' * K.1 = algebraMap Fp F (v - v') * K.1 + (δ₂ - u) := by
    rw [map_sub]; ring
  simp only [e]; abel

include hρ in
/-- **One lock step.** Given `u`, the real locks over the keys are within `P^-3` of the hybrid ones, for any test. -/
theorem lock_step (ks : F × F) (v : Fp) (cel : Fin 120) (C : Shares m) (u : F) (v' : Fp) (δ₂ : F)
    (G : (Fin 2 → Fin (2 * m) → F) → ℝ≥0∞) (hG : ∀ L, G L ≤ 1) :
    Close Cover.eps (mean (unif (F × (Fin 2 → Fin (2 * m + 2) → F))) fun K =>
        G fun l => (total v cel (K.1, algebraMap Fp F v * K.1 - u, K.2) - C).lock ρ v' δ₂ l + place p ks)
      (mean (hybLocks ρ p C v' δ₂ ks (if v' = v ∧ δ₂ = u then outcome ρ v cel else none)) G) := by
  let c : Fin 2 → Fin (2 * m) → F := fun l => place p ks - C.lock ρ v' δ₂ l
  let f : Fin 2 → Fp := fun l => (lockPoly (set ρ v' l)).eval (arg cel l : Fp)
  let Φ : F → ℝ≥0∞ := fun δ => mean (unif (Fin 2 → Fin (2 * m + 2) → F)) fun Δ =>
    G fun l => gather m (fun j => Δ l j * element δ (f l) j) + c l
  have hL : (mean (unif (F × (Fin 2 → Fin (2 * m + 2) → F))) fun K =>
      G fun l => (total v cel (K.1, algebraMap Fp F v * K.1 - u, K.2) - C).lock ρ v' δ₂ l + place p ks) =
      mean (unif F) fun Δ => Φ (algebraMap Fp F (v - v') * Δ + (δ₂ - u)) := by
    rw [mean_unif_prod]
    exact congrArg _ (funext fun Δ => congrArg _ (funext fun ΔL => by rw [real_locks hρ p v cel C u v' δ₂ ks (Δ, ΔL)]))
  have hU : ∀ δ ≠ 0, Φ δ = mean (unif _) G := fun δ hδ => locks_uniform hm δ f (fun _ => .inl hδ) c G
  have hΦ1 : ∀ δ, Φ δ ≤ 1 := fun δ => mean_le_one _ fun _ => hG _
  rw [hL]
  by_cases hc : v' = v ∧ δ₂ = u
  · obtain ⟨rfl, rfl⟩ := hc
    rw [if_pos ⟨rfl, rfl⟩]
    have e : ∀ Δ : F, algebraMap Fp F (v' - v') * Δ + (δ₂ - δ₂) = 0 := fun Δ => by simp
    simp only [e, mean_const]
    have hf : ∀ l, f l = 0 ↔ outcome ρ v' cel = some l := fun l => by
      have o := oneOpens ρ hρ v' cel cel.2 l
      rw [← o.1]
      exact vanishes _ _ o.2.2 (by have := cel.2; simp only [arg]; split_ifs <;> omega)
    cases ho : outcome ρ v' cel with
    | none =>
      exact .rfl' (locks_uniform hm 0 f (fun l => .inr fun h0 => by simp [(hf l).1 h0] at ho) c G)
    | some l₀ =>
      simp only [hybLocks, mean_map]
      refine .rfl' (lock_one hm 0 f l₀ (fun Δ => ?_) (fun l hl => .inr fun h0 => hl ?_) c G)
      · rw [show f l₀ = 0 from (hf l₀).2 ho]; exact gather_zero_element Δ
      · have := (hf l).1 h0; rw [ho] at this; exact (Option.some_injective _ this).symm
  · rw [if_neg hc]
    change Close _ _ (mean (unif _) G)
    by_cases hv : v = v'
    · subst hv
      have hd : δ₂ - u ≠ 0 := sub_ne_zero.2 fun h => hc ⟨rfl, h⟩
      simp only [sub_self, map_zero, zero_mul, zero_add, hU _ hd, mean_const]
      exact .rfl' rfl
    · have hcv : algebraMap Fp F (v - v') ≠ 0 := (map_ne_zero_iff _ (algebraMap Fp F).injective).2 (sub_ne_zero.2 hv)
      have e1 : (mean (unif F) fun Δ => Φ (algebraMap Fp F (v - v') * Δ + (δ₂ - u))) = mean (unif F) Φ :=
        mean_unif_equiv ((Equiv.mulLeft₀ _ hcv).trans (Equiv.addRight (δ₂ - u))) Φ
      have e0 : mean (unif F) (fun δ => if δ = 0 then 1 else 0) = Cover.eps := by
        rw [mean_point, PMF.uniformOfFintype_apply, Cover.eps]
      have hM : mean (unif (Fin 2 → Fin (2 * m) → F)) G ≤ 1 := mean_le_one _ hG
      rw [e1, ← e0]
      constructor
      · rw [← mean_const (unif F) (mean (unif (Fin 2 → Fin (2 * m) → F)) G), ← mean_add]
        refine mean_mono _ fun δ => ?_
        by_cases h0 : δ = 0
        · rw [if_pos h0]; exact (hΦ1 δ).trans le_add_self
        · rw [if_neg h0, add_zero, hU δ h0]
      · rw [← mean_const (unif F) (mean (unif (Fin 2 → Fin (2 * m) → F)) G), ← mean_add]
        refine mean_mono _ fun δ => ?_
        by_cases h0 : δ = 0
        · rw [if_pos h0]; exact hM.trans le_add_self
        · rw [if_neg h0, add_zero, hU δ h0]
section Stages
variable {n : ℕ} (i : Fin n)
abbrev Player (m n : ℕ) := Prog (Fin n × Call m) (fun x => x.2.Reply) Prop
omit hm in
theorem mix_some (x : Call m) (s : Seed) (t : Mix m) : mix ρ p x (some s, t) = mixAt ρ p x s t := by
  simp only [mix, Seed.get, PMF.pure_bind]

omit hm in
/-- The real state after round 2, given `u` and the seed. -/
def sentReal (v : Fp) (cel : Fin 120) (C : Shares m) (u : F) (s : Seed) : PMF (Option Seed × Mix m) :=
  (unif (F × (Fin 2 → Fin (2 * m + 2) → F))).map fun K => (some s, .real (total v cel (K.1, algebraMap Fp F v * K.1 - u, K.2) - C))

include hρ in
theorem sent_close (v : Fp) (cel : Fin 120) (C : Shares m) (u : F) (A : Player m n) (S : Fin n → Option Seed × Mix m)
    (s : Seed) :
    Close Cover.eps (mean (sentReal v cel C u s) fun a => win (par (mix ρ p)) A (update S i a))
      (mean (PMF.pure ((some s, .hyb v cel C u) : Option Seed × Mix m)) fun a => win (par (mix ρ p)) A (update S i a)) := by
  refine close_of_step_param (mix ρ p) i (sentReal v cel C u) (fun s => PMF.pure (some s, .hyb v cel C u)) Cover.eps
    (fun x k S t ih => ?_) A S s
  simp only [sentReal, mean_map, mean_pure, mix_some]
  cases x with
  | second v₂ cel₂ C₂ =>
    simp only [mixAt, mean_pure]
    simpa only [sentReal, mean_map, mean_pure] using ih none S t
  | third v' δ₂ z =>
    simp only [mixAt, mean_map, mean_bind]
    rw [mean_comm (unif _) t.read]
    exact .mean _ fun r => lock_step hm hρ p t.ks v cel C u v' δ₂
      (fun L => win (par (mix ρ p)) (k (some (L, z + r.1))) (update S i (some r.2, .done))) fun _ => win_le_one _ _ _
  | hide k' =>
    by_cases hk : k' = t.ks
    · simp only [mixAt, hk, if_true, mean_map]
      rw [mean_comm (unif _) t.read]
      refine .mean _ fun r => ?_
      simpa only [sentReal, mean_map, mean_pure] using ih (some r.1) S r.2
    · simp only [mixAt, hk, if_false, mean_pure]
      simpa only [sentReal, mean_map, mean_pure] using ih none S t
include hρ in
theorem seeded_close (A : Player m n) (S : Fin n → Option Seed × Mix m) (s : Seed) :
    Close Cover.eps (win (par (mix ρ p)) A (update S i (some s, .startR))) (win (par (mix ρ p)) A (update S i (some s, .startH))) := by
  have := close_of_step_param (mix ρ p) i (fun s => PMF.pure ((some s, .startR) : Option Seed × Mix m))
    (fun s => PMF.pure (some s, .startH)) Cover.eps (fun x k S t ih => ?_) A S s
  · simpa only [mean_pure] using this
  simp only [mean_pure, mix_some]
  simp only [mean_pure] at ih
  cases x with
  | second v cel C =>
    simp only [mixAt, mean_map]
    have e : (mean (unif (Keys m)) fun K => win (par (mix ρ p)) (k (some (total v cel K - C).second))
        (update S i (some t, .real (total v cel K - C)))) =
        mean (unif F) fun u => mean (sentReal v cel C u t) fun a =>
          win (par (mix ρ p)) (k (some (u - C.second))) (update S i a) := by
      simp only [sentReal, mean_map, mean_unif_prod]
      conv_rhs => rw [mean_comm (unif F) (unif F)]
      refine congrArg _ (funext fun Δ => ?_)
      rw [← mean_unif_equiv (Equiv.subLeft (algebraMap Fp F v * Δ))]
      refine congrArg _ (funext fun u => congrArg _ (funext fun ΔL => ?_))
      have h2 : (total v cel (Δ, (Equiv.subLeft (algebraMap Fp F v * Δ)) u, ΔL) - C).second = u - C.second := by
        rw [second_sub]; simp only [Shares.second, total, Equiv.subLeft_apply]; ring
      rw [h2]; rfl
    rw [e]
    exact .mean _ fun u => by simpa only [mean_pure] using sent_close hm hρ p i v cel C u (k (some (u - C.second))) S t
  | third v' δ₂ z =>
    simp only [mixAt, mean_pure]
    exact ih none S t
  | hide k' =>
    by_cases hk : k' = t.ks
    · simp only [mixAt, hk, if_true, mean_map]
      exact .mean _ fun r => ih (some r.1) S r.2
    · simp only [mixAt, hk, if_false, mean_pure]
      exact ih none S t

include hρ in
theorem fresh_close (A : Player m n) (S : Fin n → Option Seed × Mix m) :
    Close Cover.eps (win (par (mix ρ p)) A (update S i (none, .startR))) (win (par (mix ρ p)) A (update S i (none, .startH))) := by
  have := close_of_step (mix ρ p) i (.pure ((none, .startR) : Option Seed × Mix m)) (.pure (none, .startH)) Cover.eps
    (fun x k S _ => ?_) A S
  · simpa only [mean_pure] using this
  have w (t : Mix m) : mean (mix ρ p x (none, t)) (fun r => win (par (mix ρ p)) (k r.1) (update S i r.2)) =
      mean (unif (F × F)) fun ks => win (par (mix ρ p)) (.ask (i, x) k) (update S i (some ⟨ks, none⟩, t)) := by
    simp only [mix, Seed.get, mean_bind, mean_map]
    refine congrArg _ (funext fun ks => ?_)
    simp only [win_ask, par, mean_map, update_self, update_idem, mix_some]
  simp only [mean_pure, w]
  exact .mean _ fun ks => seeded_close hm hρ p i (.ask (i, x) k) S _
end Stages

omit hm in
theorem Pr_attempts {σ : Type} {n : ℕ} (st : σ) (h : (x : Call m) → σ → PMF (x.Reply × σ)) (A : Player m n) :
    (attempts n st h).Pr A = (win (par h) A fun _ => st).toReal := by
  rw [Env.Pr, Env.law]; exact congrArg (fun p : PMF Prop => (p True).toReal) (PMF.pure_bind _ _)

omit hm in
theorem mix_ofReal (x : Call m) (s : Option Seed × Phase (Shares m)) :
    mix ρ p x (ofReal s) = (real ρ p x s).map fun r => (r.1, ofReal r.2) := by
  obtain ⟨o, ph⟩ := s
  have e : ∀ t : Seed, mixAt ρ p x t (ofReal (o, ph)).2 = (realAt ρ p x t ph).map fun r => (r.1, ofReal r.2) := by
    intro t
    cases x <;> cases ph <;> simp [mixAt, realAt, ofReal, apply_ite (PMF.map _), PMF.map_comp, Function.comp_def, PMF.pure_map]
  simp only [mix, real, PMF.map_bind]
  cases ph <;> exact congrArg _ (funext e)

include hρ in
theorem first_step' (n : ℕ) (A : Player m n) :
    |(attempts n (none, .start) (real ρ p)).Pr A - (attempts n (none, .startH) (mix ρ p)).Pr A| ≤ n / (P : ℝ) ^ 3 := by
  have e1 := win_par_embed (real ρ p) (mix ρ p) ofReal (mix_ofReal p) A (fun _ => (none, .start))
  have c := close_all (mix ρ p) ((none, .startR) : Option Seed × Mix m) (none, .startH) Cover.eps A
    fun i S => fresh_close hm hρ p i A S
  rw [Pr_attempts, Pr_attempts, ← e1]
  refine (c.real (win_le_one _ _ _) (win_le_one _ _ _)
    (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)))).trans_eq ?_
  rw [Cover.eps, Cover.fieldSize, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_pow, div_eq_mul_inv]
end Moulin.Locks
