import Fips204.ReadsOn.Statement
import Common.Tools.Law
noncomputable section
namespace ReadsOn
open Common Common.Hop Fips204.LongBall Classical Function
open Fips204 (Xof Bound ml65 stream expandA verifyInternal pkDecode sigDecode toPK toSig)
open scoped ENNReal
variable {I Q Z α β γ δ σ : Type} {R : Q → Type} {V : Z → Type} {bad : (z : Z) → Set (V z)}

theorem Until.refl (p : Prog Z V α) : Until bad Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw p k ih => exact .draw p ih
  | ask z k ih => exact .ask z fun v _ => ih v
theorem Until.mono {r r' : α → β → Prop} (e : ∀ a b, r a b → r' a b) {p : Prog Z V α} {p'} (h : Until bad r p p') : Until bad r' p p' := by
  induction h with
  | ret h => exact .ret (e _ _ h)
  | draw p _ ih => exact .draw p ih
  | ask z _ ih => exact .ask z ih
theorem Until.flip {r : α → β → Prop} {p : Prog Z V α} {p'} (h : Until bad r p p') : Until bad (fun b a => r a b) p' p := by
  induction h with
  | ret h => exact .ret h
  | draw p _ ih => exact .draw p ih
  | ask z _ ih => exact .ask z ih
theorem Until.bind {r : α → β → Prop} {r' : γ → δ → Prop} {p : Prog Z V α} {p'} (h : Until bad r p p') {f f'}
    (hf : ∀ a b, r a b → Until bad r' (f a) (f' b)) : Until bad r' (p >>= f) (p' >>= f') := by
  induction h with
  | ret h => exact hf _ _ h
  | draw p _ ih => exact .draw p ih
  | ask z _ ih => exact .ask z ih
theorem Until.serve {h h' : (x : Q) → σ → Prog Z V (R x × σ)} (e : ∀ x s, Until bad Eq (h x s) (h' x s)) (A : Prog Q R α) (s : σ) :
    Until bad Eq (A.serve h s) (A.serve h' s) := by
  induction A generalizing s with
  | ret a => exact .ret rfl
  | draw p k ih => exact .draw p fun c => ih c s
  | ask x k ih => exact (e x s).bind fun a b e => e ▸ ih a.1 a.2
theorem Until.reading {re : (z : Z) → V z → V z} (e : ∀ z, ∀ v ∉ bad z, re z v = v) (p : Prog Z V α) : Until bad Eq p (reading re p) := by
  induction p with
  | ret a => exact .ret rfl
  | draw p k ih => exact .draw p ih
  | ask z k ih =>
    refine .ask z fun v hv => ?_
    show Until bad Eq (k v) (ReadsOn.reading re (k (re z v)))
    rw [e z v hv]; exact ih v

variable {ν : (z : Z) → PMF (V z)}
theorem until_le {c : Z → Bool} {ε : ℝ≥0∞} (small : ∀ z, (ν z).toOuterMeasure (bad z) ≤ (c z).toNat * ε) {p p' : Prog Z V Prop}
    (h : Until bad (fun a b => b → a) p p') : ∀ (n : ℕ) T, Law.Calls c p n ∨ Law.Calls c p' n → (∀ z v, T z = some v → v ∉ bad z) →
    lazy ν p' T True ≤ lazy ν p T True + n * ε := by
  induction h with
  | @ret a b h =>
    intro n T _ _
    refine le_add_right ?_
    simp only [lazy, PMF.pure_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (eq_true (h (h1 ▸ trivial))).symm h2
    all_goals exact zero_le
  | draw p _ ih =>
    intro n T hc hT
    simp only [lazy, PMF.bind_apply]
    calc _ ≤ ∑' a, (p a * lazy ν _ T True + p a * (n * ε)) := ENNReal.tsum_le_tsum fun a => by
            by_cases ha : a ∈ p.support
            · rw [← mul_add]; exact mul_le_mul_right (ih a n T (hc.imp (· a ha) (· a ha)) hT) _
            · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | @ask z k k' _ ih =>
    intro n T hc hT
    have h1 : (c z).toNat ≤ n := hc.elim (·.1) (·.1)
    have h2 v := hc.imp (·.2 v) (·.2 v)
    simp only [lazy]
    cases hz : T z with
    | some v =>
      exact (ih v (hT z v hz) _ T (h2 v) hT).trans (by gcongr; exact Nat.sub_le ..)
    | none =>
      simp only [PMF.bind_apply]
      calc _ ≤ ∑' v, (ν z v * lazy ν (k v) (update T z (some v)) True + ν z v * ((n - (c z).toNat : ℕ) * ε) + (bad z).indicator (ν z) v) :=
            ENNReal.tsum_le_tsum fun v => by
              by_cases hv : v ∈ bad z
              · rw [Set.indicator_of_mem hv]
                exact le_add_left (mul_le_of_le_one_right' (PMF.coe_le_one _ _))
              · rw [← mul_add]
                refine le_add_right (mul_le_mul_right (ih v hv _ _ (h2 v) fun y w hw => ?_) _)
                by_cases e : y = z
                · subst e; rw [update_self] at hw; cases hw; exact hv
                · rw [update_of_ne e] at hw; exact hT y w hw
        _ ≤ _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ← PMF.toOuterMeasure_apply, add_assoc]
          gcongr
          refine (add_le_add le_rfl (small z)).trans (le_of_eq ?_)
          rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel h1]

variable {S : Set Out} {e : ℕ}
theorem HashAt.small (H : HashAt ν S) (m : (unif Out).toOuterMeasure S ≤ 1 / 2 ^ e) (z : Z) :
    (ν z).toOuterMeasure (H.short z) ≤ (H.isH z).toNat * (1 / 2 ^ e) := by
  cases hz : H.isH z with
  | false => simp [HashAt.short, hz]
  | true =>
    have : H.short z = H.read z ⁻¹' S := by ext; simp [HashAt.short, hz]
    rw [this, ← PMF.toOuterMeasure_map_apply, H.uniform z hz]
    simpa using m

theorem pr_at (H : HashAt ν S) (m : (unif Out).toOuterMeasure S ≤ 1 / 2 ^ e) {p p' : Prog Z V Prop} {n : ℕ}
    (h : Until H.short (fun a b => b → a) p p') (hc : Law.Calls H.isH p n ∨ Law.Calls H.isH p' n) :
    (Env.random ν).Pr p' ≤ (Env.random ν).Pr p + n / 2 ^ e := by
  have := until_le (H.small m) h n (fun _ => none) hc fun _ _ e => by cases e
  unfold Env.Pr
  rw [Env.law_random, Env.law_random]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, by finiteness⟩) this).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (by finiteness)]
  simp [div_eq_mul_inv]
theorem pr_le (H : HashAt ν) {p p' : Prog Z V Prop} {n : ℕ} (h : Until H.short (fun a b => b → a) p p')
    (hc : Law.Calls H.isH p n ∨ Law.Calls H.isH p' n) : (Env.random ν).Pr p' ≤ (Env.random ν).Pr p + n / 2 ^ 425 := pr_at H short_mass h hc
theorem lifts : Lifts := fun _ _ _ H _ _ hc => ⟨fun _ h => pr_le H h (.inl hc), fun _ h => abs_sub_le_iff.2
  ⟨sub_le_iff_le_add'.2 (pr_le H (h.flip.mono fun _ _ e => e ▸ id) (.inr hc)),
    sub_le_iff_le_add'.2 (pr_le H (h.mono fun _ _ e => e ▸ id) (.inl hc))⟩⟩
theorem Until.next {r' : γ → δ → Prop} {p p' : Prog Z V α} (h : Until bad Eq p p') {f f'}
    (hf : ∀ a, Until bad r' (f a) (f' a)) : Until bad r' (p >>= f) (p' >>= f') := h.bind fun a _ e => e ▸ hf a
theorem Until.pair {p p' : Prog Z V (α × σ)} (h : Until bad Eq p p') : Until bad (fun y y' => y.1 = y'.1 ∧ y.2 = y'.2) p p' :=
  h.mono fun _ _ e => e ▸ ⟨rfl, rfl⟩
theorem nests : Nests := fun _ _ _ _ _ _ _ _ => ⟨.refl, fun _ _ _ _ h hf => h.next hf, fun _ _ A s e => .serve e A s, fun h h' A e => by
  induction A with
  | ret a => exact .ret rfl
  | draw p k ih => exact .draw p ih
  | ask x k ih => exact (e x).next ih⟩
theorem aside_until : Aside := by
  intro Z Z' α V V' ν' bad p p' h
  suffices ∀ T, Until bad Eq (p.serve (keeps ν') T) (p'.serve (keeps ν') T) from (this _).next fun _ => .refl _
  induction h with
  | ret h => exact fun T => h ▸ .refl _
  | draw p _ ih => exact fun T => .draw p fun c => ih c T
  | ask z _ ih =>
    intro T
    cases z with
    | inl z => exact .ask z fun v hv => ih v hv T
    | inr z => exact (Until.refl (keeps ν' (.inr z) T)).next fun r => ih r.1 id r.2
end ReadsOn
