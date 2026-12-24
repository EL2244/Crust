import RimeCapped.Levers.Proof.Pick
import RimeCapped.Proof.Basics
import RimeCapped.Proof.End.Steps
/-! # The search for a fit value, and fresh values at distinct inputs -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro hro_some hro_none Loaded ball)
open scoped ENNReal
variable {ρ : Row}

/-- One try, for the map ch from values to challenges. -/
def seekLaw (ρ : Row) (ch : Out → Challenge) : PMF (Option (Out × Challenge)) := (unif Out).map fun o => if ρ.Fits (ch o) then some (o, ch o) else none
/-- The tries give a value of the law fitLaw, or none. -/
theorem tries_mix (ch : Out → Challenge) (n : ℕ) : ∃ τ τ' : ℝ≥0∞, τ + τ' = 1 ∧ (τ ≠ 0 → ∃ o, ρ.Fits (ch o)) ∧
    ∀ φ, mean (tries (seekLaw ρ ch) n) φ = τ * mean (fitLaw ρ ch) (fun o => φ (some (o, ch o))) + τ' * φ none := by
  induction n with
  | zero => exact ⟨0, 1, zero_add _, fun h => (h rfl).elim, fun φ => by simp [tries]⟩
  | succ n ih =>
    obtain ⟨τ, τ', e, f, h⟩ := ih
    set s := (unif Out).toOuterMeasure {o | ρ.Fits (ch o)}
    set s' := (unif Out).toOuterMeasure {o | ρ.Fits (ch o)}ᶜ
    have es : s + s' = 1 := event_compl _ _
    refine ⟨s + s' * τ, s' * τ', by rw [add_assoc, ← mul_add, e, mul_one, es], fun c => ?_, fun φ => ?_⟩
    · by_cases z : s = 0
      · exact f fun c' => c (by rw [z, c', mul_zero, add_zero])
      · exact let ⟨o, ho, _⟩ := event_ne_zero_iff.1 z; ⟨o, ho⟩
    · have : mean (tries (seekLaw ρ ch) (n + 1)) φ = mean (unif Out) fun o =>
          (if ρ.Fits (ch o) then φ (some (o, ch o)) else 0) + ind (o ∈ {o | ρ.Fits (ch o)}ᶜ) * mean (tries (seekLaw ρ ch) n) φ := by
        rw [tries]
        refine (mean_bind ..).trans ((mean_map ..).trans (congrArg _ (funext fun o => ?_)))
        by_cases c : ρ.Fits (ch o)
        · rw [if_pos c, if_pos c, ind_neg (by simpa using c), zero_mul, add_zero]; exact mean_pure ..
        · rw [if_neg c, if_neg c, ind_pos (by simpa using c), one_mul, zero_add]; rfl
      rw [this, mean_add, ← mul_mean_given, mean_mul_const, mean_ind, h]
      show s * mean (fitLaw ρ ch) _ + s' * _ = _
      ring

/-- The table with the values os at the inputs y. -/
def fill {n : ℕ} (T : Table) (y : Fin n → Bytes) (os : Fin n → Out) (z : Bytes) : Option Out := if h : ∃ m, y m = z then some (os h.choose) else T z
theorem fill_at {n : ℕ} {y : Fin n → Bytes} (hy : Injective y) (T : Table) (os) (m : Fin n) : fill T y os (y m) = some (os m) := by
  have h : ∃ m', y m' = y m := ⟨m, rfl⟩
  rw [fill, dif_pos h, hy h.choose_spec]
theorem fill_off {n : ℕ} {y : Fin n → Bytes} {z : Bytes} (h : ∀ m, y m ≠ z) (T : Table) (os) : fill T y os z = T z := dif_neg fun ⟨m, e⟩ => h m e
theorem fill_update {n : ℕ} {y : Fin n → Bytes} (hy : Injective y) (T : Table) (os) (m : Fin n) (o : Out) :
    update (fill T y os) (y m) (some o) = fill T y (update os m o) := funext fun z => by
  by_cases e : ∃ m', y m' = z
  · obtain ⟨m', rfl⟩ := e
    by_cases c : m' = m
    · subst c; rw [update_self, fill_at hy, update_self]
    · rw [update_of_ne (hy.ne c), fill_at hy, fill_at hy, update_of_ne c]
  · rw [update_of_ne fun c => e ⟨m, c.symm⟩, fill_off fun m' c => e ⟨m', c⟩, fill_off fun m' c => e ⟨m', c⟩]
theorem update_fill {n : ℕ} {y : Fin n → Bytes} {z : Bytes} (h : ∀ m, y m ≠ z) (T : Table) (os) (o : Option Out) :
    update (fill T y os) z o = fill (update T z o) y os := funext fun x => by
  by_cases e : x = z
  · subst e; rw [update_self, fill_off h, update_self]
  · simp only [update_of_ne e, fill]
theorem fill_cons {n : ℕ} {y : Fin (n + 1) → Bytes} (hy : Injective y) (T : Table) (o : Out) (os : Fin n → Out) :
    fill T y (Fin.cons o os) = fill (update T (y 0) (some o)) (fun m => y m.succ) os := funext fun z => by
  by_cases e : ∃ m, y m = z
  · obtain ⟨m, rfl⟩ := e
    rw [fill_at hy]
    refine m.cases ?_ fun m => (fill_at (y := fun m : Fin n => y m.succ) (fun _ _ e => Fin.succ_injective _ (hy e)) _ _ m).symm
    rw [fill_off fun m => hy.ne (Fin.succ_ne_zero m), update_self]; rfl
  · rw [fill_off fun m c => e ⟨_, c⟩, fill_off fun m c => e ⟨_, c⟩, update_of_ne fun c => e ⟨0, c.symm⟩]
attribute [local irreducible] sampleInBall
theorem ball_update {T : Table} {y : Bytes} (hy : y.length ≠ 48) (o : Option Out) : ball (update T y o) = ball T := funext fun v => by
  rw [ball, ball, update_of_ne fun e => hy (by rw [← e, length_take48])]
/-- Challenges at distinct new inputs come from independent uniform values. -/
theorem mean_each {n : ℕ} (mu : Bytes) (w : Fin n → Top) (h64 : mu.length = 64) (hw : Injective w) (T : Table) (hT : Loaded T)
    (new : ∀ m, T (mu ++ w1Encode (w m)) = none) (φ : (Fin n → Challenge) × Table → ℝ≥0∞) :
    mean (lawWith hro (each n fun m => Prod.snd <$> challengeOf call mu (w m)) T) φ =
      mean (unif (Fin n → Out)) fun os => φ (ball T ∘ os, fill T (fun m => mu ++ w1Encode (w m)) os) := by
  induction n generalizing T with
  | zero =>
    refine (mean_lawWith_pure ..).trans ((mean_const ..).symm.trans (congrArg _ (funext fun os => congrArg φ (Prod.ext (Subsingleton.elim ..) ?_))))
    exact funext fun z => (fill_off (y := fun m => mu ++ w1Encode (w m)) (fun m => m.elim0) T os).symm
  | succ n ih =>
    have len (m) : (mu ++ w1Encode (w m)).length ≠ 48 := by simp [h64, length_w1Encode]
    have inj : Injective fun m => mu ++ w1Encode (w m) := fun _ _ e => hw (w1Encode_injective (List.append_cancel_left e))
    rw [← mean_unif_congr (Fin.consEquiv fun _ => Out), mean_unif_prod, each, mean_lawWith_seq, mean_lawWith_map, challengeOf,
      mean_lawWith_call_seq, hro_none (new 0), mean_map]
    refine congrArg _ (funext fun o => ?_)
    have hT' : Loaded (update T (mu ++ w1Encode (w 0)) (some o)) := fun z hz => by
      rw [update_of_ne fun e : z = _ => len 0 (by rw [← e]; exact hz)]; exact hT z hz
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hT' (take 48 o) (length_take48 o))
    rw [mean_lawWith_call_seq, hro_some hv, mean_pure, mean_lawWith_pure, mean_lawWith_seq,
      ih (fun m => w m.succ) (fun _ _ e => Fin.succ_injective _ (hw e)) _ hT' fun m => by rw [update_of_ne (inj.ne (Fin.succ_ne_zero m)), new]]
    have e0 : sampleInBall v = ball T o := by rw [← ball_update (len 0) (some o), ball, hv, Option.getD_some]
    refine congrArg _ (funext fun os => (mean_lawWith_pure ..).trans ?_)
    rw [ball_update (len 0), e0]
    show φ (Fin.cons (ball T o) (ball T ∘ os), fill (update T (mu ++ w1Encode (w 0)) (some o)) (fun m => mu ++ w1Encode (w m.succ)) os) =
      φ (ball T ∘ Fin.cons o os, fill T (fun m => mu ++ w1Encode (w m)) (Fin.cons o os))
    rw [Fin.comp_cons, fill_cons inj]
end RimeCapped.Levers.End
