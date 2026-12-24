import Common.Tools.Coupled
import Common.Tools.Law
import Common.Tools.Mean
/-! # The value of a run that is followed only through good states -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type}

/-- The value of a run under the host `h`. It is 1 once the run has stopped, 0 at a call from a state that is not good, and at the end 1 if `φ` holds. -/
def worth (h : (x : Q) → τ → PMF (R x × τ)) (stop good : τ → Prop) (φ : α → τ → Prop) : Prog Q R α → τ → ℝ≥0∞
  | .ret a, t => ind (stop t ∨ φ a t)
  | .draw l k, t => mean l fun a => worth h stop good φ (k a) t
  | .ask x k, t => if stop t then 1 else if good t then mean (h x t) fun r => worth h stop good φ (k r.1) r.2 else 0
variable {h : (x : Q) → τ → PMF (R x × τ)} {stop good : τ → Prop} {φ : α → τ → Prop}
theorem worth_stop (c : Prog Q R α) {t : τ} (ht : stop t) : worth h stop good φ c t = 1 := by
  induction c with
  | ret a => simp [worth, ind, ht]
  | draw l k ih => simp only [worth, ih, mean_const]
  | ask x k ih => simp only [worth, if_pos ht]
theorem worth_le_one (c : Prog Q R α) (t : τ) : worth h stop good φ c t ≤ 1 := by
  induction c generalizing t with
  | ret a => exact ind_le_one _
  | draw l k ih => exact mean_le_one _ fun a => ih a t
  | ask x k ih =>
    simp only [worth]; split_ifs
    exacts [le_rfl, mean_le_one _ fun r => ih _ _, zero_le_one]
/-- The chance that the run under the host `g` comes to a call that is bad. -/
def hit (g : (x : Q) → σ → PMF (R x × σ)) (B : Q → σ → Prop) : Prog Q R α → σ → ℝ≥0∞
  | .ret _, _ => 0
  | .draw l k, s => mean l fun a => hit g B (k a) s
  | .ask x k, s => if B x s then 1 else mean (g x s) fun r => hit g B (k r.1) r.2
variable {g : (x : Q) → σ → PMF (R x × σ)} {B : Q → σ → Prop}
/-- A run whose moves couple with those of `h` until a call is bad or the other run stops. -/
theorem le_worth {Inv : σ → τ → Prop} {W : α → σ → Prop}
    (step : ∀ x s t, Inv s t → ¬ B x s → ¬ stop t → good t ∧ Coupled (fun l r => stop r.2 ∨ (l.1 = r.1 ∧ Inv l.2 r.2)) 1 0 (g x s) (h x t))
    (win : ∀ a s t, W a s → Inv s t → stop t ∨ φ a t) (c : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    mean (lawWith g c s) (fun r => ind (W r.1 r.2)) ≤ worth h stop good φ c t + hit g B c s := by
  have one (c : Prog Q R α) (s : σ) : mean (lawWith g c s) (fun r => ind (W r.1 r.2)) ≤ 1 := mean_le_one _ fun _ => ind_le_one _
  induction c generalizing s t with
  | ret a => exact (mean_pure (a, s) _).trans_le ((ind_mono fun w => win _ _ t w hs).trans le_self_add)
  | draw l k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun a _ => ih a hs).trans (mean_add ..).le)
  | ask x k ih =>
    by_cases hb : B x s
    · rw [hit, if_pos hb]; exact (one _ _).trans le_add_self
    by_cases ht : stop t
    · rw [worth_stop _ ht]; exact (one _ _).trans le_self_add
    obtain ⟨gd, cp⟩ := step x s t hs hb ht
    simp only [worth, hit, if_neg ht, if_neg hb, if_pos gd, lawWith, mean_bind]
    refine (mean_mono _ fun l _ => le_tsub_add (a := hit g B (k l.1) l.2)).trans ?_
    rw [mean_add]
    refine add_le_add ((cp _ _ (fun _ => tsub_le_self.trans (one _ _)) fun l r e => tsub_le_iff_right.2 ?_).trans (by rw [one_mul, add_zero])) le_rfl
    rcases e with e | ⟨e, i⟩
    · rw [worth_stop _ e]; exact (one _ _).trans le_self_add
    · rw [← e]; exact ih _ i
theorem hit_exists {ι : Type} [Fintype ι] (B : ι → Q → σ → Prop) (c : Prog Q R α) (s : σ) :
    hit g (fun x s => ∃ i, B i x s) c s ≤ ∑ i, hit g (B i) c s := by
  induction c generalizing s with
  | ret a => exact bot_le
  | draw l k ih => exact (mean_mono _ fun a _ => ih a s).trans (mean_sum ..).le
  | ask x k ih =>
    by_cases e : ∃ i, B i x s
    · obtain ⟨i, b⟩ := id e
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => hit g (B i) (.ask x k) s) (fun _ _ => bot_le) (Finset.mem_univ i))
      simp only [hit, if_pos e, if_pos b, le_refl]
    · simp only [hit, not_exists.1 e, exists_false, if_false]
      exact (mean_mono _ fun r _ => ih _ _).trans (mean_sum ..).le
theorem hit_gone {Gone : σ → Prop} (gone : ∀ x s, Gone s → ¬ B x s ∧ ∀ r ∈ (g x s).support, Gone r.2) (c : Prog Q R α) {s : σ} (hs : Gone s) :
    hit g B c s ≤ 0 := by
  induction c generalizing s with
  | ret a => exact le_rfl
  | draw l k ih => exact mean_le _ fun a _ => ih a hs
  | ask x k ih => rw [hit, if_neg (gone x s hs).1]; exact mean_le _ fun r hr => ih _ ((gone x s hs).2 r hr)
/-- A host reads a secret only from the move on that shows it, and from there no call is bad. Then each marked call adds its chance over a fresh secret. -/
theorem hit_hidden {S : Type} (μ : PMF S) (k₀ : S) {g : S → (x : Q) → σ → PMF (R x × σ)} {B : S → Q → σ → Prop} {Fine Gone : σ → Prop} {o : Q → Bool} {δ : ℝ≥0∞}
    (fine : ∀ x s, Fine s → ∀ r ∈ (g k₀ x s).support, Fine r.2) (gone : ∀ k x s, Gone s → ¬ B k x s ∧ ∀ r ∈ (g k x s).support, Gone r.2)
    (blind : ∀ x s, Fine s → ¬ Gone s → (∀ k, g k x s = g k₀ x s) ∨ ∀ k, ∀ r ∈ (g k x s).support, Gone r.2)
    (rare : ∀ x s, mean μ (fun k => ind (B k x s)) ≤ (o x).toNat * δ) {c : Prog Q R α} {n : ℕ} (hc : Law.Calls o c n) {s : σ} (hs : Fine s) :
    mean μ (fun k => hit (g k) (B k) c s) ≤ n * δ := by
  induction c generalizing s n with
  | ret a => exact mean_le _ fun _ _ => bot_le
  | draw l c ih => exact (mean_comm ..).trans_le (mean_le _ fun a ha => ih a (hc a ha) hs)
  | ask x c ih =>
    by_cases hg : Gone s
    · exact mean_le _ fun k _ => (hit_gone (gone k) _ hg).trans bot_le
    have up (k) : hit (g k) (B k) (.ask x c) s ≤ ind (B k x s) + mean (g k x s) fun r => hit (g k) (B k) (c r.1) r.2 := by
      rw [hit]; split_ifs with e
      exacts [(ind_pos e).ge.trans le_self_add, le_add_self]
    refine (mean_mono _ fun k _ => up k).trans ?_
    rw [mean_add, ← Nat.add_sub_cancel' hc.1, Nat.cast_add, add_mul]
    refine add_le_add (rare x s) ?_
    rcases blind x s hs hg with e | e
    · simp only [e]
      exact (mean_comm ..).trans_le (mean_le _ fun r hr => ih _ (hc.2 _) (fine x s hs r hr))
    · exact mean_le _ fun k _ => mean_le _ fun r hr => (hit_gone (gone k) _ (e k r hr)).trans bot_le
end Gyre.Party.Many
