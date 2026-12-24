import Graupel.Keygen.Whole.Proof.Unread
import Common.Hops.Proof.Basic
/-! # Key generation: streams on coins that have not yet opened -/
noncomputable section
namespace Graupel.Keygen.Whole.Items
open Classical Finset Function Common Common.Threshold Common.Hop _root_.Graupel.Keygen.Whole.Order Unread
open Late (seen)
open scoped ENNReal

/-! ## Two values that are read late -/
/-- The values c and d are drawn before a run. No step from a state that is not open reads d, and such a step reads c only
if it opens the state. The potential Ψ c bounds the mean over d from an open state. -/
theorem late_two {Q α γ δ σ τ : Type} {R : Q → Type} {μ : PMF γ} {ν : PMF δ} {h : γ → δ → (x : Q) → σ → PMF (R x × σ)}
    {o : Q → Bool} {Inv : γ → δ → σ → Prop} {Op : σ → Prop} {π : σ → τ} {Φ : ℕ → σ → ℝ≥0∞} {Ψ : γ → ℕ → τ → ℝ≥0∞}
    {φ : γ → δ → α × σ → ℝ≥0∞} (keeps : ∀ c d x s, Inv c d s → ∀ r ∈ (h c d x s).support, Inv c d r.2)
    (same : ∀ x s, (∀ c d, Inv c d s) → ¬ Op s → ∀ c c' d, (h c d x s).map (seen Op π) = (h c' d x s).map (seen Op π))
    (blind : ∀ x s, (∀ c d, Inv c d s) → ¬ Op s → ∀ c d d', h c d x s = h c d' x s)
    (falls : ∀ c d x s n, (o x).toNat ≤ n → mean (h c d x s) (fun r => Φ (n - (o x).toNat) r.2) ≤ Φ n s)
    (opens : ∀ n s, mean μ (fun c => Ψ c n (π s)) ≤ Φ n s)
    (opened : ∀ c (p : Prog Q R α) n s, Law.Calls o p n → (∀ d, Inv c d s) → Op s →
      mean ν (fun d => mean (lawWith (h c d) p s) (φ c d)) ≤ Ψ c n (π s))
    (shut : ∀ c d a s, Inv c d s → ¬ Op s → φ c d (a, s) = 0)
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) {s : σ} (hs : ∀ c d, Inv c d s) (ho : ¬ Op s) :
    mean μ (fun c => mean ν fun d => mean (lawWith (h c d) p s) (φ c d)) ≤ Φ n s := by
  obtain ⟨c₀, -⟩ := μ.support_nonempty
  obtain ⟨d₀, -⟩ := ν.support_nonempty
  induction p generalizing n s with
  | ret a => simp only [lawWith, mean_pure, fun c d => shut c d a s (hs c d) ho, mean_const, zero_le]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    exact ((mean_congr _ fun c _ => mean_comm ..).trans (mean_comm ..)).le.trans (mean_le _ fun b hb => ih b (hp b hb) hs ho)
  | ask x k ih =>
    simp only [lawWith, mean_bind, fun c d => blind x s hs ho c d d₀]
    have all : ∀ c, ∀ r ∈ (h c d₀ x s).support, ∀ d, Inv c d r.2 := fun c r hr d =>
      keeps c d x s (hs c d) r (blind x s hs ho c d d₀ ▸ hr)
    let W (c : γ) : τ ⊕ R x × σ → ℝ≥0∞ :=
      Sum.elim (Ψ c (n - (o x).toNat)) fun r => mean ν fun d => mean (lawWith (h c d) (k r.1) r.2) (φ c d)
    calc _ ≤ mean μ fun c => mean ((h c d₀ x s).map (seen Op π)) (W c) := by
          refine mean_mono _ fun c _ => (mean_comm ..).le.trans ((mean_mono _ fun r hr => ?_).trans (Eq.ge (mean_map ..)))
          by_cases e : Op r.2
          · rw [seen, if_pos e]; exact opened c _ _ _ (hp.2 _) (all c r hr) e
          · rw [seen, if_neg e]; rfl
      _ = mean (h c₀ d₀ x s) fun r => mean μ fun c => W c (seen Op π r) := by
          simp only [same x s hs ho _ c₀, mean_map]; exact mean_comm ..
      _ ≤ mean (h c₀ d₀ x s) fun r => Φ (n - (o x).toNat) r.2 := by
          refine mean_mono _ fun r hr => ?_
          by_cases e : Op r.2
          · rw [seen, if_pos e]; exact opens _ _
          · rw [seen, if_neg e]
            refine ih r.1 (hp.2 _) (fun c => all c r ?_) e
            have : seen Op π r ∈ ((h c d₀ x s).map (seen Op π)).support :=
              same x s hs ho c c₀ d₀ ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
            obtain ⟨r', hr', e'⟩ := (PMF.mem_support_map_iff ..).1 this
            rw [seen, seen, if_neg e] at e'
            split at e'
            · cases e'
            · exact Sum.inr.inj e' ▸ hr'
      _ ≤ _ := falls c₀ d₀ x s n hp.1
/-- Two laws with no open result are equal if they look equal. -/
theorem eq_of_seen {β σ τ : Type} {Op : σ → Prop} {π : σ → τ} {l l' : PMF (β × σ)} (h : ∀ r ∈ l.support, ¬ Op r.2)
    (h' : ∀ r ∈ l'.support, ¬ Op r.2) (e : l.map (seen Op π) = l'.map (seen Op π)) : l = l' := ext_mean fun g => by
  have (l : PMF (β × σ)) (h : ∀ r ∈ l.support, ¬ Op r.2) : mean l g = mean (l.map (seen Op π)) (Sum.elim 0 g) :=
    (mean_congr _ fun r hr => by rw [seen, if_neg (h r hr)]; rfl).trans (mean_map ..).symm
  rw [this l h, this l' h', e]
/-- Among events on a finite type, one has the largest chance. -/
theorem exists_best {S W : Type} [Nonempty S] [Finite W] (μ : PMF W) (g : S → W → Prop) :
    ∃ a, ∀ b, mean μ (fun w => ind (g b w)) ≤ mean μ fun w => ind (g a w) := by
  obtain ⟨_, ⟨a, rfl⟩, h⟩ :=
    Set.exists_max_image (Set.range g) (fun P => mean μ fun w => ind (P w)) (Set.toFinite _) (Set.range_nonempty g)
  exact ⟨a, fun b => h _ ⟨b, rfl⟩⟩
/-- One place of a uniform vector may be drawn again. -/
theorem mean_redraw {ι β : Type} [DecidableEq ι] {_ : Fintype (ι → β)} {_ : Nonempty (ι → β)} [Fintype β] [Nonempty β] (i : ι)
    (g : (ι → β) → ℝ≥0∞) : mean (unif (ι → β)) g = mean (unif (ι → β)) fun v => mean (unif β) fun a => g (update v i a) := by
  let e : (ι → β) × β ≃ (ι → β) × β := Function.Involutive.toPerm (fun y => (update y.1 i y.2, y.1 i)) fun y => by simp
  have := mean_unif_equiv e fun y => g y.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm

/-! ## The chance that the table holds the stream of a uniform coin -/
/-- The chance of one coin. -/
def one : ℝ≥0∞ := (Fintype.card Coin : ℝ≥0∞)⁻¹
/-- The chance that the table t holds the stream g c of a uniform coin c. -/
def hit (g : Coin → Stream) (t : Answers) : ℝ≥0∞ := mean (unif Coin) fun c => ind (t (.inr (g c)) ≠ none)
/-- The table t with the answer a at the point z. -/
def put (t : Answers) (z : Oracle ⊕ Stream) (a : Two Oracle.Ans Stream.Ans z) : Answers :=
  @update _ _ (fun _ _ => propDecidable _) t z (some a)
theorem put_self (t z a) : put t z a z = some a := @update_self _ _ (_) ..
theorem put_ne (t) {y z} (h : y ≠ z) (a) : put t z a y = t y := @update_of_ne _ _ (_) _ _ h ..
theorem grows_put {t : Answers} {z} (h : t z = none) (a) : Grows t (put t z a) := fun y b e => by
  rw [put_ne _ (fun e' => by subst e'; rw [h] at e; cases e), e]
theorem hit_ro {g : Coin → Stream} (hg : Injective g) (z : Oracle ⊕ Stream) (t : Answers) :
    mean (ro dist z t) (fun r => hit g r.2) ≤ hit g t + z.isRight.toNat * one := by
  refine mean_le _ fun r hr => ?_
  rw [show r.2 = put t z r.1 from (mem_ro dist hr).1]
  rcases z with z | z
  · refine (mean_congr _ fun c _ => ?_).le.trans le_self_add
    rw [put_ne _ Sum.inr_ne_inl]
  · calc _ ≤ mean (unif Coin) fun c => ind (t (.inr (g c)) ≠ none) + ind (c ∈ {c | g c = z}) := mean_mono _ fun c _ => by
          refine (ind_mono fun e => ?_).trans (ind_or_le ..)
          by_cases hc : g c = z
          · exact .inr hc
          · rw [put_ne _ fun e => hc (Sum.inr.inj e)] at e; exact .inl e
      _ ≤ _ := by
          rw [mean_add]
          exact add_le_add le_rfl (mean_ind_mem_le _ (fun c => (unif_apply c).le) _ 1
            (Set.encard_le_one_iff.2 fun a b ha hb => hg (ha.trans hb.symm)))
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {w w' : Held} {lift : Party → RQ}
theorem take_calls {v : View} {ι : ℕ} {x : Reply} {p : Code View} (h : v.take ι x = some p) : Law.Calls Sum.isRight p 1 := by
  unfold View.take at h
  split at h <;> cases h
  all_goals first
    | trivial
    | exact ⟨le_rfl, fun _ => trivial⟩
    | exact ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => trivial⟩⟩⟩
/-- Each answer reads at most one stream. -/
theorem fixed_calls (x : Call T N F ⊕ Names) (u : Stage T N F) : Law.Calls Sum.isRight (fixed T N C loads F w lift x u) 1 := by
  obtain ⟨n, s, g, l⟩ := u
  rcases x with (m | z | ⟨i, x⟩) | σ
  · refine Law.calls_map.2 (calls_ite (Law.calls_map.2 (Law.calls_mono ?_ zero_le_one)) trivial)
    exact calls_via (k := 0) (Prog.Calls.none _ 0).law fun _ => ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rw [fixed_step]
    refine calls_ite trivial (Law.calls_map.2 ?_)
    rcases h : ((s.holding N C n w).view i).take ((s.holding N C n w).round i) x with _ | p
    · rw [step_none h]; trivial
    · rw [step_some h]
      exact calls_add (m := 0) (take_calls h) fun _ => calls_ite trivial (calls_ite trivial fun _ _ => trivial)
  · trivial
theorem hit_step {g : Coin → Stream} (hg : Injective g) (x : Call T N F ⊕ Names) (u : Stage T N F × Answers) :
    mean (served T N C loads F w lift x u) (fun r => hit g r.2.2) ≤ hit g u.2 + one := by
  rw [Unread.served, under, mean_map]
  simpa only [Nat.cast_one, one_mul] using mean_lawWith_le_calls (Ψ := hit g) (Inv := fun _ _ => True) (c := fun _ => false)
    (fun _ _ _ _ _ _ _ => trivial) (fun z t _ _ _ => hit_ro hg z t) (fixed_calls x u.1) (Prog.Calls.none _ 0).law trivial
/-- An answer that the table lacks may be drawn before the rest of a run. -/
theorem served_early {α : Type} (p : Prog _ _ α) (u : Stage T N F × Answers) {z : Oracle ⊕ Stream} (h : u.2 z = none)
    (φ : Stage T N F → ℝ≥0∞) : mean (lawWith (served T N C loads F w lift) p u) (fun r => φ r.2.1) = mean (dist z) fun a =>
      mean (lawWith (served T N C loads F w lift) p (u.1, put u.2 z a)) fun r => φ r.2.1 := by
  have e := ro_early dist z (p.serve (fixed T N C loads F w lift) u.1) u.2 h (φ := fun r => φ r.1.2) fun _ _ _ => rfl
  simp only [mean_lawWith_serve] at e
  exact e
end Graupel.Keygen.Whole.Items
