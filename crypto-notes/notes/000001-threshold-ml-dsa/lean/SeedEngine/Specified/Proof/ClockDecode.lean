import SeedEngine.Specified.Statement.Oracle
import SeedEngine.Keyed.Proof.Decode
/-! Values and what time shows, read from one uniform stream, against uniform values beside what time shows of a second stream. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Keyed Keyed.Proof
open scoped ENNReal
variable {O L W Sh α σ : Type} {RO : O → Type} {Y Raw : L → Type}

/-- The streams that were read, the values that their first readers took, and second streams that show the same to these readers. -/
def ClockPaired (read : W → (l : L) → Raw l → Y l) (shown : W → (l : L) → Raw l → Sh) (Owns : σ → W → L → Prop) (s : σ)
    (T : (l : L) → Option (Raw l)) (V : (l : L) → Option (Y l)) (T' : (l : L) → Option (Raw l)) : Prop :=
  ∀ l, (T l = none ∧ V l = none ∧ T' l = none) ∨
    ∃ w r r', T l = some r ∧ V l = some (read w l r) ∧ T' l = some r' ∧ shown w l r' = shown w l r ∧ Owns s w l

theorem clockDecode_tables [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [∀ l, Fintype (Raw l)] [∀ l, Nonempty (Raw l)]
    [i : Fintype ((l : L) → Y l)] [i' : Fintype ((l : L) → Raw l)] (read : W → (l : L) → Raw l → Y l)
    (shown : W → (l : L) → Raw l → Sh) (h : (c : O) → σ → PMF (RO c × σ)) {Owns : σ → W → L → Prop} {Bad : σ → Prop} {δ : ℝ}
    (keep : ∀ c s w l, Owns s w l → ∀ r ∈ (h c s).support, Owns r.2 w l)
    (stay : ∀ c s, Bad s → ∀ r ∈ (h c s).support, Bad r.2)
    (one : ∀ s w w' l, ¬ Bad s → Owns s w l → Owns s w' l → read w l = read w' l ∧ shown w l = shown w' l)
    (near : ∀ s w l, Owns s w l → leak (read w l) (shown w l) ≤ δ)
    {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1)
    (D : Prog (O ⊕ W × L) (Two RO fun y => Y y.2 × Sh) α) {n : ℕ} (hn : D.Calls Sum.isRight n) {s : σ}
    (hs : Owned (Y := fun l => Y l × Sh) h Owns D s)
    {T : (l : L) → Option (Raw l)} {V : (l : L) → Option (Y l)} {T' : (l : L) → Option (Raw l)}
    (hT : ClockPaired read shown Owns s T V T') :
    mean (unif ((l : L) → Raw l)) (fun g => mean (lawWith h (D.via (answering fun y : W × L =>
        (read y.1 y.2 (filled T g y.2), shown y.1 y.2 (filled T g y.2)))) s) fun r => φ r.1) ≤
      mean (unif ((l : L) → Y l)) (fun t => mean (unif ((l : L) → Raw l)) fun g => mean (lawWith h (D.via (answering fun y : W × L =>
        (filled V t y.2, shown y.1 y.2 (filled T' g y.2)))) s) fun r => min 1 (φ r.1 + ind (Bad r.2))) + n * ENNReal.ofReal δ := by
  induction D generalizing n s T V T' with
  | ret a =>
    simp only [run_ret (Y := fun l => Y l × Sh), mean_const]
    exact (le_min (hφ a) le_self_add).trans le_self_add
  | draw p k ih =>
    simp only [run_draw (Y := fun l => Y l × Sh)]
    simp only [mean_comm (unif ((l : L) → Raw l)) p]
    rw [mean_comm (unif ((l : L) → Y l)) p, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hn b) (hs b) hT
  | ask c k ih =>
    rcases c with y | ⟨w, l⟩
    · simp only [run_left (Y := fun l => Y l × Sh)]
      simp only [mean_comm (unif ((l : L) → Raw l)) (h y s)]
      rw [mean_comm (unif ((l : L) → Y l)) (h y s), ← mean_add_const]
      refine mean_mono _ fun r hr => ih r.1 (hn.2 r.1) (hs r hr) fun l => ?_
      rcases hT l with e | ⟨w, x, x', e₁, e₂, e₃, e₄, e₅⟩
      exacts [.inl e, .inr ⟨w, x, x', e₁, e₂, e₃, e₄, keep y s w l e₅ r hr⟩]
    by_cases hb : Bad s
    · refine (mean_le_one _ fun g => mean_le_one _ fun r => hφ _).trans (le_trans ?_ le_self_add)
      refine le_mean _ fun t _ => le_mean _ fun g _ => le_mean _ fun r hr => le_min le_rfl ?_
      rw [ind_pos (lawWith_inv (Inv := Bad) stay _ hb r hr)]
      exact le_add_self
    have pos : 1 ≤ n := hn.1
    have hk (a) : (k a).Calls Sum.isRight (n - 1) := hn.2 a
    simp only [run_right (Y := fun l => Y l × Sh)]
    rcases hT l with ⟨e₁, e₂, e₃⟩ | ⟨w', x, x', e₁, e₂, e₃, e₄, e₅⟩
    · let R (v : Y l) (x' : Raw l) : ℝ≥0∞ := mean (unif ((l : L) → Y l)) fun t => mean (unif ((l : L) → Raw l)) fun g =>
        mean (lawWith h ((k (v, shown w l x')).via (answering fun y : W × L =>
          (filled (update V l (some v)) t y.2, shown y.1 y.2 (filled (update T' l (some x')) g y.2)))) s)
            fun r => min 1 (φ r.1 + ind (Bad r.2))
      have right : (mean (unif ((l : L) → Y l)) fun t => mean (unif ((l : L) → Raw l)) fun g =>
          mean (lawWith h ((k (filled V t l, shown w l (filled T' g l))).via (answering fun y : W × L =>
            (filled V t y.2, shown y.1 y.2 (filled T' g y.2)))) s) fun r => min 1 (φ r.1 + ind (Bad r.2))) =
          mean (unif (Y l)) fun v => mean (unif (Raw l)) fun x' => R v x' := by
        rw [mean_redraw (Y := Y) l]
        refine mean_congr _ fun v _ => ?_
        rw [mean_comm (unif (Raw l))]
        refine mean_congr _ fun t _ => ?_
        rw [mean_redraw (Y := Raw) l]
        simp only [filled_update e₂, filled_update e₃, filled_self]
      refine le_trans ?_ (add_le_add_left right.ge _)
      rw [mean_redraw l]
      simp only [filled_update e₁, filled_self]
      let B (a : Y l × Sh) : ℝ≥0∞ := min 1 (⨅ x' : {x' : Raw l // shown w l x' = a.2}, R a.1 x')
      have one_step (x : Raw l) : (mean (unif ((l : L) → Raw l)) fun g => mean (lawWith h ((k (read w l x, shown w l x)).via
          (answering fun y : W × L => (read y.1 y.2 (filled (update T l (some x)) g y.2),
            shown y.1 y.2 (filled (update T l (some x)) g y.2)))) s) fun r => φ r.1) ≤
          B (read w l x, shown w l x) + ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
        rw [← min_add_add_right, ENNReal.iInf_add]
        refine le_min ((mean_le_one _ fun g => mean_le_one _ fun r => hφ _).trans le_self_add) (le_iInf fun ⟨x', e⟩ => ?_)
        have := ih (read w l x, shown w l x) (hk _) (hs.2 _) (T := update T l (some x))
          (V := update V l (some (read w l x))) (T' := update T' l (some x')) fun l' => by
            by_cases c : l' = l
            · subst c; exact .inr ⟨w, x, x', by simp, by simp, by simp, e, hs.1⟩
            · simpa only [update_of_ne c] using hT l'
        refine this.trans (le_of_eq ?_)
        simp only [R, show shown w l x' = shown w l x from e]
      refine (mean_mono _ fun x _ => one_step x).trans ?_
      rw [mean_add_const]
      have swap : mean (unif (Raw l)) (fun x => B (read w l x, shown w l x)) ≤
          (mean (unif (Y l)) fun v => mean (unif (Raw l)) fun x' => R v x') + ENNReal.ofReal δ := by
        rw [← mean_map (unif (Raw l)) (fun x => (read w l x, shown w l x)) B]
        refine (mean_le_add_excess _ _ fun a => min_le_left _ _).trans
          (add_le_add ?_ (excess_le_ofReal (near s w l hs.1)))
        rw [mean_bind]
        refine mean_mono _ fun v _ => ?_
        rw [mean_map]
        exact mean_mono _ fun x' _ => (min_le_right _ _).trans (iInf_le (fun x : {x : Raw l // shown w l x = shown w l x'} => R v x) ⟨x', rfl⟩)
      refine (add_le_add_left swap _).trans (le_of_eq ?_)
      rw [add_assoc]
      congr 1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' pos
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    · obtain ⟨o₁, o₂⟩ := one s w w' l hb hs.1 e₅
      have a₁ (g) : filled T g l = x := by simp [filled, e₁]
      have a₂ (t) : filled V t l = read w l x := by simp [filled, e₂, o₁]
      have a₃ (g) : shown w l (filled T' g l) = shown w l x := by simp [filled, e₃, o₂, e₄]
      simp only [a₁, a₂, a₃]
      refine (ih _ (hk _) (hs.2 _) hT).trans ?_
      gcongr
      exact Nat.sub_le _ _

/-- A run on values and on what time shows, both from uniform streams, lies below the run on uniform values beside what time shows of other
streams, up to δ for each read and the chance of a bad state, off which each label has one way to be read. -/
theorem clockDecode [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [∀ l, Fintype (Raw l)] [∀ l, Nonempty (Raw l)]
    [i : Fintype ((l : L) → Y l)] [i' : Fintype ((l : L) → Raw l)] (read : W → (l : L) → Raw l → Y l)
    (shown : W → (l : L) → Raw l → Sh) (h : (c : O) → σ → PMF (RO c × σ)) {Owns : σ → W → L → Prop} {Bad : σ → Prop} {δ : ℝ}
    (keep : ∀ c s w l, Owns s w l → ∀ r ∈ (h c s).support, Owns r.2 w l)
    (stay : ∀ c s, Bad s → ∀ r ∈ (h c s).support, Bad r.2)
    (one : ∀ s w w' l, ¬ Bad s → Owns s w l → Owns s w' l → read w l = read w' l ∧ shown w l = shown w' l)
    (near : ∀ s w l, Owns s w l → leak (read w l) (shown w l) ≤ δ)
    {D : Prog (O ⊕ W × L) (Two RO fun y => Y y.2 × Sh) α} {n : ℕ} (hn : D.Calls Sum.isRight n) {s : σ}
    (hs : Owned (Y := fun l => Y l × Sh) h Owns D s) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) :
    mean (unif ((l : L) → Raw l)) (fun g => mean (lawWith h (D.via (answering fun y : W × L =>
        (read y.1 y.2 (g y.2), shown y.1 y.2 (g y.2)))) s) fun r => φ r.1) ≤
      mean (unif ((l : L) → Y l)) (fun t => mean (unif ((l : L) → Raw l)) fun g => mean (lawWith h (D.via (answering fun y : W × L =>
        (t y.2, shown y.1 y.2 (g y.2)))) s) fun r => φ r.1 + ind (Bad r.2)) + n * ENNReal.ofReal δ := by
  refine (clockDecode_tables read shown h keep stay one near hφ D hn hs (T := fun _ => none) (V := fun _ => none) (T' := fun _ => none)
    fun _ => .inl ⟨rfl, rfl, rfl⟩).trans ?_
  exact add_le_add_left (mean_mono _ fun t _ => mean_mono _ fun g _ => mean_mono _ fun r _ => min_le_right _ _) _

end SeedEngine.Specified.Proof
