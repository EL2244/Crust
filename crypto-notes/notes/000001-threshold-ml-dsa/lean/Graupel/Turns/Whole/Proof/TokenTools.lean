import Common.Hops.Proof.On
import Common.Tools.GaussVec
import Common.Tools.Product
/-! # Graupel with tokens: tools on products, tables and runs -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens.Tool
open Classical Finset Function Common Common.Hop MeasureTheory
open scoped ENNReal
variable {Q Q' Z Z₀ α β σ τ ι κ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type} {n m : ℕ}

/-- A part of independent draws. -/
theorem each_part (p : Fin n → PMF β) {e : Fin m → Fin n} (he : Injective e) :
    (each n p).map (· ∘ e) = each m fun i => p (e i) := by
  ext w
  let f : Fin n → β → ℝ≥0∞ := extend e (fun i x => ind (x = w i)) fun _ _ => 1
  have out : ∀ c ∉ Set.range e, f c = fun _ => 1 := fun c hc => extend_apply' _ _ _ hc
  have : ∀ v : Fin n → β, ind (v ∘ e = w) = ∏ c, f c (v c) := fun v => by
    rw [← Fintype.prod_of_injective e he (fun i => ind (v (e i) = w i)) _ (fun c hc => by rw [out c hc])
      fun i => by simp only [f, he.extend_apply]]
    by_cases h : v ∘ e = w
    · rw [ind_pos h]; exact (prod_eq_one fun i _ => ind_pos (congrFun h i)).symm
    · obtain ⟨i, hi⟩ := ne_iff.1 h
      rw [ind_neg h]; exact (prod_eq_zero (mem_univ i) (ind_neg hi)).symm
  rw [← mean_ind_eq, mean_map]
  simp only [this]
  rw [Gauss.mean_each_prod, each_apply]
  exact (Fintype.prod_of_injective e he _ _ (fun c hc => by rw [out c hc, mean_const])
    fun i => by simp only [f, he.extend_apply, mean_ind_eq]).symm
theorem mean_each_part (p : Fin n → PMF β) {e : Fin m → Fin n} (he : Injective e) (g : (Fin m → β) → ℝ≥0∞) :
    mean (each n p) (fun y => g (y ∘ e)) = mean (each m fun i => p (e i)) g := by rw [← each_part p he, mean_map]
/-- One of many independent draws may be made first. -/
theorem mean_pi_update [Fintype κ] [DecidableEq κ] (P : κ → PMF β) (j : κ) (p : PMF β) (g : (κ → β) → ℝ≥0∞) :
    mean (Subgaussian.pi (update P j p)) g = mean p fun a => mean (Subgaussian.pi P) fun v => g (update v j a) := by
  have key (P : κ → PMF β) (g : (κ → β) → ℝ≥0∞) : mean (Subgaussian.pi P) g = mean (P j) fun b =>
      ∑' z : {k // k ≠ j} → β, (∏ k : {k // k ≠ j}, P k (z k)) * g ((Equiv.funSplitAt j β).symm (b, z)) := by
    unfold mean
    rw [← (Equiv.funSplitAt j β).symm.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    have h2 : ∏ k : {k // k ≠ j}, P k ((Equiv.funSplitAt j β).symm (b, z) k) = ∏ k : {k // k ≠ j}, P k (z k) :=
      prod_congr rfl fun k _ => by simp [k.2]
    rw [Subgaussian.pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j, h2]
    simp [mul_assoc]
  have put (a b : β) (z) : update ((Equiv.funSplitAt j β).symm (b, z)) j a = (Equiv.funSplitAt j β).symm (a, z) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [key, update_self]
  refine congrArg _ (funext fun a => ?_)
  rw [key]
  simp only [put, mean_const]
  exact tsum_congr fun z => congrArg (· * _) (prod_congr rfl fun k _ => by rw [update_of_ne k.2])
/-- A bound at each fixed table, with a finite sum of further programs, holds for drawn tables. -/
theorem lazy_le_sum [∀ z, Countable (V z)] [Fintype ι] (ν : (z : Z) → PMF (V z)) (p p' : Prog Z V Bool) (b : ι → Prog Z V Bool)
    (h : ∀ g, fixed g p true ≤ fixed g p' true + ∑ i, fixed g (b i) true) :
    lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true + ∑ i, lazy ν (b i) (fun _ => none) true := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, e] at h ⊢
  refine (lintegral_mono h).trans (le_of_eq ?_)
  rw [lintegral_add_left (measurable_fixed p' indB), lintegral_finsetSum _ fun i _ => measurable_fixed (b i) indB]
theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_play {I : Type} (g : (z : Z) → V z) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) : fixed g (play f h l A) true = mean (fixed g f) fun y =>
      val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2 := by
  rw [play, fixed_bind, bind_true]; exact congrArg _ (funext fun y => fixed_run ..)
theorem fixed_second (g : (z : Z₀ ⊕ Z) → Two V₀ V z) (p : Prog Z V α) : fixed g (second p) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem leaves_fixed {g : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun b hb => (PMF.mem_support_pure_iff ..).1 hb ▸ h
  | draw q k ih => exact fun a ha => have ⟨b, _, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha; ih b (h b) a ha
  | ask z k ih => exact ih _ (h _)
/-- Code that makes no marked call below keeps what the other calls keep. -/
theorem under_keeps {h : (x : Q') → τ → Prog Z V (R' x × τ)} (G : (z : Z₀ ⊕ Z) → Two V₀ V z) (view : τ → ι) {mark : Q' → Bool}
    (keep : ∀ x t, ¬ mark x → ∀ r ∈ (fixed (fun z => G (.inr z)) (h x t)).support, view r.2 = view t)
    {p : Prog (Q' ⊕ Z₀) (Two R' V₀) α} (hp : Law.Calls (onBelow mark) p 0) :
    ∀ t, ∀ r ∈ (fixed G (p.serve (under V₀ h) t)).support, view r.2 = view t := by
  induction p with
  | ret a => exact fun t r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ rfl
  | draw q k ih => exact fun t r hr => have ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; ih b (hp b hb) t r hr
  | ask y k ih =>
    intro t r hr
    rcases y with x | z
    · obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 (fixed_bind G (second (h x t)) _ ▸ hr :)
      have no : ¬ mark x := fun c => by simpa [c] using hp.1
      exact (ih w.1 (Law.calls_mono (hp.2 _) (Nat.sub_le ..)) w.2 r hr).trans (keep x t no w (fixed_second G _ ▸ hw))
    · exact ih _ (hp.2 _) t r hr
/-- A call that a layer sends below as it is. -/
theorem fixed_forward {h : (x : Q') → τ → Prog Z V (R' x × τ)} (G : (z : Z₀ ⊕ Z) → Two V₀ V z) (x : Q') (t : τ) (f : R' x → α)
    (φ : α × τ → β) : fixed G (φ <$> (Prog.ask (Sum.inl x) fun v => .ret (f v) : Prog (Q' ⊕ Z₀) (Two R' V₀) α).serve (under V₀ h) t) =
      (fixed (fun z => G (.inr z)) (h x t)).map fun r => φ (f r.1, r.2) := by
  rw [fixed_map, ← fixed_second G]
  exact (congrArg _ (fixed_map G (fun r => (f r.1, r.2)) (second (h x t)))).trans (PMF.map_comp ..)

variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_le_one (one : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) (s : σ) : val h fin p s ≤ 1 :=
  val_le_falls (fun _ => 1) one (fun _ _ => (avg_const ..).le) p s
/-- A potential on distributions of states, which the steps may draw late. -/
theorem val_le_mixed (μ : τ → PMF σ) (Ψ : τ → ℝ≥0∞) (one : ∀ a s, fin a s ≤ 1) (last : ∀ a t, mean (μ t) (fin a) ≤ Ψ t)
    (step : ∀ x t F, (∀ r, F r ≤ 1) → (∀ r t', mean (μ t') (fun s => F (r, s)) ≤ Ψ t') →
      mean (μ t) (fun s => mean (h x s) F) ≤ Ψ t) (p : Prog Q R α) : ∀ t, mean (μ t) (val h fin p) ≤ Ψ t := by
  induction p with
  | ret a => exact fun t => (congrArg _ (funext fun s => val_ret h fin a s)).trans_le (last a t)
  | draw q k ih =>
    exact fun t => (congrArg _ (funext fun s => val_draw h fin q k s)).trans_le
      ((mean_comm ..).trans_le (mean_le _ fun b _ => ih b t))
  | ask x k ih =>
    exact fun t => (congrArg _ (funext fun s => val_ask h fin x k s)).trans_le
      (step x t _ (fun r => val_le_one one ..) fun r t' => ih r t')
/-- A simulation that holds until the right side has won. -/
theorem val_le_won (Rel : σ → τ → Prop) (won : τ → Prop) (one : ∀ a s, fin a s ≤ 1) (top : ∀ a t, won t → 1 ≤ fin' a t)
    (stay : ∀ x t, won t → ∀ r ∈ (h' x t).support, won r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r, F r ≤ 1) → (∀ r, won r.2 → 1 ≤ F' r) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → mean (h x s) F ≤ mean (h' x t) F') (p : Prog Q R α) :
    ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have sure (p : Prog Q R α) : ∀ t, won t → 1 ≤ val h' fin' p t := by
    induction p with
    | ret a => exact fun t w => (top a t w).trans_eq (val_ret ..).symm
    | draw q k ih => exact fun t w => (le_mean _ fun b _ => ih b t w).trans_eq (val_draw ..).symm
    | ask x k ih => exact fun t w => (le_mean _ fun r hr => ih r.1 r.2 (stay x t w r hr)).trans_eq (val_ask ..).symm
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e; rw [val_ask, val_ask]
    exact step x s t _ _ e (fun r => val_le_one one ..) (fun r w => sure _ _ w) fun r s' t' e' => ih r s' t' e'
end Graupel.Proof.Sign.Tokens.Tool
