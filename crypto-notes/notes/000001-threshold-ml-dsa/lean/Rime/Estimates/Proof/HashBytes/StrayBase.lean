import Common.Hops.Proof.LawSim
import Rime.Estimates.Proof.HashBytes.Plan
open Common.Hop
noncomputable section
namespace Rime.Estimates.Whole
open Classical Function Shared.Games Common Rime.Estimates.Encoding
open scoped ENNReal
variable {Z Z' Q α β σ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}
theorem avg_add (p : PMF β) (f f' : β → ℝ≥0∞) : avg p (fun b => f b + f' b) = avg p f + avg p f' := by
  unfold avg; simp only [mul_add]; exact ENNReal.tsum_add
theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
theorem avg_le_one (p : PMF β) {f : β → ℝ≥0∞} (h : ∀ b, f b ≤ 1) : avg p f ≤ 1 :=
  (avg_le_avg fun b _ => h b).trans (avg_const ..).le
theorem one_le_avg {p : PMF β} {f : β → ℝ≥0∞} (h : ∀ b ∈ p.support, 1 ≤ f b) : 1 ≤ avg p f :=
  (avg_const p 1).ge.trans (avg_le_avg h)
theorem fixed_route (g : (z : Z') → V' z) (r : (z : Z) → Prog Z' V' (V z)) (v : (z : Z) → V z)
    (h : ∀ z, fixed g (r z) = .pure (v z)) (p : Prog Z V α) : fixed g (p.via r) = fixed v p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (fixed_bind g (r x) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem leaves_at {P : α → Prop} {p : Prog Z V α} (g : (z : Z) → V z) (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask x k ih => exact ih _ (h _)
theorem log_grows (watch : Z → Bool) (g : (z : Z) → V z) (p : Prog Z V α) (l : Seen V) :
    ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, l ⊆ r.2 := by
  induction p generalizing l with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact fun _ h => h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b l a hb
  | ask x k ih =>
    intro r hr y hy
    refine ih (g x) (if watch x then ⟨x, g x⟩ :: l else l) r hr ?_
    split_ifs
    · exact List.mem_cons_of_mem _ hy
    · exact hy
variable {good : Z → Prop} {rare : (z : Z) → V z → Prop} {watch : Z → Bool} {g gL gR : (z : Z) → V z}
theorem proper_le (seen : ∀ z v, rare z v → watch z) (hL : ∀ z, good z → gL z = g z) (hR : ∀ z, good z → gR z = g z)
    {P : α → Prop} {F F₁ F₃ : α → ℝ≥0∞} {F₂ : α × Seen V → ℝ≥0∞} (one : ∀ a, F a ≤ 1)
    (keep : ∀ a l, P a → F a ≤ F₁ a + F₂ (a, l) + F₃ a) (hit : ∀ a l, (∃ y ∈ l, rare y.1 y.2) → 1 ≤ F₂ (a, l))
    {p : Prog Z V α} (h : Proper good rare p P) (l : Seen V) : avg (fixed gL p) F ≤
      avg (fixed gR p) F₁ + avg (fixed g (p.serve (logger watch) l)) F₂ + avg (fixed g p) F₃ := by
  induction p generalizing l with
  | ret a => exact (avg_pure ..).le.trans ((keep a l h).trans (by
      show _ ≤ avg (.pure a) F₁ + avg (.pure (a, l)) F₂ + avg (.pure a) F₃
      simp only [avg_pure, le_refl]))
  | draw q k ih =>
    show avg (q.bind _) F ≤ avg (q.bind _) F₁ + avg (q.bind _) F₂ + avg (q.bind _) F₃
    simp only [avg_bind', ← avg_add]
    exact avg_le_avg fun b hb => ih b (h b hb) l
  | ask x k ih =>
    show avg (fixed gL (k (gL x))) F ≤ avg (fixed gR (k (gR x))) F₁ +
      avg (fixed g ((k (g x)).serve (logger watch) (if watch x then ⟨x, g x⟩ :: l else l))) F₂ + avg (fixed g (k (g x))) F₃
    rw [hL x h.1, hR x h.1]
    rcases h.2 (g x) with r | r
    · refine (avg_le_one _ one).trans ((one_le_avg fun a ha => hit a.1 a.2 ⟨⟨x, g x⟩, ?_, r⟩).trans (le_add_self.trans le_self_add))
      exact log_grows watch g _ _ a ha (by rw [if_pos (seen _ _ r)]; exact List.mem_cons_self)
    · exact ih _ r _
theorem val_le_one (h : (x : Q) → σ → PMF (R x × σ)) {fin : α → σ → ℝ≥0∞} (one : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) (s : σ) :
    val h fin p s ≤ 1 := avg_le_one _ fun r => one r.1 r.2
theorem one_le_val {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (D : σ → Prop) (last : ∀ a s, D s → 1 ≤ fin a s)
    (stay : ∀ x s, D s → ∀ r ∈ (h x s).support, D r.2) (p : Prog Q R α) : ∀ s, D s → 1 ≤ val h fin p s := by
  induction p with
  | ret a => intro s d; rw [val_ret]; exact last a s d
  | draw q k ih => intro s d; rw [val_draw]; exact one_le_avg fun b _ => ih b s d
  | ask x k ih => intro s d; rw [val_ask]; exact one_le_avg fun r hr => ih r.1 r.2 (stay x s d r hr)
theorem lazy_le₃ [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p₁ p₂ p₃ : Prog Z V Bool)
    (h : ∀ g, fixed g p true ≤ fixed g p₁ true + fixed g p₂ true + fixed g p₃ true) :
    (lazy ν p (fun _ => none) true).toReal ≤ (lazy ν p₁ (fun _ => none) true).toReal +
      (lazy ν p₂ (fun _ => none) true).toReal + (lazy ν p₃ (fun _ => none) true).toReal := by
  have n (q : Prog Z V Bool) := PMF.apply_ne_top (lazy ν q fun _ => none) true
  rw [← ENNReal.toReal_add (n _) (n _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨n _, n _⟩) (n _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨n _, n _⟩, n _⟩) ?_
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, e] at h ⊢
  refine (MeasureTheory.lintegral_mono h).trans (le_of_eq ?_)
  rw [MeasureTheory.lintegral_add_right _ (measurable_fixed p₃ indB), MeasureTheory.lintegral_add_right _ (measurable_fixed p₂ indB)]
theorem game_on {I : Type} (Γ : Game I R α) :
    Γ = Game.on Γ.ν (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) fun a s => raise (Γ.last a s) := by
  cases Γ; simp only [Game.on, lower_raise]
end Rime.Estimates.Whole
