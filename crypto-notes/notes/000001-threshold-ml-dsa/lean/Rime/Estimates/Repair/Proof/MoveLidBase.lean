import Common.Hops.Proof.LawVal
import Common.Tools.Mean
import Rime.Estimates.Proof.KeyGeneration.EndTwin
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Lidded
open Classical Function Common
open Rime.Estimates.Keygen (Twin)
open scoped ENNReal
variable {I Q Q' I' α α' β β' γ Z Z₁ σ σ' τ W W' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₁ : Z₁ → Type}
theorem avg_add (p : PMF β) (F F' : β → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := mean_add p F F'
theorem avg_slack {p : PMF β} {F F' : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, F a ≤ F' a + c) : avg p F ≤ avg p F' + c :=
  (avg_le_avg h).trans (by rw [avg_add, avg_const])
theorem val_bind (K : (x : Q) → W → PMF (R x × W)) (F : β → W → ℝ≥0∞) (p : Prog Q R α) (f : α → Prog Q R β) (w : W) :
    val K F (p >>= f) w = val K (fun a u => val K F (f a) u) p w := by
  show val K F (p.bind f) w = _
  induction p generalizing w with
  | ret a => exact (val_ret K (fun a u => val K F (f a) u) a w).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b w)).trans (val_draw ..).symm)
  | ask x k ih => exact (val_ask ..).trans ((congrArg _ (funext fun r : R x × W => ih r.1 r.2)).trans (val_ask ..).symm)
theorem val_pure (K : (x : Q) → W → PMF (R x × W)) (F : α → W → ℝ≥0∞) (a : α) (w : W) : val K F (pure a) w = F a w := val_ret ..
theorem val_map (K : (x : Q) → W → PMF (R x × W)) (F : β → W → ℝ≥0∞) (p : Prog Q R α) (f : α → β) (w : W) :
    val K F (f <$> p) w = val K (fun a u => F (f a) u) p w :=
  (val_bind K F p _ w).trans (congrArg (val K · p w) (funext fun _ => funext fun _ => val_ret ..))
theorem val_call (K : (x : Q) → W → PMF (R x × W)) (x : Q) (F : R x → W → ℝ≥0∞) (w : W) :
    val K F (call x) w = avg (K x w) fun r => F r.1 r.2 := (val_ask ..).trans (congrArg _ (funext fun _ => val_ret ..))
theorem val_le {K : (x : Q) → W → PMF (R x × W)} {F : α → W → ℝ≥0∞} {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) {c : ℝ≥0∞}
    (h : ∀ a u, P a → F a u ≤ c) (w : W) : val K F p w ≤ c := by
  induction p generalizing w with
  | ret a => rw [val_ret]; exact h a w l
  | draw q k ih => rw [val_draw]; exact (avg_le_avg fun b _ => ih b (l b) w).trans (avg_const ..).le
  | ask x k ih => rw [val_ask]; exact (avg_le_avg fun r _ => ih r.1 (l r.1) r.2).trans (avg_const ..).le
theorem leaves_fixed {P : α → Prop} {p : Prog Z V α} (l : Leaves P p) (g : (z : Z) → V z) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b h; exact (PMF.mem_support_pure_iff ..).1 h ▸ l
  | draw q k ih => intro b h; obtain ⟨x, -, e⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih x (l x) b e
  | ask x k ih => exact ih _ (l _)
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact leaves_bind (p := r x) (leaves_true _) fun v _ => ih v (l v)

def mix (H : (x : Q') → τ → PMF (R' x × τ)) (ν : (z : Z) → PMF (V z)) :
    (y : Q' ⊕ Z) → τ × Tab V → PMF (Two R' V y × (τ × Tab V))
  | .inl x, w => (H x w.1).map fun r => (r.1, r.2, w.2)
  | .inr z, w => match w.2 z with
    | some v => .pure (v, w)
    | none => (ν z).map fun v => (v, w.1, update w.2 z (some v))
variable {H H' : (x : Q') → τ → PMF (R' x × τ)} {ν : (z : Z) → PMF (V z)}
theorem val_below (x : Q') (F : R' x → τ × Tab V → ℝ≥0∞) (t : τ) (U : Tab V) :
    val (mix H ν) F (call (Sum.inl x)) (t, U) = avg (H x t) fun r => F r.1 (r.2, U) := (val_call ..).trans (avg_map ..)
theorem val_old {z : Z} {v : V z} {U : Tab V} (h : U z = some v) (F : V z → τ × Tab V → ℝ≥0∞) (t : τ) :
    val (mix H ν) F (call (Sum.inr z)) (t, U) = F v (t, U) := by
  refine (val_call ..).trans ?_
  simp only [mix, h]; exact avg_pure ..
theorem val_new {z : Z} {U : Tab V} (h : U z = none) (F : V z → τ × Tab V → ℝ≥0∞) (t : τ) :
    val (mix H ν) F (call (Sum.inr z)) (t, U) = avg (ν z) fun v => F v (t, update U z (some v)) := by
  refine (val_call ..).trans ?_
  simp only [mix, h]; exact avg_map ..
theorem val_keeps (F : α → τ → ℝ≥0∞) (p : Prog (Q' ⊕ Z) (Two R' V) α) (t : τ) (U : Tab V) :
    val H F (Prod.fst <$> p.serve (keeps ν) U) t = val (mix H ν) (fun a w => F a w.1) p (t, U) := by
  rw [val_map]
  induction p generalizing t U with
  | ret a => exact (val_ret ..).trans (val_ret (mix H ν) (fun a w => F a w.1) a (t, U)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b t U)).trans (val_draw ..).symm)
  | ask y k ih =>
    refine (val_bind H _ (keeps ν y U) _ t).trans (Eq.trans ?_ (val_bind (mix H ν) _ (call y) k (t, U)).symm)
    simp only [ih]
    rcases y with x | z
    · rw [val_below]; exact (val_map ..).trans (val_call ..)
    · rcases h : U z with _ | v
      · rw [val_new h]; simp only [keeps, h]
        exact (val_map ..).trans ((val_draw ..).trans (congrArg _ (funext fun _ => val_ret ..)))
      · rw [val_old h]; simp only [keeps, h]; exact val_ret ..

def Calm (bx : Z → Bool) (U U' X X' : Tab V) : Prop :=
  (∀ z, bx z = false → X z = X' z) ∧ ∀ z, bx z → X z = U z ∧ X' z = U' z
theorem twin_le {c : Q' ⊕ Z → Bool} {t : τ} (quiet : ∀ x, c (.inl x) = false → ∃ r, H x t = .pure (r, t) ∧ H' x t = .pure (r, t))
    {Rl : α → β → Prop} {p : Prog (Q' ⊕ Z) (Two R' V) α} {p' : Prog (Q' ⊕ Z) (Two R' V) β} (h : Twin c Rl p p')
    {U U' : Tab V} (same : ∀ z, c (.inr z) = false → U z = U' z) {F : α → τ × Tab V → ℝ≥0∞} {F' : β → τ × Tab V → ℝ≥0∞} {d : ℝ≥0∞}
    (le : ∀ a b X X', Rl a b → Calm (fun z => c (.inr z)) U U' X X' → F a (t, X) ≤ F' b (t, X') + d) :
    val (mix H ν) F p (t, U) ≤ val (mix H' ν) F' p' (t, U') + d := by
  induction h generalizing U U' with
  | ret r => rw [val_ret, val_ret]; exact le _ _ U U' r ⟨same, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw q _ ih => rw [val_draw, val_draw]; exact avg_slack fun b hb => ih b hb same le
  | @ask y k k' m _ ih =>
    refine (val_bind (mix H ν) F (call y) k (t, U)).le.trans (le_trans ?_ (add_le_add (val_bind (mix H' ν) F' (call y) k' (t, U')).ge le_rfl))
    rcases y with x | z
    · obtain ⟨r, e, e'⟩ := quiet x m
      rw [val_below, val_below, e, e', avg_pure, avg_pure]; exact ih r same le
    · have e := same z m
      rcases h : U z with _ | v
      · rw [val_new h, val_new (e ▸ h)]
        refine avg_slack fun v _ => ih v (fun y hy => ?_) fun a b X X' r j => le a b X X' r ⟨j.1, fun y hy => ?_⟩
        · by_cases n : y = z
          · subst n; simp only [update_self]
          · simp only [update_of_ne n, same y hy]
        · have n : y ≠ z := by rintro rfl; simp [m] at hy
          simpa only [update_of_ne n] using j.2 y hy
      · rw [val_old h, val_old (e ▸ h)]; exact ih v same le

theorem serve_le {K : (x : Q') → W → PMF (R' x × W)} {K' : (x : Q') → W' → PMF (R' x × W')}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → σ' → Prog Q' R' (R x × σ')}
    {fin : α × σ → W → ℝ≥0∞} {fin' : α × σ' → W' → ℝ≥0∞} (Rel : σ → W → σ' → W' → Prop) (Dead : σ → Prop) (Ψ : σ' → ℝ≥0∞)
    (one : ∀ r w, fin r w ≤ 1) (lost : ∀ r w, Dead r.2 → fin r w = 0) (stay : ∀ x s, Dead s → Leaves (fun r => Dead r.2) (h x s))
    (last : ∀ a s w s' w', Rel s w s' w' → fin (a, s) w ≤ fin' (a, s') w' + Ψ s')
    (step : ∀ x s w s' w' (F : R x × σ → W → ℝ≥0∞) (F' : R x × σ' → W' → ℝ≥0∞), Rel s w s' w' → (∀ r u, F r u ≤ 1) →
      (∀ r u, Dead r.2 → F r u = 0) → (∀ r s₁ u s₁' u', Rel s₁ u s₁' u' → F (r, s₁) u ≤ F' (r, s₁') u' + Ψ s₁') →
      val K F (h x s) w ≤ val K' F' (h' x s') w' + Ψ s')
    (A : Prog Q R α) : ∀ s w s' w', Rel s w s' w' → val K fin (A.serve h s) w ≤ val K' fin' (A.serve h' s') w' + Ψ s' := by
  have zero (A : Prog Q R α) : ∀ s, Dead s → Leaves (fun r => Dead r.2) (A.serve h s) := by
    induction A with
    | ret a => exact fun _ d => d
    | draw q k ih => exact fun s d b => ih b s d
    | ask x k ih => exact fun s d => leaves_bind (stay x s d) fun r e => ih r.1 r.2 e
  induction A with
  | ret a => intro s w s' w' r; exact (val_ret ..).le.trans ((last a s w s' w' r).trans (add_le_add (val_ret K' fin' (a, s') w').ge le_rfl))
  | draw q k ih =>
    intro s w s' w' r
    exact (val_draw ..).le.trans ((avg_slack fun b _ => ih b s w s' w' r).trans (add_le_add (val_draw ..).ge le_rfl))
  | ask x k ih =>
    intro s w s' w' r
    refine (val_bind K fin (h x s) _ w).le.trans (le_trans ?_ (add_le_add (val_bind K' fin' (h' x s') _ w').ge le_rfl))
    exact step x s w s' w' _ _ r (fun _ _ => val_le (leaves_true _) (fun a u _ => one a u) _)
      (fun y u d => le_antisymm (val_le (zero _ _ d) (fun a u e => (lost a u e).le) _) zero_le) fun y s₁ u s₁' u' e => ih y s₁ u s₁' u' e

theorem on_slack [∀ z, Countable (V₁ z)] (μ : (z : Z₁) → PMF (V₁ z)) {f : Prog Z₁ V₁ (I × τ)} {h h' : (x : Q) → τ → Prog Z₁ V₁ (R x × τ)}
    {l : α → τ → Prog Z₁ V₁ Bool} {B B' : I → Prog Q R α} {d : ℝ≥0∞} (hd : d ≠ ⊤) {P : I × τ → Prop} (hf : Leaves P f)
    (le : ∀ g y, P y → val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (B y.1) y.2 ≤
      val (fun x s => fixed g (h' x s)) (fun a s => fixed g (l a s) true) (B' y.1) y.2 + d) :
    (Game.on μ f h l).chance B ≤ (Game.on μ f h' l).chance B' + d.toReal := by
  rw [chance_on, chance_on, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) hd]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, hd⟩) ?_
  have := lazy_le μ (play f h l B) (play f h' l B') (pure false) 1 d fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul]
    exact (avg_slack fun y hy => le g y (leaves_fixed hf g y hy)).trans (add_le_add le_self_add le_rfl)
  simpa [lazy_pure] using this
end Rime.Estimates.Repair.Moves.Lidded
