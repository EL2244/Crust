import Ml87.Common.Tools.Same
import Ml87.Common.Tools.Ratio
import Ml87.Common.Tools.OracleTable
-- A copy of `ShortLived.Proof.Defer` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Steps that compare two hosts along a run

Three general steps: two hosts whose answers agree along a relation give one run, up to a factor for each draw whose
distribution changes; values that a host draws once, each when its slot is filled, may be drawn at the start; and calls
of a random oracle whose answers nothing reads change no probability. -/
noncomputable section
namespace ShortLived.Steps
open Common Classical Function
open scoped ENNReal
variable {Q Q' α α' β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {n : ℕ}

/-! ## Leaves -/
theorem leaves_all {P : α → Prop} (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_seq {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_seq' {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) :
    Leaves P' (p >>= f) := leaves_seq (leaves_all (P := fun _ => True) p fun _ => trivial) fun a _ => hf a
theorem leaves_map {P' : β → Prop} (p : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Leaves P' (f <$> p) :=
  leaves_seq' p hf
theorem seq_congr {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β} (hp : Leaves P p) (e : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (hp r))
/-- Two hosts that agree on the states of an invariant serve a program alike. -/
theorem serve_congr {k k' : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop} (e : ∀ x s, Inv s → k x s = k' x s)
    (stay : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (k' x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    p.serve k s = p.serve k' s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, ih _ hs]
  | hc x f ih =>
    simp only [serve_seq, serve_call, e x s hs]
    exact seq_congr (stay x s hs) fun r hr => ih r.1 hr

/-! ## Answers that agree along a relation -/
/-- The two answers give one reply and related states: continuations that agree on such results have one distribution. -/
def Along (Rel : σ → τ → Prop) (q : Prog Q' R' (α × σ)) (q' : Prog Q' R' (α × τ)) : Prop :=
  ∀ (F : α × σ → Prog Q' R' Prop) (F' : α × τ → Prog Q' R' Prop),
    (∀ r s t, Rel s t → (F (r, s)).Same (F' (r, t))) → (q >>= F).Same (q' >>= F')
variable {Rel : σ → τ → Prop}
theorem Along.pure {a : α} {s : σ} {t : τ} (h : Rel s t) :
    Along Rel (pure (a, s) : Prog Q' R' (α × σ)) (pure (a, t)) := fun _ _ e => e a s t h
theorem Along.seq (p : Prog Q' R' β) {f : β → Prog Q' R' (α × σ)} {f' : β → Prog Q' R' (α × τ)}
    (h : ∀ b, Along Rel (f b) (f' b)) : Along Rel (p >>= f) (p >>= f') := fun F F' e => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; exact Prog.Same.right p fun b => h b F F' e
theorem Along.map (p : Prog Q' R' α) {s : σ} {t : τ} (h : Rel s t) : Along Rel ((·, s) <$> p) ((·, t) <$> p) :=
  Along.seq p fun _ => Along.pure h
theorem Along.of_same {q q₁ : Prog Q' R' (α × σ)} {q' q₁' : Prog Q' R' (α × τ)} (e : q.Same q₁) (e' : q₁'.Same q')
    (h : Along Rel q₁ q₁') : Along Rel q q' := fun F F' c => (e.left F).trans ((h F F' c).trans (e'.left F'))

/-- One coordinate of independent draws may be drawn first. -/
theorem same_each_update (μ : Fin n → PMF β) (i : Fin n) (G : (Fin n → β) → Prog Q R γ) :
    (sample (each n μ) >>= G).Same (sample (μ i) >>= fun b => sample (each n μ) >>= fun v => G (update v i b)) :=
  fun _ h s => ext_mean fun φ => by
    simp only [mean_lawWith_sample_seq]; exact mean_each_update μ i _
/-- **Drawing ahead.** The host `k v` reads the value `v i` only in the answer that fills slot `i`, where the host `k₀` draws
it. Then `k₀` serves a program as `k v` does for values `v` drawn at the start. -/
theorem ahead_same (μ : Fin n → PMF β) {k₀ : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {k : (Fin n → β) → (x : Q) → τ → Prog Q' R' (R x × τ)} {full : Fin n → τ → Prop}
    (step : ∀ x s t, Rel s t → (∃ f, (∀ v, k v x t = f) ∧ Along Rel (k₀ x s) f) ∨
      ∃ i, ∃ f : β → Prog Q' R' (R x × τ), (∀ v, k v x t = f (v i)) ∧ (∀ b, Leaves (fun r => full i r.2) (f b)) ∧
        Along Rel (k₀ x s) (sample (μ i) >>= f))
    (unread : ∀ i v b x t, full i t → k (update v i b) x t = k v x t)
    (stay : ∀ i v x t, full i t → Leaves (fun r => full i r.2) (k v x t))
    {fin : α × σ → Prog Q' R' Prop} {fin' : α × τ → Prog Q' R' Prop}
    (last : ∀ a s t, Rel s t → (fin (a, s)).Same (fin' (a, t))) (p : Prog Q R α) {s : σ} {t : τ} (h : Rel s t) :
    (p.serve k₀ s >>= fin).Same (sample (each n μ) >>= fun v => p.serve (k v) t >>= fin') := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact (last a s t h).trans (Prog.Same.sample_const _ _).symm
  | hs β' l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact (Prog.Same.right _ fun b => ih b h).trans (Prog.Same.sample_swap _ _ _)
  | hc x f ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    have next : ∀ r s t, Rel s t → (((f r).serve k₀ s >>= fin)).Same
        (sample (each n μ) >>= fun v => (f r).serve (k v) t >>= fin') := fun r s t h => ih r h
    rcases step x s t h with ⟨g, e, c⟩ | ⟨i, g, e, filled, c⟩
    · simp only [e]
      exact (c _ (fun r => sample (each n μ) >>= fun v => (f r.1).serve (k v) r.2 >>= fin') next).trans
        (Prog.Same.sample_comm _ g fun v r => (f r.1).serve (k v) r.2 >>= fin').symm
    · refine (c _ (fun r => sample (each n μ) >>= fun v => (f r.1).serve (k v) r.2 >>= fin') next).trans
        (Prog.Same.trans ?_ (same_each_update μ i _).symm)
      rw [LawfulMonad.bind_assoc]
      refine Prog.Same.right _ fun b => Prog.Same.trans
        (Prog.Same.sample_comm _ (g b) fun v r => (f r.1).serve (k v) r.2 >>= fin').symm
        (Prog.Same.right _ fun v => Prog.Same.of_eq ?_)
      rw [e, update_self]
      exact seq_congr (filled b) fun r hr => by rw [serve_congr (unread i v b) (stay i v) _ hr]
/-- Two hosts whose answers agree along a relation give one run. -/
theorem along_same {k₀ : (x : Q) → σ → Prog Q' R' (R x × σ)} {k : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (step : ∀ x s t, Rel s t → Along Rel (k₀ x s) (k x t)) {fin : α × σ → Prog Q' R' Prop} {fin' : α × τ → Prog Q' R' Prop}
    (last : ∀ a s t, Rel s t → (fin (a, s)).Same (fin' (a, t))) (p : Prog Q R α) {s : σ} {t : τ} (h : Rel s t) :
    (p.serve k₀ s >>= fin).Same (p.serve k t >>= fin') :=
  (ahead_same (n := 0) (β := Unit) (k := fun _ => k) (full := fun _ _ => True) (fun _ => PMF.pure ())
    (fun x s t h => .inl ⟨_, fun _ => rfl, step x s t h⟩) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => leaves_all _ fun _ => trivial) last p h).trans (Prog.Same.sample_const _ _)

/-! ## A factor for each draw -/
/-- The result of `p` is true at most `κ` times as often as that of `p'`, under every host and from every state. -/
def Below (κ : ℝ≥0∞) (p p' : Prog Q R Prop) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ),
    mean (lawWith h p s) (fun r => ind r.1) ≤ κ * mean (lawWith h p' s) fun r => ind r.1
variable {κ κ' : ℝ≥0∞}
theorem Below.of_eq {p p' : Prog Q R Prop} (e : p = p') (h : 1 ≤ κ) : Below κ p p' := fun _ _ _ => by
  subst e; exact le_mul_of_one_le_left' h
theorem Below.right (p : Prog Q R α) {f f' : α → Prog Q R Prop} (e : ∀ a, Below κ (f a) (f' a)) :
    Below κ (p >>= f) (p >>= f') := fun σ h s => by
  simp only [mean_lawWith_seq]; rw [← mean_mul]; exact mean_mono _ fun r _ => e r.1 σ h r.2
theorem Below.sample {l l' : PMF α} (c : RatioLe κ l l') {f f' : α → Prog Q R Prop} (e : ∀ a, Below κ' (f a) (f' a)) :
    Below (κ * κ') (sample l >>= f) (sample l' >>= f') := fun σ h s => by
  simp only [mean_lawWith_sample_seq]
  refine (c.mean_le _).trans ?_
  rw [mul_assoc, ← mean_mul l' κ']
  exact mul_le_mul_right (mean_mono _ fun a _ => e a σ h s) _
/-- Two hosts whose answers agree along a map of states, up to the factor `κ` for each unit of a budget that the state
holds. -/
theorem below_serve {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)} (j : σ → τ)
    (left : σ → ℕ)
    (step : ∀ x s (F : R x × σ → Prog Q' R' Prop) (F' : R x × τ → Prog Q' R' Prop),
      (∀ r s', Below (κ ^ left s') (F (r, s')) (F' (r, j s'))) → Below (κ ^ left s) (k x s >>= F) (k' x (j s) >>= F'))
    {fin : α × σ → Prog Q' R' Prop} {fin' : α × τ → Prog Q' R' Prop}
    (last : ∀ a s, Below (κ ^ left s) (fin (a, s)) (fin' (a, j s))) (p : Prog Q R α) (s : σ) :
    Below (κ ^ left s) (p.serve k s >>= fin) (p.serve k' (j s) >>= fin') := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact last a s
  | hs β' l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact Below.right _ fun b => ih b s
  | hc x f ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    exact step x s _ _ fun r s' => ih r s'

/-! ## The probability of a game on the hash -/
/-- The probability that the result is true, from the table `T` of the random oracle. -/
def oddsAt (p : P Prop) (T : Tab fun _ : Bytes => Out) : ℝ≥0∞ := mean (lawWith (ro fun _ => unif Out) p T) fun r => ind r.1
theorem pr_eq (p : P Prop) : Pr p = (oddsAt p fun _ => none).toReal := by
  rw [Pr, law_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem oddsAt_ne_top (p : P Prop) (T) : oddsAt p T ≠ ⊤ := mean_ind_ne_top _ _
theorem pr_of_same {p p' : P Prop} (e : p.Same p') : Pr p = Pr p' := by rw [pr_eq, pr_eq, oddsAt, oddsAt, e]
theorem pr_of_below {c : ℝ} (hc : 0 ≤ c) {p p' : P Prop} (e : Below (.ofReal c) p p') : Pr p ≤ c * Pr p' := by
  rw [pr_eq, pr_eq, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (oddsAt_ne_top _ _)) (e _ _ _)
theorem oddsAt_seq (q : P α) (f : α → P Prop) (T) :
    oddsAt (q >>= f) T = mean (lawWith (ro fun _ => unif Out) q T) fun r => oddsAt (f r.1) r.2 := mean_lawWith_seq ..
/-- Calls of random oracles whose answers nothing reads change no probability. -/
theorem mean_unread {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (q : Prog Z V α) (p : Prog Z V β) (φ : β → ℝ≥0∞)
    (T : Tab V) : mean (lawWith (ro ν) (q >>= fun _ => p) T) (fun r => φ r.1) = mean (lawWith (ro ν) p T) fun r => φ r.1 := by
  induction q using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs β' l f ih =>
    rw [LawfulMonad.bind_assoc, mean_lawWith_sample_seq]; exact (congrArg _ (funext fun b => ih b T)).trans (mean_const ..)
  | hc x f ih =>
    rw [LawfulMonad.bind_assoc, mean_lawWith_call_seq]
    refine (congrArg (mean _) (funext fun r : V x × Tab V => ih r.1 r.2)).trans ?_
    rcases h : T x with _ | v
    · rw [ro_none _ h, mean_map]; exact (ro_early ν x p T h (φ := fun r => φ r.1) fun _ _ _ => rfl).symm
    · rw [ro_some _ h, mean_pure]
/-- A random oracle keeps the answer that it gave, through any run. -/
theorem ro_holds {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} {r : V z × Tab V}
    (hr : r ∈ (ro ν z T).support) : r.2 z = some r.1 := by rw [(mem_ro ν hr).1, update_self]
theorem ro_keeps {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {T : Tab V} {z : Z} {o : V z}
    (h : T z = some o) : ∀ r ∈ (lawWith (ro ν) p T).support, r.2 z = some o :=
  lawWith_inv (Inv := fun T : Tab V => T z = some o) (fun x T h r hr => by
    obtain ⟨e, e'⟩ := mem_ro ν hr
    by_cases c : z = x
    · subst c; rw [e, update_self, e' o h]
    · rw [e, update_of_ne c, h]) p h
theorem oddsAt_of_same {p p' : P Prop} (e : p.Same p') (T) : oddsAt p T = oddsAt p' T := by rw [oddsAt, oddsAt, e]
theorem oddsAt_sample (l : PMF α) (f : α → P Prop) (T) : oddsAt (sample l >>= f) T = mean l fun a => oddsAt (f a) T :=
  mean_lawWith_sample_seq ..
theorem oddsAt_unread (q : P α) (p : P Prop) (T) : oddsAt (q >>= fun _ => p) T = oddsAt p T := mean_unread _ q p ind T
end ShortLived.Steps
