import Common.Hops.Proof.LawVal
import Common.Tools.Mean
import Common.Tools.Prog
import Graupel.Statement.Reductions.Commitments
open Common.Hop
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Common
open Common (Game)
open scoped ENNReal
variable {Q Z Z' α β γ σ τ Y : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

theorem avg_then (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
theorem avg_comm (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => F a b) = avg p' fun b => avg p fun a => F a b := mean_comm p p' F
theorem avg_mono (p : PMF α) {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) : avg p F ≤ avg p F' := avg_le_avg fun a _ => h a
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_same (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab V) {z z' : Z} (h : z' ≠ z) (v : V z) : put T z v z' = T z' := update_of_ne h ..
variable (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
def after (p : Prog Z V β) (T : Tab V) (F : β → Tab V → ℝ≥0∞) : ℝ≥0∞ := avg (lazyT ν p T) fun r => F r.1 r.2
def peek (o : Option Y) (μ : PMF Y) (old new : Y → ℝ≥0∞) : ℝ≥0∞ := o.elim (avg μ new) old
theorem peek_le {o o' : Option Y} (μ : PMF Y) {old new old' new' : Y → ℝ≥0∞} (e : o = o') (h : ∀ v, old v ≤ old' v)
    (h' : o = none → ∀ v, new v ≤ new' v) : peek o μ old new ≤ peek o' μ old' new' := by
  subst e
  cases o with
  | none => exact avg_mono _ (h' rfl)
  | some v => exact h v
variable {ν ν'}
theorem after_pure (b : β) (T : Tab V) (F) : after ν (pure b) T F = F b T := avg_pure ..
theorem pure_le {a : β} {a' : γ} {T : Tab V} {T' : Tab V'} {F F'} (h : F a T ≤ F' a' T') :
    after ν (pure a) T F ≤ after ν' (pure a') T' F' := by rwa [after_pure, after_pure]
theorem after_bind (p : Prog Z V β) (f : β → Prog Z V γ) (T : Tab V) (F) :
    after ν (p >>= f) T F = after ν p T fun b T => after ν (f b) T F := by rw [after, lazyT_bind, avg_then]; rfl
theorem after_map (p : Prog Z V β) (f : β → γ) (T : Tab V) (F) : after ν (f <$> p) T F = after ν p T fun b T => F (f b) T := by
  rw [after, lazyT_map, avg_map]; rfl
theorem after_sample (p : PMF β) (T : Tab V) (F) : after ν (sample p) T F = avg p fun b => F b T :=
  (avg_then ..).trans (congrArg _ (funext fun _ => avg_pure ..))
theorem after_call (z : Z) (T : Tab V) (F) : after ν (call z) T F = peek (T z) (ν z) (F · T) fun v => F v (put T z v) := by
  unfold after peek call
  cases h : T z with
  | some v => rw [lazyT_ask_some _ h]; exact avg_pure ..
  | none => rw [lazyT_ask_none _ h]; exact (avg_then ..).trans (congrArg _ (funext fun _ => avg_pure ..))
theorem after_draw (p : PMF γ) (k : γ → Prog Z V β) (T : Tab V) (F) :
    after ν (.draw p k) T F = avg p fun b => after ν (k b) T F := avg_then ..
theorem after_ret (b : β) (T : Tab V) (F) : after ν (.ret b) T F = F b T := avg_pure ..
theorem after_ask (z : Z) (k : V z → Prog Z V β) (T : Tab V) (F) : after ν (.ask z k) T F =
    peek (T z) (ν z) (fun v => after ν (k v) T F) fun v => after ν (k v) (put T z v) F :=
  (after_bind (call z) k T F).trans (after_call ..)
theorem after_le (p : Prog Z V β) (T : Tab V) {F c} (h : ∀ b T, F b T ≤ c) : after ν p T F ≤ c :=
  (avg_mono _ fun _ => h _ _).trans (avg_const _ _).le
theorem after_mono (p : Prog Z V β) (T : Tab V) {F F'} (h : ∀ b T, F b T ≤ F' b T) : after ν p T F ≤ after ν p T F' :=
  avg_mono _ fun _ => h _ _
variable (ν)
def wins (h : (x : Q) → σ → Prog Z V (R x × σ)) (fin : α → σ → Bool) (p : Prog Q R α) (s : σ) (T : Tab V) : ℝ≥0∞ :=
  lazy ν (p.serve h s >>= fun r => pure (fin r.1 r.2)) T true
variable {ν} {h : (x : Q) → σ → Prog Z V (R x × σ)} {fin : α → σ → Bool} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)}
  {fin' : α → τ → Bool}
theorem wins_ret (a : α) (s : σ) (T : Tab V) : wins ν h fin (.ret a) s T = indB (fin a s) := by
  show PMF.pure (fin a s) true = _
  cases fin a s <;> simp [indB]
theorem wins_draw (q : PMF β) (k : β → Prog Q R α) (s : σ) (T : Tab V) :
    wins ν h fin (.draw q k) s T = avg q fun b => wins ν h fin (k b) s T := bind_true ..
theorem wins_ask (x : Q) (k : R x → Prog Q R α) (s : σ) (T : Tab V) :
    wins ν h fin (.ask x k) s T = after ν (h x s) T fun r T => wins ν h fin (k r.1) r.2 T :=
  (congrArg (fun t => lazy ν t T true) (Law.bind_assoc (h x s) _ _)).trans
    ((congrArg (· true) (lazy_bind (h x s) _ T)).trans (bind_true ..))
theorem wins_ne_top (p : Prog Q R α) (s : σ) (T : Tab V) : wins ν h fin p s T ≠ ⊤ := PMF.apply_ne_top _ _
theorem wins_fill (p : Prog Q R α) (s : σ) {T : Tab V} {z : Z} (e : T z = none) :
    wins ν h fin p s T = avg (ν z) fun v => wins ν h fin p s (put T z v) :=
  (congrArg (· true) (fill _ e).symm).trans (bind_true ..)
theorem chance_wins (s : σ) (fin : α → σ → Bool) (B : Unit → Prog Q R α) :
    (Game.on ν (pure ((), s)) h fun a s => pure (fin a s)).chance B = (wins ν h fin (B ()) s fun _ => none).toReal :=
  chance_on ..
theorem wins_le (Rel : σ → Tab V → τ → Tab V' → Prop) (dead : σ → Prop)
    (stay : ∀ x s, dead s → Leaves (fun r => dead r.2) (h x s)) (lost : ∀ a s, dead s → fin a s = false)
    (last : ∀ a s T t T', Rel s T t T' → fin a s → fin' a t)
    (step : ∀ x s T t T' (F : R x × σ → Tab V → ℝ≥0∞) (F' : R x × τ → Tab V' → ℝ≥0∞), Rel s T t T' →
      (∀ r s T t T', Rel s T t T' → F (r, s) T ≤ F' (r, t) T') → (∀ r T, dead r.2 → F r T = 0) →
      (∀ r T' z, T' z = none → F' r T' = avg (ν' z) fun v => F' r (put T' z v)) → after ν (h x s) T F ≤ after ν' (h' x t) T' F')
    (p : Prog Q R α) : ∀ s T t T', Rel s T t T' → wins ν h fin p s T ≤ wins ν' h' fin' p t T' := by
  have zero (p : Prog Q R α) : ∀ s T, dead s → wins ν h fin p s T = 0 := by
    induction p with
    | ret a => exact fun s T d => by rw [wins_ret, lost a s d]; rfl
    | draw q k ih => exact fun s T d => by simp only [wins_draw, ih _ s T d, avg_const]
    | ask x k ih =>
      intro s T d
      rw [wins_ask]
      exact le_antisymm ((avg_le_avg fun r m => (ih _ _ _ (leaves_of_path (stay x s d) r m)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a =>
    intro s T t T' r
    rw [wins_ret, wins_ret]
    cases e : fin a s
    · exact zero_le
    · rw [last a s T t T' r e]
  | draw q k ih => exact fun s T t T' r => by rw [wins_draw, wins_draw]; exact avg_mono _ fun b => ih b s T t T' r
  | ask x k ih =>
    intro s T t T' r
    rw [wins_ask, wins_ask]
    exact step x s T t T' _ _ r (fun y => ih y) (fun y T d => zero _ _ T d) fun y T' z e => wins_fill _ _ e
end Graupel.Proof.Commit
