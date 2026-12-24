import Common.Channels.Proof.Until
import Common.Channels.Statement.Wire
/-! # Hosts that answer from one draw, and tables -/
noncomputable section
namespace Common.Channels
open Classical Function Suite
open scoped ENNReal
variable {Q σ τ : Type} {R : Q → Type}

/-- The chance that the program returns true beside the host. -/
def wins (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R Prop) (s : σ) : ℝ≥0∞ := mean (lawWith h p s) fun r => ind r.1
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
theorem wins_ret (a : Prop) (s : σ) : wins h (.ret a) s = ind a := mean_lawWith_ret ..
theorem wins_draw {β : Type} (p : PMF β) (k : β → Prog Q R Prop) (s : σ) : wins h (.draw p k) s = mean p fun b => wins h (k b) s :=
  mean_lawWith_draw ..
theorem wins_ask (x : Q) (k : R x → Prog Q R Prop) (s : σ) : wins h (.ask x k) s = mean (h x s) fun r => wins h (k r.1) r.2 :=
  mean_lawWith_ask ..
theorem wins_le_one (p : Prog Q R Prop) (s : σ) : wins h p s ≤ 1 := mean_ind_le_one _ _
/-- Two answers come from one draw, agree, and keep the relation. -/
def Joint {A : Type} (Inv : σ → τ → Prop) (p : PMF (A × σ)) (p' : PMF (A × τ)) : Prop :=
  ∀ (G : A × σ → ℝ≥0∞) (G' : A × τ → ℝ≥0∞), (∀ a s t, Inv s t → G (a, s) = G' (a, t)) → mean p G = mean p' G'
theorem Joint.pure {A : Type} {Inv : σ → τ → Prop} {a : A} {s t} (i : Inv s t) : Joint Inv (.pure (a, s)) (.pure (a, t)) :=
  fun _ _ e => by rw [mean_pure, mean_pure, e a s t i]
theorem Joint.map {A γ : Type} {Inv : σ → τ → Prop} (μ : PMF γ) {a : γ → A} {f : γ → σ} {g : γ → τ}
    (i : ∀ c ∈ μ.support, Inv (f c) (g c)) : Joint Inv (μ.map fun c => (a c, f c)) (μ.map fun c => (a c, g c)) :=
  fun _ _ e => by rw [mean_map, mean_map]; exact mean_congr μ fun c hc => e _ _ _ (i c hc)
theorem wins_eq {Inv : σ → τ → Prop} (step : ∀ x s t, Inv s t → Joint Inv (h x s) (h' x t)) (p : Prog Q R Prop) {s : σ} {t : τ}
    (hs : Inv s t) : wins h p s = wins h' p t := by
  induction p generalizing s t with
  | ret a => rw [wins_ret, wins_ret]
  | draw p k ih => rw [wins_draw, wins_draw]; exact mean_congr p fun b _ => ih b hs
  | ask x k ih => rw [wins_ask, wins_ask]; exact step x s t hs _ _ fun a _ _ i => ih a i

variable {X Y : Type} [Fintype Y] [Nonempty Y]
/-- The draw of `lookup`. -/
def peek (T : X → Option Y) (x : X) : PMF (Y × (X → Option Y)) := match T x with
  | some y => .pure (y, T)
  | none => (unif Y).map fun y => (y, update T x (some y))
theorem peek_some {T : X → Option Y} {x : X} {y : Y} (e : T x = some y) : peek T x = .pure (y, T) := by rw [peek, e]
theorem peek_none {T : X → Option Y} {x : X} (e : T x = none) : peek T x = (unif Y).map fun y => (y, update T x (some y)) := by
  rw [peek, e]
theorem lawWith_lookup (T : X → Option Y) (x : X) (s : σ) : lawWith h (lookup T x) s = (peek T x).map (·, s) := by
  unfold lookup peek
  cases T x with
  | some y => simp only [PMF.pure_map]; rfl
  | none => simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem mem_peek {T : X → Option Y} {x : X} {r} (hr : r ∈ (peek T x).support) :
    r.2 = update T x (some r.1) ∧ ∀ y, T x = some y → r.1 = y := by
  cases e : T x with
  | some y =>
    rw [peek_some e] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨by rw [← e, update_eq_self], fun _ c => Option.some.inj c⟩
  | none =>
    rw [peek_none e] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨rfl, nofun⟩
/-- Two tables with one entry at the points read give one value. -/
theorem Joint.peek {X' A : Type} {Inv : σ → τ → Prop} {T : X → Option Y} {T' : X' → Option Y} {x x'} (e : T x = T' x')
    (a : Y → A) {f : (X → Option Y) → σ} {g : (X' → Option Y) → τ}
    (i : ∀ y, (∀ z, T x = some z → y = z) → Inv (f (update T x (some y))) (g (update T' x' (some y)))) :
    Joint Inv ((peek T x).map fun r => (a r.1, f r.2)) ((peek T' x').map fun r => (a r.1, g r.2)) := by
  cases c : T x with
  | some y =>
    have := i y fun z hz => Option.some.inj (c.symm.trans hz)
    rw [← c, update_eq_self, e, update_eq_self] at this
    rw [peek_some c, peek_some (e ▸ c), PMF.pure_map, PMF.pure_map]; exact .pure this
  | none =>
    rw [peek_none c, peek_none (e ▸ c), PMF.map_comp, PMF.map_comp]
    exact .map _ fun y _ => i y fun z hz => nomatch c.symm.trans hz
end Common.Channels
