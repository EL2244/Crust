import Common.Tools.OracleTable
import Common.Channels.Proof.Joint
import Common.Channels.Statement
/-! # Two runs with one mean

Two programs run under two hosts are *tied* along a relation if every pair of tests that agree on related ends has one
mean. The tests on the right may be limited to a class (`Sides.Good`) that runs keep, such as the tests that do not change
when a key that is still undrawn is drawn at once. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Hybrids
open Classical Function Common Common.Channels
open scoped ENNReal
variable {Q Q' P Z X O α β α' β' γ σ σ' υ υ' ω τ : Type} {R : Q → Type} {R' : Q' → Type} {RP : P → Type} {V : Z → Type}
  {RX : X → Type} {RO : O → Type}

/-- Two hosts, and a class of tests of the right host's state that holds the constants and that runs keep. -/
structure Sides (Q : Type) (R : Q → Type) (υ : Type) (Q' : Type) (R' : Q' → Type) (υ' : Type) where
  left : (x : Q) → υ → PMF (R x × υ)
  right : (x : Q') → υ' → PMF (R' x × υ')
  Good : (υ' → ℝ≥0∞) → Prop
  const : ∀ c, Good fun _ => c
  run : ∀ {α : Type} (p : Prog Q' R' α) (φ : α × υ' → ℝ≥0∞), (∀ a, Good fun t => φ (a, t)) →
    Good fun t => mean (lawWith right p t) φ

/-- Tests that agree on ends related by `Rel` have one mean, where the right test is good. -/
def Sides.Tie (S : Sides Q R υ Q' R' υ') (Rel : α → υ → α' → υ' → Prop) (p : Prog Q R α) (u : υ) (p' : Prog Q' R' α')
    (u' : υ') : Prop :=
  ∀ (G : α × υ → ℝ≥0∞) (G' : α' × υ' → ℝ≥0∞), (∀ a, S.Good fun t => G' (a, t)) →
    (∀ a t a' t', Rel a t a' t' → G (a, t) = G' (a', t')) → mean (lawWith S.left p u) G = mean (lawWith S.right p' u') G'

namespace Sides.Tie
variable {S : Sides Q R υ Q' R' υ'} {Rel : α → υ → α' → υ' → Prop} {Rel₂ : β → υ → β' → υ' → Prop} {u : υ} {u' : υ'}
theorem pure {a : α} {a' : α'} (h : Rel a u a' u') : S.Tie Rel (Pure.pure a) u (Pure.pure a') u' := fun G G' _ e => by
  rw [mean_lawWith_pure, mean_lawWith_pure, e _ _ _ _ h]
theorem bind {p : Prog Q R α} {p' : Prog Q' R' α'} {f : α → Prog Q R β} {f' : α' → Prog Q' R' β'}
    (h : S.Tie Rel p u p' u') (k : ∀ a t a' t', Rel a t a' t' → S.Tie Rel₂ (f a) t (f' a') t') :
    S.Tie Rel₂ (p >>= f) u (p' >>= f') u' := fun G G' g e => by
  rw [mean_lawWith_seq, mean_lawWith_seq]
  exact h _ _ (fun a => S.run (f' a) G' g) fun a t a' t' r => k a t a' t' r G G' g e
theorem mono {Rel' : α → υ → α' → υ' → Prop} {p : Prog Q R α} {p' : Prog Q' R' α'} (h : S.Tie Rel p u p' u')
    (i : ∀ a t a' t', Rel a t a' t' → Rel' a t a' t') : S.Tie Rel' p u p' u' := fun G G' g e =>
  h G G' g fun a t a' t' r => e a t a' t' (i a t a' t' r)
theorem of_eq {p q : Prog Q R α} {p' q' : Prog Q' R' α'} (e : p = q) (e' : p' = q') (h : S.Tie Rel q u q' u') :
    S.Tie Rel p u p' u' := e ▸ e' ▸ h
theorem map {p : Prog Q R α} {p' : Prog Q' R' α'} {f : α → β} {f' : α' → β'} (h : S.Tie Rel p u p' u')
    (i : ∀ a t a' t', Rel a t a' t' → Rel₂ (f a) t (f' a') t') : S.Tie Rel₂ (f <$> p) u (f' <$> p') u' := fun G G' g e => by
  rw [mean_lawWith_map, mean_lawWith_map]
  exact h _ (fun r => G' (f' r.1, r.2)) (fun a => g (f' a)) fun a t a' t' r => e _ _ _ _ (i a t a' t' r)
theorem sample (l : PMF γ) {f : γ → Prog Q R β} {f' : γ → Prog Q' R' β'} (k : ∀ b, S.Tie Rel₂ (f b) u (f' b) u') :
    S.Tie Rel₂ (Common.sample l >>= f) u (Common.sample l >>= f') u' := fun G G' g e => by
  rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
  exact mean_congr _ fun b _ => k b G G' g e
theorem sample_right (l : PMF γ) {p : Prog Q R β} {f' : γ → Prog Q' R' β'} (k : ∀ b, S.Tie Rel₂ p u (f' b) u') :
    S.Tie Rel₂ p u (Common.sample l >>= f') u' := fun G G' g e => by
  rw [mean_lawWith_sample_seq, ← mean_const l (mean (lawWith S.left p u) G)]
  exact mean_congr _ fun b _ => k b G G' g e
/-- One program served by two hosts whose answers are tied along an invariant. -/
theorem serve {h : (x : P) → σ → Prog Q R (RP x × σ)} {h' : (x : P) → σ' → Prog Q' R' (RP x × σ')}
    {Inv : σ → υ → σ' → υ' → Prop}
    (step : ∀ x s t s' t', Inv s t s' t' → S.Tie (fun a t a' t' => a.1 = a'.1 ∧ Inv a.2 t a'.2 t') (h x s) t (h' x s') t')
    (q : Prog P RP α) {s : σ} {s' : σ'} (hs : Inv s u s' u') :
    S.Tie (fun a t a' t' => a.1 = a'.1 ∧ Inv a.2 t a'.2 t') (q.serve h s) u (q.serve h' s') u' := by
  induction q using Prog.induction_do generalizing s s' u u' with
  | hp a => exact pure ⟨rfl, hs⟩
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left]
    exact sample l fun b => ih b hs
  | hc x k ih =>
    simp only [serve_seq, serve_call]
    refine bind (step x s u s' u' hs) fun a t a' t' r => ?_
    obtain ⟨e, r⟩ := r
    rw [← e]; exact ih a.1 r
/-- The chances of a true result agree. -/
theorem wins_eq {q : Prog Q R (Prop × σ)} {q' : Prog Q' R' (Prop × σ')} {Rel : Prop × σ → υ → Prop × σ' → υ' → Prop}
    (h : S.Tie Rel q u q' u') (i : ∀ a t a' t', Rel a t a' t' → a.1 = a'.1) :
    wins S.left (Prod.fst <$> q) u = wins S.right (Prod.fst <$> q') u' := by
  unfold wins
  rw [mean_lawWith_map, mean_lawWith_map]
  exact h _ (fun r => ind r.1.1) (fun a => S.const (ind a.1)) fun a t a' t' r => by simp only [i a t a' t' r]
end Sides.Tie

theorem wins_serve (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R Prop) (s : σ)
    (t : τ) : wins g (Prod.fst <$> p.serve k s) t = wins (under g k) p (s, t) := by
  unfold wins
  rw [mean_lawWith_map, mean_lawWith_serve]
/-- **A draw moved to the start.** The host `h` draws a value of the law `μ` at one call (`trig`), and the hosts `h' z`
hold the value `z` from the start. If they answer alike before that call, and alike from it on for the values that `ok`
admits, then the chance under `h` is a mean over `z` of chances that equal those under `h' z` at these values. -/
theorem early_mix {C : Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : C → (x : Q) → σ → PMF (R x × σ)} (μ : PMF C)
    (ok : C → Prop) (Before : σ → Prop) (trig : Q → σ → Prop)
    (same : ∀ x s, Before s → ¬ trig x s → (∀ z, ok z → h' z x s = h x s) ∧ ∀ r ∈ (h x s).support, Before r.2)
    (fire : ∀ x s, Before s → trig x s → ∀ k : R x → Prog Q R Prop, ∃ f : C → ℝ≥0∞,
      mean (h x s) (fun r => wins h (k r.1) r.2) = mean μ f ∧ (∀ z, f z ≤ 1) ∧
        ∀ z, ok z → f z = mean (h' z x s) fun r => wins (h' z) (k r.1) r.2)
    (p : Prog Q R Prop) {s : σ} (hs : Before s) :
    ∃ f : C → ℝ≥0∞, wins h p s = mean μ f ∧ (∀ z, f z ≤ 1) ∧ ∀ z, ok z → f z = wins (h' z) p s := by
  induction p generalizing s with
  | ret a => exact ⟨fun _ => ind a, by rw [wins_ret, mean_const], fun _ => ind_le_one _, fun _ _ => (wins_ret ..).symm⟩
  | draw l k ih =>
    choose f h₁ h₂ h₃ using fun b => ih b hs
    refine ⟨fun z => mean l fun b => f b z, ?_, fun z => mean_le_one _ fun b => h₂ b z, fun z hz => ?_⟩
    · rw [wins_draw, mean_comm]; exact mean_congr _ fun b _ => h₁ b
    · rw [wins_draw]; exact mean_congr _ fun b _ => h₃ b z hz
  | ask x k ih =>
    by_cases t : trig x s
    · simpa only [wins_ask] using fire x s hs t k
    obtain ⟨e, b⟩ := same x s hs t
    have all (r : R x × σ) : ∃ f : C → ℝ≥0∞, (∀ z, f z ≤ 1) ∧ (Before r.2 → wins h (k r.1) r.2 = mean μ f ∧
        ∀ z, ok z → f z = wins (h' z) (k r.1) r.2) := by
      by_cases a : Before r.2
      · obtain ⟨f, h₁, h₂, h₃⟩ := ih r.1 a
        exact ⟨f, h₂, fun _ => ⟨h₁, h₃⟩⟩
      · exact ⟨fun _ => 0, fun _ => zero_le_one, fun c => absurd c a⟩
    choose f h₂ h₃ using all
    refine ⟨fun z => mean (h x s) fun r => f r z, ?_, fun z => mean_le_one _ fun r => h₂ r z, fun z hz => ?_⟩
    · rw [wins_ask, mean_comm]; exact mean_congr _ fun r hr => (h₃ r (b r hr)).1
    · rw [wins_ask, e z hz]; exact mean_congr _ fun r hr => (h₃ r (b r hr)).2 z hz
/-- Two means of values of at most 1 that agree off an event differ by at most its chance. -/
theorem abs_mean_sub_le_bad {C : Type} (μ : PMF C) {f g : C → ℝ≥0∞} {ok : C → Prop} (hf : ∀ z, f z ≤ 1) (hg : ∀ z, g z ≤ 1)
    (e : ∀ z, ok z → f z = g z) : |(mean μ f).toReal - (mean μ g).toReal| ≤ (mean μ fun z => ind (¬ ok z)).toReal := by
  have a := toReal_le_add (mean_ne_top μ hg) (mean_ind_ne_top μ _)
    (mean_le_add_bad μ (g := f) (g' := g) (B := fun z => ¬ ok z) hf fun z _ h => (e z (not_not.1 h)).le)
  have b := toReal_le_add (mean_ne_top μ hf) (mean_ind_ne_top μ _)
    (mean_le_add_bad μ (g := g) (g' := f) (B := fun z => ¬ ok z) hg fun z _ h => (e z (not_not.1 h)).ge)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ## Oracles beside outer calls -/

/-- A host of the oracles beside a host of the outer calls. -/
def both (o : (x : Z) → ω → PMF (V x × ω)) (g : (y : X) → τ → PMF (RX y × τ)) :
    (x : Z ⊕ X) → ω × τ → PMF (Two V RX x × (ω × τ))
  | .inl x, u => (o x u.1).map fun r => (r.1, r.2, u.2)
  | .inr y, u => (g y u.2).map fun r => (r.1, u.1, r.2)
/-- No outer calls. -/
def noCalls : (y : Empty) → Unit → PMF ((fun e : Empty => e.elim : Empty → Type) y × Unit) := fun y => y.elim

variable {X' τ' : Type} {RX' : X' → Type}
/-- Both sides with one host of the oracles, and every test good. -/
def plainSides (o : (x : Z) → ω → PMF (V x × ω)) (g : (y : X) → τ → PMF (RX y × τ)) (g' : (y : X') → τ' → PMF (RX' y × τ')) :
    Sides (Z ⊕ X) (Two V RX) (ω × τ) (Z ⊕ X') (Two V RX') (ω × τ') :=
  ⟨both o g, both o g', fun _ => True, fun _ => trivial, fun _ _ _ => trivial⟩

/-- The table `T'` is `T` with the value `v` at `x`. -/
def Puts {N Y : Type} (T : N → Option Y) (x : N) (v : Y) (T' : N → Option Y) : Prop :=
  T' x = some v ∧ (∀ z ≠ x, T' z = T z) ∧ ∀ y, T x = some y → v = y
theorem puts_new {N Y : Type} {T : N → Option Y} {x : N} (h : T x = none) (v : Y) : Puts T x v (update T x (some v)) :=
  ⟨update_self .., fun _ hz => update_of_ne hz .., fun _ b => nomatch h.symm.trans b⟩

section Keys
variable {H K N Y : Type} [Fintype K] [Nonempty K]
/-- `F` under a uniform key for each handle, drawn at its first use. -/
def keyed (F : K → N → Y) (y : H × N) (T : H → Option K) : PMF (Y × (H → Option K)) :=
  (peek T y.1).map fun r => (F r.1 y.2, r.2)
/-- The test does not change when the key of a handle is drawn at once. -/
def Early (φ : ω × (H → Option K) → ℝ≥0∞) : Prop := ∀ w T h, φ (w, T) = mean (peek T h) fun r => φ (w, r.2)
theorem peek_comm (T : H → Option K) {h h' : H} (ne : h ≠ h') (ψ : K → K → (H → Option K) → ℝ≥0∞) :
    mean (peek T h) (fun r => mean (peek r.2 h') fun r' => ψ r.1 r'.1 r'.2) =
      mean (peek T h') fun r' => mean (peek r'.2 h) fun r => ψ r.1 r'.1 r.2 := by
  cases e : T h with
  | some k =>
    simp only [peek_some e, mean_pure]
    refine mean_congr _ fun r hr => ?_
    rw [peek_some (show r.2 h = some k by rw [(mem_peek hr).1, update_of_ne ne, e]), mean_pure]
  | none =>
    cases e' : T h' with
    | some k' =>
      simp only [peek_some e', mean_pure]
      refine mean_congr _ fun r hr => ?_
      rw [peek_some (show r.2 h' = some k' by rw [(mem_peek hr).1, update_of_ne ne.symm, e']), mean_pure]
    | none =>
      rw [peek_none e, peek_none e', mean_map, mean_map]
      have a (k : K) : peek (update T h (some k)) h' = (unif K).map fun y => (y, update (update T h (some k)) h' (some y)) :=
        peek_none (by rw [update_of_ne ne.symm, e'])
      have b (k : K) : peek (update T h' (some k)) h = (unif K).map fun y => (y, update (update T h' (some k)) h (some y)) :=
        peek_none (by rw [update_of_ne ne, e])
      simp only [a, b, mean_map]
      rw [mean_comm]
      simp only [update_comm ne]
theorem early_run (o : (x : Z) → ω → PMF (V x × ω)) (F : K → N → Y) (p : Prog (Z ⊕ H × N) (Two V fun _ => Y) α)
    (φ : α × ω × (H → Option K) → ℝ≥0∞) (hφ : ∀ a, Early fun t => φ (a, t)) :
    Early fun t => mean (lawWith (both o (keyed F)) p t) φ := by
  induction p using Prog.induction_do with
  | hp a => intro w T h; simpa only [mean_lawWith_pure] using hφ a w T h
  | hs β l k ih =>
    intro w T h
    simp only [mean_lawWith_sample_seq]
    rw [mean_comm]; exact mean_congr _ fun b _ => ih b w T h
  | hc x k ih =>
    intro w T h
    simp only [mean_lawWith_call_seq]
    rcases x with x | y
    · simp only [both, mean_map]
      rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 r.2 T h
    · simp only [both, keyed, mean_map]
      by_cases e : y.1 = h
      · subst e
        refine mean_congr _ fun r hr => ?_
        rw [peek_some (show r.2 y.1 = some r.1 by rw [(mem_peek hr).1, update_self]), mean_pure]
      · rw [← peek_comm T e fun k' _ T => mean (lawWith (both o (keyed F)) (k (F k' y.2)) (w, T)) φ]
        exact mean_congr _ fun r _ => ih _ w r.2 h
/-- Both sides with one host of the oracles, the right one with keys drawn at their first use. -/
def keySides (o : (x : Z) → ω → PMF (V x × ω)) (g : (y : X) → τ → PMF (RX y × τ)) (F : K → N → Y) :
    Sides (Z ⊕ X) (Two V RX) (ω × τ) (Z ⊕ H × N) (Two V fun _ => Y) (ω × (H → Option K)) :=
  ⟨both o g, both o (keyed F), Early, fun c _ _ _ => (mean_const _ c).symm, fun p φ h => early_run o F p φ h⟩
/-- A value drawn on the left is the key of a handle that the right side has not drawn yet. -/
theorem tie_key {o : (x : Z) → ω → PMF (V x × ω)} {g : (y : X) → τ → PMF (RX y × τ)} {F : K → N → Y}
    {Rel : α → ω × τ → α' → ω × (H → Option K) → Prop} (l : PMF γ) (f : γ → K) (hf : l.map f = unif K) {a : γ → α} {a' : α'}
    {u : ω × τ} {w : ω} {T : H → Option K} (h : H) (e : T h = none)
    (k : ∀ b T', Puts T h (f b) T' → Rel (a b) u a' (w, T')) :
    (keySides o g F).Tie Rel (sample l >>= fun b => pure (a b)) u (pure a') (w, T) := fun Φ Φ' good r => by
  rw [mean_lawWith_sample_seq, mean_lawWith_pure]
  refine Eq.trans ?_ (good a' w T h).symm
  rw [peek_none e, mean_map, ← hf, mean_map]
  exact mean_congr _ fun b _ => (mean_lawWith_pure _ _ _ _).trans (r _ _ _ _ (k b _ (puts_new e _)))
end Keys

/-! ## Solvers that draw the oracles aside -/

theorem wins_aside (ν : (z : Z) → PMF (V z)) (g : (y : O ⊕ X) → τ → PMF (Two RO RX y × τ))
    (sw : (x : Z ⊕ X) → Prog ((O ⊕ X) ⊕ Z) (Two (Two RO RX) V) (Two V RX x))
    (h₁ : ∀ x, sw (.inl x) = call (R := Two (Two RO RX) V) (.inr x))
    (h₂ : ∀ y, sw (.inr y) = call (R := Two (Two RO RX) V) (.inl (.inr y))) (p : Prog (Z ⊕ X) (Two V RX) Prop) (t : τ) :
    wins g (aside ν (p.via sw)) t = wins (both (ro ν) fun y => g (.inr y)) p (fun _ => none, t) := by
  unfold wins
  rw [aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via]
  congr 2
  funext x u
  rcases x with x | y
  · rw [h₁, lawWith_call]
    simp only [under, keeps, both]
    cases e : u.1 x with
    | some v => rw [ro_some ν e]; simp only [lawWith_pure, PMF.pure_map]
    | none => rw [ro_none ν e]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [h₂, lawWith_call]
    simp only [under, keeps, both, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem wins_plain (ν : (z : Z) → PMF (V z)) (sw : (x : Z ⊕ Empty) → Prog Z V (Two V (fun e : Empty => e.elim) x))
    (h₁ : ∀ x, sw (.inl x) = call x) (p : Prog (Z ⊕ Empty) (Two V fun e : Empty => e.elim) Prop) :
    (Env.random ν).Pr (p.via sw) = (wins (both (ro ν) noCalls) p (fun _ => none, ())).toReal := by
  rw [Env.pr_eq_mean]
  congr 1
  refine (mean_pure _ _).trans ?_
  show mean (lawWith (ro ν) (p.via sw) fun _ => none) _ = _
  rw [lawWith_via, wins, ← lawWith_abs (fun T => (T, ())) (h := fun x t => lawWith (ro ν) (sw x) t) ?_, mean_map]
  · rfl
  rintro (x | e) T
  · rw [h₁, lawWith_call]; rfl
  · exact e.elim
/-- The host of a program that makes no calls. -/
def shut : (x : Empty) → Unit → PMF (Unit × Unit) := fun e => e.elim
theorem pr_closed (p : Prog Empty (fun _ => Unit) Prop) : Env.closed.Pr p = (wins shut p ()).toReal := by
  rw [Env.pr_eq_mean]
  congr 1
  refine (mean_pure _ _).trans ?_
  unfold wins
  congr 2
  funext e; exact e.elim
/-- A host of outer calls beside no other calls. -/
def onRight (g : (y : X) → τ → PMF (RX y × τ)) : (x : Empty ⊕ X) → τ → PMF (Two (fun _ => Unit) RX x × τ)
  | .inl e => e.elim
  | .inr y => g y
/-- A random function, drawn as it is read. -/
def tabled {N Y : Type} [Fintype Y] [Nonempty Y] (y : N) (T : N → Option Y) : PMF (Y × (N → Option Y)) := peek T y
/-- A solver against a function under many keys, on its real side. -/
theorem pr_underKeys {H K N Y : Type} [Fintype K] [Nonempty K] (F : K → N → Y)
    (D : Prog (Empty ⊕ H × N) (Two (fun _ => Unit) fun _ => Y) Prop) :
    Env.closed.Pr (Prod.fst <$> D.serve (underKeys F) fun _ => none) =
      (wins (onRight (RX := fun _ => Y) (keyed F)) D fun _ => none).toReal := by
  rw [pr_closed, wins, mean_lawWith_map, mean_lawWith_serve, wins,
    ← lawWith_abs (h' := onRight (RX := fun _ => Y) (keyed F)) Prod.fst (h := under shut (underKeys F)) ?_ D
      (fun _ => none, ()), mean_map]
  rintro (e | y) T
  · exact e.elim
  · simp only [under, underKeys, lawWith_map, lawWith_lookup, PMF.map_comp, keyed, onRight]; rfl
/-- A solver against a function under many keys, on its random side. -/
theorem pr_random {N Y : Type} [Fintype Y] [Nonempty Y] (D : Prog (Empty ⊕ N) (Two (fun _ => Unit) fun _ => Y) Prop) :
    Env.closed.Pr (aside (fun _ => unif Y) D) = (wins (onRight (RX := fun _ => Y) tabled) D fun _ => none).toReal := by
  rw [pr_closed, wins, aside, mean_lawWith_map, mean_lawWith_serve, wins,
    ← lawWith_abs (h' := onRight (RX := fun _ => Y) tabled) Prod.fst (h := under shut (keeps fun _ => unif Y)) ?_ D
      (fun _ => none, ()), mean_map]
  rintro (e | y) T
  · exact e.elim
  · simp only [under, keeps, onRight, tabled]
    cases e : T.1 y with
    | some v => rw [peek_some e]; simp only [lawWith_pure, PMF.pure_map]
    | none => rw [peek_none e]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl

end Nunatak.Engine.Keygen.Hybrids
