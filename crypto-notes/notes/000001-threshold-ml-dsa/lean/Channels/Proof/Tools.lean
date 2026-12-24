import Channels.Proof.Auth
/-! Three rules for runs under two hosts: a draw may be made early, twins agree until both are dead, and a random
function that is called once gives a fresh value. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

variable {Q Q' Q'' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

theorem ex_congr {P : α → Prop} {p : Closed α} (hp : Leaves P p) {f f' : α → ℝ≥0∞} (h : ∀ a, P a → f a = f' a) :
    ex p f = ex p f' :=
  le_antisymm (ex_le_of_leaves hp fun a x => (h a x).le) (ex_le_of_leaves hp fun a x => (h a x).ge)
theorem tsum_const (μ : PMF β) (c : ℝ≥0∞) : ∑' b, μ b * c = c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
theorem tsum_swap {γ : Type} (μ : PMF β) (ν : PMF γ) (f : β → γ → ℝ≥0∞) :
    ∑' b, μ b * ∑' c, ν c * f b c = ∑' c, ν c * ∑' b, μ b * f b c := by
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; ext c; congr 1; ext b; ring

section Early
variable {lazy : (x : Q) → σ → Prog Q' R' (R x × σ)} {eager : β → (x : Q) → σ → Prog Q' R' (R x × σ)} {Used : σ → Prop}
  (g : (x : Q') → τ → Closed (R' x × τ))
theorem used_eq (h1 : ∀ b x s, Used s → eager b x s = lazy x s) (h2 : ∀ x s, Used s → Leaves (fun r => Used r.2) (lazy x s))
    (b : β) (p : Prog Q R α) (s : σ) (hs : Used s) (t : τ) (ψ : (α × σ) × τ → ℝ≥0∞) :
    ex ((p.serve (eager b) s).serve g t) ψ = ex ((p.serve lazy s).serve g t) ψ := by
  induction p generalizing s t with
  | ret a => rfl
  | draw p k ih => simp only [serve_draw, ex_draw, ih _ s hs]
  | ask x k ih =>
    simp only [serve_ask, serve_bind, ex_bind, h1 b x s hs]
    exact ex_congr (leaves_serve_fst (h2 x s hs) g t) fun r hr => ih _ _ hr _
/-- A value that one step draws may be drawn before the run. -/
theorem early (μ : PMF β) (h1 : ∀ b x s, Used s → eager b x s = lazy x s)
    (h2 : ∀ x s, Used s → Leaves (fun r => Used r.2) (lazy x s))
    (h3 : ∀ x s, ¬ Used s → (∀ b, eager b x s = lazy x s) ∨
      (∀ t ψ, ex ((lazy x s).serve g t) ψ = ∑' b, μ b * ex ((eager b x s).serve g t) ψ) ∧
        ∀ b, Leaves (fun r => Used r.2) (eager b x s))
    (p : Prog Q R α) (s : σ) (t : τ) (ψ : (α × σ) × τ → ℝ≥0∞) :
    ex ((p.serve lazy s).serve g t) ψ = ∑' b, μ b * ex ((p.serve (eager b) s).serve g t) ψ := by
  induction p generalizing s t with
  | ret a => exact (tsum_const μ _).symm
  | draw p k ih => simp only [serve_draw, ex_draw, ih]; exact tsum_swap _ _ _
  | ask x k ih =>
    by_cases hs : Used s
    · simp only [used_eq g h1 h2 _ _ s hs, tsum_const]
    simp only [serve_ask, serve_bind, ex_bind]
    rcases h3 x s hs with e | ⟨e, u⟩
    · simp only [e, ih, ex_tsum]
    · rw [e]
      congr 1; ext b; congr 1
      exact ex_congr (leaves_serve_fst (u b) g t) fun r hr => (used_eq g h1 h2 b _ _ hr _ _).symm
end Early

/-- Two programs make the same draws and calls and give the same reply in related states, or both end dead. -/
inductive Twin (Rel : σ → σ → Prop) (Dead : σ → Prop) : Prog Q' R' (α × σ) → Prog Q' R' (α × σ) → Prop
  | ret (a : α) {s s' : σ} : Rel s s' → Twin Rel Dead (.ret (a, s)) (.ret (a, s'))
  | dead {p p'} : Leaves (fun r => Dead r.2) p → Leaves (fun r => Dead r.2) p' → Twin Rel Dead p p'
  | draw {γ : Type} (μ : PMF γ) {k k'} : (∀ c, Twin Rel Dead (k c) (k' c)) → Twin Rel Dead (.draw μ k) (.draw μ k')
  | ask (x : Q') {k k'} : (∀ r, Twin Rel Dead (k r) (k' r)) → Twin Rel Dead (.ask x k) (.ask x k')

section Twins
variable {Rel : σ → σ → Prop} {Dead : σ → Prop} (g : (x : Q') → τ → Closed (R' x × τ))
theorem Twin.ex {p p' : Prog Q' R' (α × σ)} (h : Twin Rel Dead p p') {φ φ' : (α × σ) × τ → ℝ≥0∞}
    (e : ∀ a s s' t, Rel s s' → φ ((a, s), t) = φ' ((a, s'), t)) (z : ∀ r, Dead r.1.2 → φ r = 0)
    (z' : ∀ r, Dead r.1.2 → φ' r = 0) (t : τ) : ex (p.serve g t) φ = ex (p'.serve g t) φ' := by
  induction h generalizing t with
  | ret a h => exact e _ _ _ _ h
  | dead h h' =>
    rw [ex_congr (leaves_serve_fst h g t) z, ex_congr (leaves_serve_fst h' g t) z', ex_const, ex_const]
  | draw μ _ ih => simp only [serve_draw, ex_draw, ih]
  | ask x _ ih => simp only [serve_ask, ex_bind, ih]
theorem dead_zero {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (keep : ∀ x s, Dead s → Leaves (fun r => Dead r.2) (h x s))
    {f : α × σ → Prop} (z : ∀ r, Dead r.2 → ¬ f r) (p : Prog Q R α) (s : σ) (hs : Dead s) (t : τ) :
    ex ((p.serve h s).serve g t) (fun r => Consensus.ind (f r.1)) = 0 := by
  rw [ex_congr (leaves_serve_fst (leaves_serve keep p s hs) g t) fun r hr => ind_false (z r.1 hr), ex_const]
/-- Twin hosts give one probability to an event that fails on dead states. -/
theorem twins {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (step : ∀ x s s', Rel s s' → Twin Rel Dead (h x s) (h' x s'))
    (keep : ∀ x s, Dead s → Leaves (fun r => Dead r.2) (h x s))
    (keep' : ∀ x s, Dead s → Leaves (fun r => Dead r.2) (h' x s)) {f : α × σ → Prop} (z : ∀ r, Dead r.2 → ¬ f r)
    (e : ∀ a s s', Rel s s' → (f (a, s) ↔ f (a, s'))) (p : Prog Q R α) (s s' : σ) (hs : Rel s s') (t : τ) :
    ex ((p.serve h s).serve g t) (fun r => Consensus.ind (f r.1)) =
      ex ((p.serve h' s').serve g t) fun r => Consensus.ind (f r.1) := by
  induction p generalizing s s' t with
  | ret a => exact congrArg Consensus.ind (propext (e a s s' hs))
  | draw p k ih => simp only [serve_draw, ex_draw, ih _ s s' hs]
  | ask x k ih =>
    simp only [serve_ask, serve_bind, ex_bind]
    exact (step x s s' hs).ex g (fun a s s' t r => ih a s s' r t) (fun r d => dead_zero g keep z _ _ d _)
      (fun r d => dead_zero g keep' z _ _ d _) t
end Twins

section Via
variable (H : (x : Q') → Prog Q'' R'' (R' x))
@[simp] theorem via_ret (a : α) : (Prog.ret a : Prog Q' R' α).via H = .ret a := rfl
@[simp] theorem via_draw (μ : PMF β) (k : β → Prog Q' R' α) : (Prog.draw μ k).via H = .draw μ fun b => (k b).via H := rfl
@[simp] theorem via_ask (x : Q') (k : R' x → Prog Q' R' α) : (Prog.ask x k).via H = (H x).bind fun r => (k r).via H := rfl
theorem via_bind (p : Prog Q' R' α) (f : α → Prog Q' R' β) : (p.bind f).via H = (p.via H).bind fun a => (f a).via H := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => simp [ih, bind_assoc']
theorem via_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) :
    (p.serve h s).via H = p.serve (fun x s => (h x s).via H) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => simp [ih, via_bind]
theorem serve_via (h : (x : Q'') → σ → Prog Q R (R'' x × σ)) (p : Prog Q' R' α) (s : σ) :
    (p.via H).serve h s = p.serve (fun x s => (H x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => simp [ih, serve_bind]
end Via
theorem via_closed (H : (x : Q') → Closed (R' x)) (p : Closed α) :
    (p.via (fun e => e.elim) : Prog Q' R' α).via H = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => exact x.elim

section Once
variable {X Y : Type} (ν : PMF Y)
/-- Each call of the function gets a fresh value. -/
def fresh : (c : Empty ⊕ X) → Closed (Two (fun _ => Unit) (fun _ => Y) c)
  | .inl e => e.elim
  | .inr _ => sample ν
theorem once_zero (p : Prog (Empty ⊕ X) (Two (fun _ => Unit) fun _ => Y) α) (hp : p.Calls Sum.isRight 0) (T) (φ : α → ℝ≥0∞) :
    ex (p.serve (Common.keeps fun _ => ν) T) (fun r => φ r.1) = ex (p.via (fresh ν)) φ := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [serve_draw, via_draw, ex_draw]; congr 1; ext b; rw [ih b (hp b)]
  | ask x k ih =>
    cases x with
    | inl e => exact e.elim
    | inr x => exact absurd hp.1 (by simp)
theorem once (p : Prog (Empty ⊕ X) (Two (fun _ => Unit) fun _ => Y) α) (hp : p.Calls Sum.isRight 1) (φ : α → ℝ≥0∞) :
    ex (aside (fun _ => ν) p) φ = ex (p.via (fresh ν)) φ := by
  rw [aside, map_eq, ex_bind]
  simp only [ex_ret]
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [serve_draw, via_draw, ex_draw]; congr 1; ext b; rw [ih b (hp b)]
  | ask x k ih =>
    cases x with
    | inl e => exact e.elim
    | inr x =>
      simp only [serve_ask, via_ask, Common.keeps, fresh, map_eq, sample_eq, draw_bind, ret_bind, ex_draw]
      congr 1; ext y; rw [once_zero ν _ (hp.2 y)]
end Once

theorem calls_mono {o : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h : p.Calls o a) (hab : a ≤ b) : p.Calls o b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hab _)⟩
theorem calls_bind {o : Q → Bool} {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a)
    (hl : Leaves P p) (hf : ∀ x, P x → (f x).Calls o b) : (p.bind f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact calls_mono (hf x hl) (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x) (hl x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r) (hl r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]

end Channels
