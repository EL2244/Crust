import Ml87.Glaze.Game.Statement.EngineParts
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `Glaze.Game.Proof.Parts.Frugal` at the constants of ML-DSA-87.
/-! # Hosts that answer a call by one draw or one call -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Function
variable {I I' Q Q' Q'' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {b b' : ℕ}
  {o : Q → Bool} {o' : Q' → Bool} {o'' : Q'' → Bool}

theorem Light.raise {μ : PMF β} (h : Light b μ) (l : b ≤ b') : Light b' μ := by
  cases h with
  | few h => exact .few (h.trans (pow_le_pow_right₀ one_le_two l))
  | pair a r h => exact .pair a r h

namespace Brief
theorem done (a : α) : Brief b o (pure a : Prog Q R α) := trivial
theorem draws {μ : PMF α} (h : Light b μ) : Brief b o (sample μ : Prog Q R α) := ⟨h, fun v => ⟨v, rfl⟩⟩
theorem asks {x : Q} (h : o x) : Brief b o (call x : Prog Q R (R x)) := ⟨h, fun v => ⟨v, rfl⟩⟩
theorem map {p : Prog Q R α} (h : Brief b o p) (f : α → β) : Brief b o (f <$> p) := by
  cases p with
  | ret a => trivial
  | draw μ k => exact ⟨h.1, fun v => let ⟨a, e⟩ := h.2 v; ⟨f a, congrArg (f <$> ·) e⟩⟩
  | ask x k => exact ⟨h.1, fun v => let ⟨a, e⟩ := h.2 v; ⟨f a, congrArg (f <$> ·) e⟩⟩
theorem serve {p : Prog Q R α} (hp : Brief b o p) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, o x → Brief b o' (h x s)) (s : σ) :
    Brief b o' (p.serve h s) := by
  cases p with
  | ret a => trivial
  | draw μ k => exact ⟨hp.1, fun v => let ⟨a, e⟩ := hp.2 v; ⟨(a, s), congrArg (Prog.serve h · s) e⟩⟩
  | ask x k =>
    choose a e using hp.2
    have : (Prog.ask x k).serve h s = (fun r => (a r.1, r.2)) <$> h x s :=
      congrArg (h x s).bind (funext fun r => congrArg (Prog.serve h · r.2) (e r.1))
    exact this ▸ (hh x s hp.1).map _
theorem via {p : Prog Q R α} (hp : Brief b o p) {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, o x → Brief b o' (h x)) :
    Brief b o' (p.via h) := by
  cases p with
  | ret a => trivial
  | draw μ k => exact ⟨hp.1, fun v => let ⟨a, e⟩ := hp.2 v; ⟨a, congrArg (Prog.via h) e⟩⟩
  | ask x k =>
    choose a e using hp.2
    have : (Prog.ask x k).via h = a <$> h x := congrArg (h x).bind (funext fun r => congrArg (Prog.via h) (e r))
    exact this ▸ (hh x hp.1).map _
theorem mono {o₁ : Q → Bool} {p : Prog Q R α} (h : Brief b o p) (l : b ≤ b') (m : ∀ x, o x → o₁ x) : Brief b' o₁ p := by
  cases p with
  | ret a => trivial
  | draw μ k => exact ⟨h.1.raise l, h.2⟩
  | ask x k => exact ⟨m x h.1, h.2⟩
/-- A cell of a table. -/
theorem cell {μ : PMF α} (h : Light b μ) (t : Option α) (f g : α → β) :
    Brief b o (t.elim (f <$> sample μ) fun v => pure (g v) : Prog Q R β) := by
  cases t
  exacts [(draws h).map f, trivial]
end Brief

namespace Frugal
variable {F : (I → Prog Q R α) → Prog Q' R' β}
theorem self (i : I) : Frugal b o o fun A : I → Prog Q R α => A i :=
  ⟨Unit, pure (i, ()), fun x s => (·, s) <$> call x, fun r => pure r.1, fun A => by
    rw [pure_bind, serve_still (fun x => call x), via_self, bind_map_left, bind_pure], fun _ _ h => (Brief.asks h).map _⟩
theorem serve (hF : Frugal b o o' F) {h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)} (hh : ∀ x s, o' x → Brief b o'' (h x s)) (t : σ) :
    Frugal b o o'' fun A => (F A).serve h t := by
  obtain ⟨τ, first, host, last, e, k⟩ := hF
  refine ⟨τ × σ, (fun r => (r.1.1, r.1.2, r.2)) <$> first.serve h t, fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (host x u.1).serve h u.2,
    fun r => (last (r.1, r.2.1)).serve h r.2.2, fun A => ?_, fun x u m => ((k x u.1 m).serve hh u.2).map _⟩
  simp only [e, serve_seq, serve_serve_pair, bind_map_left]
theorem via (hF : Frugal b o o' F) {h : (x : Q') → Prog Q'' R'' (R' x)} (hh : ∀ x, o' x → Brief b o'' (h x)) :
    Frugal b o o'' fun A => (F A).via h := by
  obtain ⟨τ, first, host, last, e, k⟩ := hF
  refine ⟨τ, first.via h, fun x u => (host x u).via h, fun r => (last r).via h, fun A => ?_, fun x u m => (k x u m).via hh⟩
  simp only [e, via_bind, via_serve]
theorem bind (hF : Frugal b o o' F) (f : β → Prog Q' R' γ) : Frugal b o o' fun A => F A >>= f := by
  obtain ⟨τ, first, host, last, e, k⟩ := hF
  exact ⟨τ, first, host, fun r => last r >>= f, fun A => by simp only [e, bind_assoc], k⟩
theorem map (hF : Frugal b o o' F) (f : β → γ) : Frugal b o o' fun A => f <$> F A := hF.bind fun a => pure (f a)
theorem after (p : Prog Q' R' γ) {F : γ → (I → Prog Q R α) → Prog Q' R' β} (hF : ∀ c, Frugal b o o' (F c)) :
    Frugal b o o' fun A => p >>= fun c => F c A := by
  choose τ first host last e k using hF
  refine ⟨(c : γ) × τ c, p >>= fun c => (fun y => (y.1, ⟨c, y.2⟩)) <$> first c, fun x u => (fun r => (r.1, ⟨u.1, r.2⟩)) <$> host u.1 x u.2,
    fun r => last r.2.1 (r.1, r.2.2), fun A => ?_, fun x u m => (k u.1 x u.2 m).map _⟩
  rw [bind_assoc]
  refine congrArg _ (funext fun c => ?_)
  rw [e, bind_map_left]
  refine congrArg _ (funext fun y => ?_)
  rw [← serve_abs (Sigma.mk c) (h := host c) (fun _ _ => rfl), bind_map_left]
theorem comp {G : (I' → Prog Q' R' β) → Prog Q'' R'' γ} (hG : Frugal b o' o'' G) {F : I' → (I → Prog Q R α) → Prog Q' R' β}
    (hF : ∀ i, Frugal b o o' (F i)) : Frugal b o o'' fun A => G fun i => F i A := by
  obtain ⟨τ, first, host, last, e, k⟩ := hG
  simp only [e]
  exact after first fun y => ((hF y.1).serve k y.2).bind last
theorem mono {o₁ : Q → Bool} {o₁' : Q' → Bool} (hF : Frugal b o o' F) (l : b ≤ b') (m : ∀ x, o₁ x → o x) (m' : ∀ x, o' x → o₁' x) :
    Frugal b' o₁ o₁' F :=
  let ⟨τ, first, host, last, e, k⟩ := hF
  ⟨τ, first, host, last, e, fun x s h => (k x s (m x h)).mono l m'⟩
theorem aside {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {oz : Z → Bool} {F : (I → Prog Q R α) → Prog (Q' ⊕ Z) (Two R' V) β}
    (hF : Frugal b o (Sum.elim o' oz) F) (hν : ∀ z, oz z → Light b (ν z)) : Frugal b o o' fun A => Common.aside ν (F A) := by
  refine (hF.serve (fun x T m => ?_) _).map _
  rcases x with x | z
  · exact (Brief.asks (o := o') (x := x) m).map _
  · simp only [keeps]
    split
    exacts [trivial, (Brief.draws (hν z m)).map _]
theorem layer (Λ : Layer I R α I' R' β) {oz : Λ.Z → Bool} (hh : ∀ x s, o x → Brief b (Sum.elim o' oz) (Λ.host x s))
    (hν : ∀ z, oz z → Light b (Λ.ν z)) (i : I') : Frugal b o o' fun A => Λ.run A i :=
  aside ⟨Λ.σ, Λ.first i, Λ.host, fun r => Λ.last r.1 r.2, fun _ => rfl, hh⟩ hν
end Frugal

end Glaze.Game.OnParts
