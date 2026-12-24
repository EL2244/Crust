import Glaze.Game.Quantum.Proof.Sessions.CutTracks
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.RelayComp
import Common.Tools.Law
/-! # Two programs with the same draws and calls -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common Function Classical
open Sessions.Cutting (Duty)
variable {Q Q₁ G α β γ δ σ σ₁ τ μ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {RG : G → Type}

/-- The programs draw and call alike, and their results meet P. -/
inductive Abreast (P : α → β → Prop) : Prog G RG α → Prog G RG β → Prop
  | ret {a b} : P a b → Abreast P (.ret a) (.ret b)
  | draw {ι : Type} (l : PMF ι) {k k'} : (∀ c ∈ l.support, Abreast P (k c) (k' c)) → Abreast P (.draw l k) (.draw l k')
  | ask (x : G) {k k'} : (∀ r, Abreast P (k r) (k' r)) → Abreast P (.ask x k) (.ask x k')
namespace Abreast
variable {P P' : α → β → Prop} {E : γ → δ → Prop} {p : Prog G RG α} {q : Prog G RG β}
theorem pure {a b} (h : P a b) : Abreast P (Pure.pure a : Prog G RG α) (Pure.pure b) := .ret h
theorem bind {f : α → Prog G RG γ} {g : β → Prog G RG δ} (h : Abreast P p q) (e : ∀ a b, P a b → Abreast E (f a) (g b)) : Abreast E (p >>= f) (q >>= g) := by
  induction h with
  | ret h => exact e _ _ h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem map {f : α → γ} {g : β → δ} (h : Abreast (fun a b => E (f a) (g b)) p q) : Abreast E (f <$> p) (g <$> q) := h.bind fun _ _ => .ret
theorem mono (h : Abreast P p q) (i : ∀ a b, P a b → P' a b) : Abreast P' p q := by
  rw [← bind_pure p, ← bind_pure q]; exact h.bind fun a b e => .ret (i a b e)
theorem map_left {f : α → γ} {E : γ → β → Prop} (h : Abreast (fun a b => E (f a) b) p q) : Abreast E (f <$> p) q := by
  rw [← id_map q]; exact h.map
theorem map_right {g : β → δ} {E : α → δ → Prop} (h : Abreast (fun a b => E a (g b)) p q) : Abreast E p (g <$> q) := by
  rw [← id_map p]; exact h.map
theorem same {P : α → α → Prop} (p : Prog G RG α) (h : ∀ a, P a a) : Abreast P p p := by
  induction p with
  | ret a => exact .ret (h a)
  | draw l k ih => exact .draw l fun c _ => ih c
  | ask x k ih => exact .ask x ih
theorem maps {f : α → γ} {g : α → δ} (p : Prog G RG α) (h : ∀ a, E (f a) (g a)) : Abreast E (f <$> p) (g <$> p) := map (same p h)
theorem of_eq {P : α → α → Prop} {p q : Prog G RG α} (e : p = q) (h : ∀ a, P a a) : Abreast P p q := e ▸ same p h
/-- One program under two hosts, for a caller that keeps a discipline. -/
theorem tracked {d : Duty R μ} {h : (x : Q) → σ → Prog G RG (R x × σ)} {h' : (x : Q) → τ → Prog G RG (R x × τ)} {Rel : μ → σ → τ → Prop}
    (step : ∀ x m s t, d.pre x m → Rel m s t → Abreast (fun r r' => r.1 = r'.1 ∧ d.fair x r.1 ∧ Rel (d.next x m) r.2 r'.2) (h x s) (h' x t))
    {p : Prog Q R α} {m T} (hp : d.Tracks p m T) {s t} (r : Rel m s t) : Abreast (fun r r' => r.1 = r'.1) (p.serve h s) (p.serve h' t) := by
  induction p generalizing m s t with
  | ret a => exact .ret rfl
  | draw l k ih => exact .draw l fun c hc => ih c (hp c hc) r
  | ask x k ih => exact (step x m s t hp.1 r).bind fun a b e => e.1 ▸ ih a.1 (hp.2 _ e.2.1) e.2.2
theorem serve {h : (x : Q) → σ → Prog G RG (R x × σ)} {h' : (x : Q) → τ → Prog G RG (R x × τ)} {Rel : σ → τ → Prop}
    (step : ∀ x s t, Rel s t → Abreast (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t)) (p : Prog Q R α) {s t} (r : Rel s t) :
    Abreast (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (p.serve h s) (p.serve h' t) := by
  induction p generalizing s t with
  | ret a => exact .ret ⟨rfl, r⟩
  | draw l k ih => exact .draw l fun c _ => ih c r
  | ask x k ih => exact (step x s t r).bind fun a b e => e.1 ▸ ih a.1 e.2
/-- One host against two, one below the other. -/
theorem nest {h : (x : Q) → σ → Prog G RG (R x × σ)} {h₁ : (x : Q) → σ₁ → Prog Q₁ R₁ (R x × σ₁)} {h₂ : (x : Q₁) → τ → Prog G RG (R₁ x × τ)}
    {Rel : σ → σ₁ → τ → Prop} (step : ∀ x s u t, Rel s u t → Abreast (fun r r' => r.1 = r'.1.1 ∧ Rel r.2 r'.1.2 r'.2) (h x s) ((h₁ x u).serve h₂ t))
    (p : Prog Q R α) {s u t} (r : Rel s u t) : Abreast (fun r r' => r.1 = r'.1.1 ∧ Rel r.2 r'.1.2 r'.2) (p.serve h s) ((p.serve h₁ u).serve h₂ t) := by
  induction p using Prog.induction_do generalizing s u t with
  | hp a => exact .ret ⟨rfl, r⟩
  | hs ι l k ih => exact .draw l fun c _ => ih c r
  | hc x k ih =>
    simp only [serve_seq, serve_call]
    exact (step x s u t r).bind fun a b e => e.1 ▸ ih a.1 e.2
theorem lazy {E : α → Prop} {E' : β → Prop} (h : Abreast (fun a b => E a ↔ E' b) p q) (ν : (x : G) → PMF (RG x)) (T : Tab RG) :
    mean (lazy ν p T) (fun a => ind (E a)) = mean (lazy ν q T) fun b => ind (E' b) := by
  induction h generalizing T with
  | ret h => simp only [Common.lazy, mean_pure, h]
  | draw l _ ih => simp only [Common.lazy, mean_bind]; exact mean_congr _ fun c hc => ih c hc T
  | ask x _ ih =>
    simp only [Common.lazy]
    cases T x with
    | some v => exact ih v T
    | none => simp only [mean_bind, ih]
theorem lazy_true {p q : Prog G RG Bool} (h : Abreast Eq p q) (ν : (x : G) → PMF (RG x)) (T : Tab RG) : Common.lazy ν p T true = Common.lazy ν q T true := by
  rw [← mean_ind_eq, ← mean_ind_eq]; exact lazy (h.mono fun _ _ e => by rw [e]) ν T
end Abreast
/-- A second family of oracles may be drawn by a host. -/
theorem lazy_keeps {Z : Type} {V : Z → Type} (ν : (x : G) → PMF (RG x)) (ν' : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) α) (T : Tab V) :
    lazy ν (Prod.fst <$> p.serve (keeps ν') T) (fun _ => none) = lazy (Common.laws ν ν') p fun | .inl _ => none | .inr z => T z := by
  refine (moved _ _ _ _ _ ν ν' p _ _).trans ?_
  congr 1 <;> funext c <;> cases c <;> rfl
theorem lazy_aside {Z : Type} {V : Z → Type} (ν : (x : G) → PMF (RG x)) (ν' : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) α) :
    lazy ν (aside ν' p) (fun _ => none) = lazy (Common.laws ν ν') p fun _ => none :=
  (lazy_keeps ..).trans (congrArg _ (funext fun c => by cases c <;> rfl))

end Glaze.Game.Quantum.Pool
