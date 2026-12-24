import Gyre.Party.Many.Proof.LinksWorth
import Gyre.Keyed.Proof.Walk
/-! # Two runs on two uniform tables, whose cells are matched as they are read -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Function
open Gyre.Keyed (Path)
open scoped ENNReal
variable {X Y V Q α β γ δ σ τ : Type} {R : Q → Type} [Fintype X] [Fintype Y] [Fintype V] [Nonempty V]

/-- The mean over the tables that agree with the cells of `T`. -/
def beyond (T : X → Option V) (f : (X → V) → ℝ≥0∞) : ℝ≥0∞ := mean (unif (X → V)) fun F => f fun x => (T x).getD (F x)
def Agrees (T : X → Option V) (c : X → V) : Prop := ∀ x v, T x = some v → c x = v
/-- One more cell. -/
def put {X V : Type} (T : X → Option V) (x : X) (v : V) : X → Option V := update T x (some v)
theorem put_self {X V : Type} (T : X → Option V) (x v) : put T x v x = some v := update_self ..
theorem put_ne {X V : Type} {T : X → Option V} {x x' v} (h : x' ≠ x) : put T x v x' = T x' := update_of_ne h ..
theorem put_kept {X V : Type} {T : X → Option V} {x x' : X} (v : V) (h : (T x').isSome) : (put T x v x').isSome := by
  by_cases c : x' = x
  · rw [c, put_self]; rfl
  · rwa [put_ne c]
variable {T T' : X → Option V} {U U' : Y → Option V}
theorem beyond_mono {f g : (X → V) → ℝ≥0∞} (h : ∀ c, Agrees T c → f c ≤ g c) : beyond T f ≤ beyond T g :=
  mean_mono _ fun _ _ => h _ fun x v e => by simp [e]
theorem beyond_congr {f g : (X → V) → ℝ≥0∞} (h : ∀ c, Agrees T c → f c = g c) : beyond T f = beyond T g :=
  le_antisymm (beyond_mono fun c a => (h c a).le) (beyond_mono fun c a => (h c a).ge)
theorem beyond_const (r : ℝ≥0∞) : beyond T (fun _ => r) = r := mean_const _ _
theorem beyond_mean (l : PMF α) (g : (X → V) → α → ℝ≥0∞) : beyond T (fun c => mean l (g c)) = mean l fun a => beyond T (g · a) := mean_comm ..
theorem beyond_fresh {x : X} (e : T x = none) (f : (X → V) → ℝ≥0∞) : beyond T f = mean (unif V) fun v => beyond (put T x v) f := by
  let q : V × (X → V) ≃ V × (X → V) := Involutive.toPerm (fun y => (y.2 x, update y.2 x y.1)) fun y => by simp
  have := mean_unif_equiv q fun y => f fun z => (T z).getD (y.2 z)
  simp only [mean_unif_prod, mean_const] at this
  refine this.symm.trans (congrArg _ (funext fun v => congrArg _ (funext fun F => congrArg f (funext fun z => ?_))))
  show (T z).getD (update F x v z) = _
  by_cases h : z = x
  · subst h; simp [e, put_self]
  · simp [update_of_ne h, put_ne h]

/-- Each value of the first run lies below a value of the second that dominates it along `Rel`, which also tells the cells read so far. -/
def Sim (T : X → Option V) (U : Y → Option V) (A : (X → V) → PMF α) (B : (Y → V) → PMF β)
    (Rel : (X → Option V) → (Y → Option V) → α → β → Prop) : Prop :=
  ∀ (Φ : (X → V) → α → ℝ≥0∞) (Ψ : (Y → V) → β → ℝ≥0∞), (∀ T' U' a b, Rel T' U' a b → beyond T' (Φ · a) ≤ beyond U' (Ψ · b)) →
    beyond T (fun c => mean (A c) (Φ c)) ≤ beyond U fun k => mean (B k) (Ψ k)
namespace Sim
variable {A A' : (X → V) → PMF α} {B B' : (Y → V) → PMF β} {Rel Rel' : (X → Option V) → (Y → Option V) → α → β → Prop}
theorem mono (h : Sim T U A B Rel) (i : ∀ T' U' a b, Rel T' U' a b → Rel' T' U' a b) : Sim T U A B Rel' :=
  fun Φ Ψ k => h Φ Ψ fun T' U' a b r => k T' U' a b (i T' U' a b r)
theorem congr (h : Sim T U A' B' Rel) (eA : ∀ c, Agrees T c → A c = A' c) (eB : ∀ k, Agrees U k → B k = B' k) : Sim T U A B Rel :=
  fun Φ Ψ k => ((beyond_congr fun c a => by rw [eA c a]).trans_le (h Φ Ψ k)).trans_eq (beyond_congr fun c a => by rw [eB c a])
theorem pure {a : α} {b : β} (r : Rel T U a b) : Sim T U (fun _ => .pure a) (fun _ => .pure b) Rel := fun Φ Ψ k => by
  simpa only [mean_pure] using k T U a b r
theorem bind {f : (X → V) → α → PMF γ} {g : (Y → V) → β → PMF δ} {Rel₂} (h : Sim T U A B Rel)
    (k : ∀ T' U' a b, Rel T' U' a b → Sim T' U' (f · a) (g · b) Rel₂) :
    Sim T U (fun c => (A c).bind (f c)) (fun c => (B c).bind (g c)) Rel₂ := fun Φ Ψ e => by
  simp only [mean_bind]
  exact h (fun c a => mean (f c a) (Φ c)) (fun c b => mean (g c b) (Ψ c)) fun T' U' a b r => k T' U' a b r Φ Ψ e
theorem map {f : α → γ} {g : β → δ} {Rel₂} (h : Sim T U A B fun T' U' a b => Rel₂ T' U' (f a) (g b)) :
    Sim T U (fun c => (A c).map f) (fun c => (B c).map g) Rel₂ := h.bind (f := fun _ a => .pure (f a)) (g := fun _ b => .pure (g b)) fun _ _ _ _ r => pure r
theorem draw (l : PMF γ) {f : (X → V) → γ → PMF α} {g : (Y → V) → γ → PMF β} (h : ∀ v ∈ l.support, Sim T U (f · v) (g · v) Rel) :
    Sim T U (fun c => l.bind (f c)) (fun c => l.bind (g c)) Rel := fun Φ Ψ e => by
  simp only [mean_bind, beyond_mean]
  exact mean_mono _ fun v hv => h v hv Φ Ψ e
theorem same (l : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ v ∈ l.support, Rel T U (f v) (g v)) :
    Sim T U (fun _ => l.map f) (fun _ => l.map g) Rel := draw l (f := fun _ v => .pure (f v)) (g := fun _ v => .pure (g v)) fun v hv => pure (h v hv)
/-- A new cell on each side gets one value. -/
theorem both {x y} (ex : T x = none) (ey : U y = none) (h : ∀ v, Sim (put T x v) (put U y v) A B Rel) : Sim T U A B Rel :=
  fun Φ Ψ e => by rw [beyond_fresh ex, beyond_fresh ey]; exact mean_mono _ fun v _ => h v Φ Ψ e
/-- A new cell of the first table gets the value of a draw. -/
theorem left {x} (ex : T x = none) {g : (Y → V) → V → PMF β} (h : ∀ v, Sim (put T x v) U A (g · v) Rel) :
    Sim T U A (fun c => (unif V).bind (g c)) Rel := fun Φ Ψ e => by
  simp only [mean_bind]
  rw [beyond_fresh ex, beyond_mean]; exact mean_mono _ fun v _ => h v Φ Ψ e
/-- Along a program whose calls are allowed. -/
theorem run {h : (X → V) → (x : Q) → σ → PMF (R x × σ)} {h' : (Y → V) → (x : Q) → τ → PMF (R x × τ)} {ok : Q → Prop} {post : α → Prop}
    {I : (X → Option V) → (Y → Option V) → σ → τ → Prop}
    (hh : ∀ x T U s t, ok x → I T U s t → Sim T U (h · x s) (h' · x t) fun T' U' r r' => r.1 = r'.1 ∧ I T' U' r.2 r'.2)
    {c : Prog Q R α} (hc : Path ok (fun _ _ => True) post c) {s t} (i : I T U s t) :
    Sim T U (fun g => lawWith (h g) c s) (fun g => lawWith (h' g) c t) fun T' U' r r' => r.1 = r'.1 ∧ post r.1 ∧ I T' U' r.2 r'.2 := by
  induction c generalizing T U s t with
  | ret a => exact pure (a := (a, s)) (b := (a, t)) ⟨rfl, hc, i⟩
  | draw l k ih => exact draw l (f := fun g v => lawWith (h g) (k v) s) (g := fun g v => lawWith (h' g) (k v) t) fun v _ => ih v (hc v) i
  | ask x k ih =>
    simp only [lawWith]
    refine Sim.bind (hh x T U s t hc.1 i) fun T' U' r r' e => ?_
    have := ih r.1 (hc.2 r.1 trivial) e.2
    rwa [e.1] at this ⊢
end Sim
/-- The value of a run on the first table lies below the chance that the run on the second stops or wins. -/
theorem worth_le {h : (X → V) → (x : Q) → σ → PMF (R x × σ)} {h' : (Y → V) → (x : Q) → τ → PMF (R x × τ)} {stop good : σ → Prop}
    {φ : α → σ → Prop} {stop' : τ → Prop} {φ' : α → τ → Prop} {I : (X → Option V) → (Y → Option V) → σ → τ → Prop}
    (hh : ∀ x T U s t, good s → I T U s t → Sim T U (h · x s) (h' · x t) fun T' U' r r' => r.1 = r'.1 ∧ I T' U' r.2 r'.2)
    (same : ∀ T U s t, I T U s t → (stop s → stop' t) ∧ ∀ a, φ a s → φ' a t)
    (stay : ∀ k x t, stop' t → ∀ r ∈ (h' k x t).support, stop' r.2) (c : Prog Q R α) {s t} (i : I T U s t) :
    beyond T (fun g => worth (h g) stop good φ c s) ≤ beyond U fun g => mean (lawWith (h' g) c t) fun r => ind (stop' r.2 ∨ φ' r.1 r.2) := by
  induction c generalizing T U s t with
  | ret a =>
    simp only [worth, lawWith, mean_pure, beyond_const]
    exact ind_mono (Or.imp (same _ _ _ _ i).1 ((same _ _ _ _ i).2 a))
  | draw l k ih =>
    simp only [worth, lawWith, mean_bind, beyond_mean]
    exact mean_mono _ fun a _ => ih a i
  | ask x k ih =>
    by_cases hs : stop s
    · simp only [worth, if_pos hs, beyond_const]
      refine (beyond_const 1).ge.trans (beyond_mono fun g _ => (mean_const _ 1).ge.trans (mean_mono _ fun r hr => ?_))
      exact (if_pos (.inl (lawWith_inv (Inv := stop') (stay g) _ ((same _ _ _ _ i).1 hs) r hr))).ge
    by_cases hg : good s
    · simp only [worth, if_neg hs, if_pos hg, lawWith, mean_bind]
      exact hh x T U s t hg i (fun g r => worth (h g) stop good φ (k r.1) r.2) _ fun T' U' r r' e => by
        have := ih r.1 e.2; rwa [e.1] at this ⊢
    · simp only [worth, if_neg hs, if_neg hg, beyond_const]; exact bot_le
end Gyre.Party.Many
