import Moulin.Counted.TightLaw
import MoulinMajority.Counted.Proof.Programs.Rep
import MoulinMajority.Proof.LinkGuessBase
open Common Cost Cost.Tight
noncomputable section
namespace MoulinMajority.Counted.Programs.Relay
set_option linter.unusedVariables false
open Classical Function Shared.Games Shared.GamesMoulin
open Common
open MoulinMajority.Linking.Guess (put put_self put_ne)
open scoped ENNReal
variable {Q Q' α α' β β' γ Z Z' σ : Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
  {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

def val (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (K : α → Tab V → ℝ≥0∞) (T : Tab V) : ℝ≥0∞ :=
  avg (lazyT ν p T) fun r => K r.1 r.2
variable {K : α → Tab V → ℝ≥0∞} {T : Tab V} {z : Z}
theorem val_ret (a : α) : val ν (.ret a) K T = K a T := avg_pure _ _
theorem val_draw (q : PMF β) (k : β → Prog Z V α) : val ν (.draw q k) K T = avg q fun b => val ν (k b) K T := avg_bind' _ _ _
theorem val_some {v : V z} (k : V z → Prog Z V α) (h : T z = some v) : val ν (.ask z k) K T = val ν (k v) K T := by
  rw [val, lazyT_ask_some k h]; rfl
theorem val_none (k : V z → Prog Z V α) (h : T z = none) :
    val ν (.ask z k) K T = avg (ν z) fun v => val ν (k v) K (put T z v) := by
  rw [val, lazyT_ask_none k h]; exact avg_bind' _ _ _
theorem val_bind (p : Prog Z V β) (f : β → Prog Z V α) : val ν (p >>= f) K T = val ν p (fun b => val ν (f b) K) T := by
  rw [val, lazyT_bind]; exact avg_bind' _ _ _
def Fills (ν : (z : Z) → PMF (V z)) (F : Tab V → ℝ≥0∞) : Prop := ∀ T z, T z = none → avg (ν z) (fun v => F (put T z v)) = F T
theorem fills_ask {F : Tab V → ℝ≥0∞} {F' : V z → Tab V → ℝ≥0∞} (ih : ∀ v, Fills ν (F' v))
    (yes : ∀ T v, T z = some v → F T = F' v T) (no : ∀ T, T z = none → F T = avg (ν z) fun v => F' v (put T z v)) : Fills ν F := by
  intro T y h
  by_cases e : z = y
  · subst e; rw [no T h]; exact congrArg _ (funext fun v => yes _ v (put_self ..))
  · cases hz : T z with
    | some v => rw [yes T v hz, ← ih v T y h]; exact congrArg _ (funext fun u => yes _ v (by rw [put_ne _ _ e, hz]))
    | none =>
      rw [no T hz, funext fun u => no (put T y u) (by rw [put_ne _ _ e, hz]), avg_swap']
      refine congrArg _ (funext fun v => ?_)
      rw [← ih v (put T z v) y (by rw [put_ne _ _ (Ne.symm e), h])]
      exact congrArg _ (funext fun u => congrArg _ (update_comm (Ne.symm e) _ _ _))
theorem fills_avg (q : PMF β) {F : β → Tab V → ℝ≥0∞} (ih : ∀ b, Fills ν (F b)) : Fills ν fun T => avg q fun b => F b T :=
  fun T y h => by rw [avg_swap']; exact congrArg _ (funext fun b => ih b T y h)
theorem fills_val (hK : ∀ a, Fills ν (K a)) : ∀ p : Prog Z V α, Fills ν (val ν p K)
  | .ret a => by rw [show val ν (.ret a) K = K a from funext fun _ => val_ret a]; exact hK a
  | .draw q k => by
    rw [show val ν (.draw q k) K = _ from funext fun _ => val_draw q k]; exact fills_avg q fun b => fills_val hK (k b)
  | .ask z k => fills_ask (fun v => fills_val hK (k v)) (fun _ _ => val_some k) fun _ => val_none k

def Both (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (pre : Tab V → Tab V' → Prop) (p : Prog Z V α) (p' : Prog Z' V' α')
    (post : α → α' → Tab V → Tab V' → Prop) : Prop := ∀ T T' K K', pre T T' → (∀ a, Fills ν (K a)) →
  (∀ a a' U U', post a a' U U' → K a U = K' a' U') → val ν p K T = val ν' p' K' T'
variable {pre : Tab V → Tab V' → Prop} {post : α → α' → Tab V → Tab V' → Prop} {post' : β → β' → Tab V → Tab V' → Prop}
  {p : Prog Z V α} {p' : Prog Z' V' α'}
theorem Both.ret {a a'} (h : ∀ T T', pre T T' → post a a' T T') : Both ν ν' pre (pure a) (pure a') post :=
  fun T T' _ _ e _ H => (val_ret a).trans ((H _ _ _ _ (h T T' e)).trans (val_ret a').symm)
theorem Both.bind {f : α → Prog Z V β} {f' : α' → Prog Z' V' β'} (h : Both ν ν' pre p p' post)
    (h' : ∀ a a', Both ν ν' (post a a') (f a) (f' a') post') : Both ν ν' pre (p >>= f) (p' >>= f') post' := fun T T' K K' e F H => by
  rw [val_bind, val_bind]; exact h T T' _ _ e (fun a => fills_val F _) fun a a' U U' g => h' a a' U U' K K' g F H
theorem Both.map {f : α → β} {f' : α' → β'} (h : Both ν ν' pre p p' post)
    (h' : ∀ a a' T T', post a a' T T' → post' (f a) (f' a') T T') : Both ν ν' pre (f <$> p) (f' <$> p') post' :=
  h.bind fun a a' => .ret (h' a a')
theorem Both.right {f' : α' → Prog Z' V' β'} {q : Prog Z V β} {mid : α' → Tab V → Tab V' → Prop}
    (h : Both ν ν' pre (pure ()) p' fun _ => mid) (h' : ∀ a', Both ν ν' (mid a') q (f' a') post') : Both ν ν' pre q (p' >>= f') post' := h.bind (f := fun _ => q) fun _ => h'
theorem Both.pull {P : Prop} (h : P → Both ν ν' pre p p' post) : Both ν ν' (fun T T' => P ∧ pre T T') p p' post :=
  fun T T' K K' e => h e.1 T T' K K' e.2
theorem Both.weaken {pre' : Tab V → Tab V' → Prop} (h : Both ν ν' pre p p' post) (e : ∀ T T', pre' T T' → pre T T') :
    Both ν ν' pre' p p' post := fun T T' K K' g => h T T' K K' (e T T' g)
abbrev Keeps' (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (pre : Tab V → Tab V' → Prop) (p : Prog Z V α) (p' : Prog Z' V' α) :=
  Both ν ν' pre p p' fun a a' T T' => a = a' ∧ pre T T'
theorem Both.draw (q : PMF α) : Keeps' ν ν' pre (sample q) (sample q) := fun T T' K K' e _ H =>
  (val_draw q _).trans ((congrArg _ (funext fun b => (val_ret b).trans ((H b b T T' ⟨rfl, e⟩).trans (val_ret b).symm))).trans
    (val_draw q _).symm)
theorem Both.each : ∀ {n : ℕ} {f : Fin n → Prog Z V α} {f' : Fin n → Prog Z' V' α}, (∀ i, Keeps' ν ν' pre (f i) (f' i)) →
    Keeps' ν ν' pre (Common.each n f) (Common.each n f')
  | 0, _, _, _ => .ret fun _ _ h => ⟨rfl, h⟩
  | _ + 1, _, _, a => (a 0).bind fun _ _ => .pull fun e => (Both.each fun i => a i.succ).bind
      fun _ _ => .ret fun _ _ g => ⟨by rw [e, g.1], g.2⟩
theorem Both.early {post : Unit → V z → Tab V → Tab V' → Prop} (h : ∀ T T', pre T T' → T z = none ∧ ∀ v, post () v (put T z v) T') :
    Both ν ν' pre (pure ()) (sample (ν z)) post := fun T T' K K' e F H => by
  rw [show val ν (pure ()) K T = _ from val_ret (), ← F () T z (h T T' e).1]
  exact (congrArg _ (funext fun v => (H _ _ _ _ ((h T T' e).2 v)).trans (val_ret v).symm)).trans (val_draw _ _).symm

variable (h : (x : Q') → σ → PMF (R' x × σ)) (φ : γ × σ → ℝ≥0∞)
def mean (ν : (z : Z) → PMF (V z)) (p : Prog (Q' ⊕ Z) (Two R' V) γ) (s : σ) (T : Tab V) : ℝ≥0∞ :=
  avg (lawWith (kept ν h) p (T, s)) fun r => φ (r.1, r.2.2)
theorem mean_draw (q : PMF β) (k : β → Prog (Q' ⊕ Z) (Two R' V) γ) (s) :
    mean h φ ν (.draw q k) s T = avg q fun b => mean h φ ν (k b) s T := avg_bind' _ _ _
theorem mean_below (x : Q') (k : R' x → Prog (Q' ⊕ Z) (Two R' V) γ) (s) :
    mean h φ ν (.ask (.inl x) k) s T = avg (h x s) fun r => mean h φ ν (k r.1) r.2 T :=
  (avg_bind' _ _ _).trans (avg_below ν h x T s _)
theorem mean_own (k : V z → Prog (Q' ⊕ Z) (Two R' V) γ) (s) : mean h φ ν (.ask (.inr z) k) s T =
    (T z).elim (avg (ν z) fun v => mean h φ ν (k v) s (put T z v)) fun v => mean h φ ν (k v) s T :=
  (avg_bind' _ _ _).trans (avg_own ν h z T s _)
theorem fills_mean : ∀ (p : Prog (Q' ⊕ Z) (Two R' V) γ) s, Fills ν (mean h φ ν p s)
  | .ret a, s => fun T z _ => by simp only [mean, lawWith, avg_pure, avg_const']
  | .draw q k, s => by
    rw [show mean h φ ν (.draw q k) s = _ from funext fun _ => mean_draw h φ q k s]; exact fills_avg q fun b => fills_mean (k b) s
  | .ask (.inl x) k, s => by
    rw [show mean h φ ν (.ask (.inl x) k) s = _ from funext fun _ => mean_below h φ x k s]
    exact fills_avg _ fun r => fills_mean (k r.1) r.2
  | .ask (.inr z) k, s => fills_ask (fun v => fills_mean (k v) s) (fun T v e => by rw [mean_own, e]; rfl)
      fun T e => by rw [mean_own, e]; rfl
theorem mean_side (k : α → Prog (Q' ⊕ Z) (Two R' V) γ) (s) : ∀ (p : Prog Z V α) T,
    mean h φ ν ((p.via fun y => .ask (.inr y) .ret).bind k) s T = val ν p (fun a => mean h φ ν (k a) s) T
  | .ret a, T => by rw [val_ret]; rfl
  | .draw q f, T => (mean_draw ..).trans ((congrArg _ (funext fun b => mean_side k s (f b) T)).trans (val_draw ..).symm)
  | .ask z f, T => by
    refine (mean_own h φ (z := z) (fun v => ((f v).via fun y => .ask (.inr y) .ret).bind k) s).trans ?_
    cases e : T z with
    | some v => rw [val_some f e]; exact mean_side k s (f v) T
    | none => rw [val_none f e]; exact congrArg (avg (ν z)) (funext fun v => mean_side k s (f v) _)
end MoulinMajority.Counted.Programs.Relay
