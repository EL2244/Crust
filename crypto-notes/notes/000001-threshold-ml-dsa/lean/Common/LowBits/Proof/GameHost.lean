import Common.LowBits.Proof.Prog
import Common.Hardness
/-! # Oracles that forget unread calls, and sampling ahead

In the random oracle model and under fixed functions, a call whose answer nobody reads changes no later distribution.
So the inputs that a program may send to the hash can be called first, and the hash then acts as a fixed function. -/
noncomputable section
namespace Common.LowBits
open Classical Function
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}

/-- The mean of `f` over the result of `q`, run from the state `s`. -/
def val (h : (x : Q) → σ → PMF (R x × σ)) (q : Prog Q R α) (s : σ) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith h q s) fun r => f r.1
theorem val_bind (p : Prog Q R α) (k : α → Prog Q R β) (s : σ) (f : β → ℝ≥0∞) :
    val h (p >>= k) s f = mean (lawWith h p s) fun r => val h (k r.1) r.2 f := by
  rw [val, lawWith_bind, mean_bind]; rfl
theorem val_pure (a : α) (s : σ) (f : α → ℝ≥0∞) : val h (pure a) s f = f a := mean_pure _ _
theorem val_map (p : Prog Q R α) (g : α → β) (s : σ) (f : β → ℝ≥0∞) : val h (g <$> p) s f = val h p s fun a => f (g a) :=
  (val_bind p _ s f).trans (congrArg _ (funext fun _ => val_pure ..))
theorem val_draw (p : PMF β) (k : β → Prog Q R α) (s : σ) (f : α → ℝ≥0∞) :
    val h (.draw p k) s f = mean p fun b => val h (k b) s f := mean_bind ..
theorem val_ask (x : Q) (k : R x → Prog Q R α) (s : σ) (f : α → ℝ≥0∞) :
    val h (.ask x k) s f = mean (h x s) fun r => val h (k r.1) r.2 f := mean_bind ..
theorem val_sample_bind (p : PMF β) (k : β → Prog Q R α) (s : σ) (f : α → ℝ≥0∞) :
    val h (sample p >>= k) s f = mean p fun b => val h (k b) s f := val_draw ..
theorem val_mono {q : Prog Q R α} {s : σ} {f g : α → ℝ≥0∞} (e : ∀ a, f a ≤ g a) : val h q s f ≤ val h q s g :=
  mean_mono fun r => e r.1
theorem val_add (q : Prog Q R α) (s : σ) (f g : α → ℝ≥0∞) : val h q s (fun a => f a + g a) = val h q s f + val h q s g :=
  mean_add ..
theorem val_const (q : Prog Q R α) (s : σ) (c : ℝ≥0∞) : val h q s (fun _ => c) = c := mean_const ..
theorem val_le {q : Prog Q R α} {s : σ} {f : α → ℝ≥0∞} {c : ℝ≥0∞} (e : ∀ a, f a ≤ c) : val h q s f ≤ c :=
  (val_mono e).trans (val_const ..).le
theorem Pr_eq (E : Env Q R) (p : Prog Q R Prop) : E.Pr p = (mean E.start fun s => val E.answer p s oneIf).toReal := by
  rw [Env.Pr, apply_true, Env.law, mean_bind]
  simp only [mean_map, val]

/-- A call that nobody reads changes no later distribution. -/
def Forgets (h : (x : Q) → σ → PMF (R x × σ)) : Prop :=
  ∀ (α : Type) (q : Prog Q R α) f x s, mean (h x s) (fun r => val h q r.2 f) = val h q s f
theorem Forgets.prog (hf : Forgets h) (p : Prog Q R β) (q : Prog Q R α) (f : α → ℝ≥0∞) (s : σ) :
    mean (lawWith h p s) (fun r => val h q r.2 f) = val h q s f := by
  induction p generalizing s with
  | ret a => exact mean_pure ..
  | draw p k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b s)).trans (mean_const ..))
  | ask x k ih => exact (mean_bind ..).trans ((congrArg (mean (h x s)) (funext fun r => ih r.1 r.2)).trans (hf ..))
theorem forgets_fixed (g : (x : Q) → R x) : Forgets (Env.fixed g).answer := fun _ _ _ _ _ => mean_pure ..

section Random
variable (ν : (x : Q) → PMF (R x)) {T : (x : Q) → Option (R x)} {x : Q}
/-- The host of `Env.random`, with the type of its tables written out. -/
def tabled (x : Q) (T : (x : Q) → Option (R x)) : PMF (R x × ((x : Q) → Option (R x))) := (Env.random ν).answer x T
theorem random_some {v : R x} (e : T x = some v) : tabled ν x T = .pure (v, T) := by
  simp only [tabled, Env.random, e]
theorem random_none (e : T x = none) : tabled ν x T = (ν x).map fun v => (v, update T x (some v)) := by
  simp only [tabled, Env.random, e]
theorem forgets_tabled : Forgets (tabled ν) := by
  intro α q f x T
  induction q generalizing T with
  | ret a => exact (congrArg _ (funext fun _ => val_pure ..)).trans ((mean_const ..).trans (val_pure ..).symm)
  | draw p k ih => simp only [val_draw]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b T)
  | ask y k ih =>
    simp only [val_ask]
    cases e : T x with
    | some v => rw [random_some ν e, mean_pure]
    | none =>
      rw [random_none ν e, mean_map]
      by_cases xy : y = x
      · subst xy
        rw [random_none ν e, mean_map]
        exact congrArg _ (funext fun v => by rw [random_some ν (update_self ..), mean_pure])
      · cases e' : T y with
        | some w =>
          have := ih w T
          rw [random_none ν e, mean_map] at this
          rw [random_some ν e', mean_pure, ← this]
          exact congrArg _ (funext fun v => by rw [random_some ν ((update_of_ne xy ..).trans e'), mean_pure])
        | none =>
          rw [random_none ν e', mean_map]
          have (v : R x) := random_none ν (T := update T x (some v)) ((update_of_ne xy ..).trans e')
          simp only [this, mean_map]
          rw [mean_comm]
          refine congrArg _ (funext fun w => ?_)
          have := ih w (update T y (some w))
          rw [random_none ν ((update_of_ne (Ne.symm xy) ..).trans e), mean_map] at this
          rw [← this]
          exact congrArg _ (funext fun v => by rw [update_comm xy])
end Random

/-! ## Programs that can call finitely many inputs -/
/-- Each call on a path of positive probability lies in `D`. -/
def Within (D : List Q) : Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => ∀ b ∈ p.support, Within D (k b)
  | .ask x k => x ∈ D ∧ ∀ r, Within D (k r)
theorem Within.mono {D D' : List Q} (e : ∀ x ∈ D, x ∈ D') {p : Prog Q R α} (w : Within D p) : Within D' p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (w b hb)
  | ask x k ih => exact ⟨e x w.1, fun r => ih r (w.2 r)⟩
/-- Each draw has finitely many outcomes. -/
def Narrow : Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => p.support.Finite ∧ ∀ b, Narrow (k b)
  | .ask _ k => ∀ r, Narrow (k r)
theorem Narrow.bind {p : Prog Q R α} {f : α → Prog Q R β} (n : Narrow p) (m : ∀ a, Narrow (f a)) : Narrow (p >>= f) := by
  induction p with
  | ret a => exact m a
  | draw p k ih => exact ⟨n.1, fun b => ih b (n.2 b)⟩
  | ask x k ih => exact fun r => ih r (n r)
theorem narrow_pure (a : α) : Narrow (pure a : Prog Q R α) := trivial
theorem narrow_call (x : Q) : Narrow (call x : Prog Q R (R x)) := fun _ => trivial
theorem narrow_sample {p : PMF α} (e : p.support.Finite) : Narrow (sample p : Prog Q R α) := ⟨e, fun _ => trivial⟩
theorem Narrow.firstSome {p : Prog Q R (Option α)} (n : Narrow p) (L : ℕ) : Narrow (firstSome p L) := by
  induction L with
  | zero => trivial
  | succ L ih => exact n.bind fun a => by cases a; exacts [ih, trivial]
theorem Narrow.each {N : ℕ} {f : Fin N → Prog Q R α} (n : ∀ i, Narrow (f i)) : Narrow (each N f) := by
  induction N with
  | zero => trivial
  | succ N ih => exact (n 0).bind fun _ => (ih fun i => n i.succ).bind fun _ => trivial
theorem common_list {S : Set β} (fin : S.Finite) {k : β → Prog Q R α} (e : ∀ b, ∃ D, Within D (k b)) :
    ∃ D, ∀ b ∈ S, Within D (k b) := by
  choose D hD using e
  exact ⟨fin.toFinset.toList.flatMap D, fun b hb => (hD b).mono fun x hx =>
    List.mem_flatMap.2 ⟨b, by simpa using hb, hx⟩⟩
theorem Narrow.within [∀ x, Finite (R x)] {p : Prog Q R α} (n : Narrow p) : ∃ D, Within D p := by
  induction p with
  | ret a => exact ⟨[], trivial⟩
  | draw p k ih => exact common_list n.1 fun b => ih b (n.2 b)
  | ask x k ih =>
    obtain ⟨D, hD⟩ := common_list (S := Set.univ) Set.finite_univ fun r => ih r (n r)
    exact ⟨x :: D, List.mem_cons_self, fun r => (hD r trivial).mono fun _ => List.mem_cons_of_mem _⟩
end Common.LowBits
