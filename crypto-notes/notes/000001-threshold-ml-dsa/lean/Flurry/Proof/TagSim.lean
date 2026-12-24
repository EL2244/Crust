import Flurry.Proof.GuessBound
import Common.Prog
import Common.Dist
import Common.Tools.Mean
import Common.Laws
import Common.Oracle
import Common.OracleGames.Proof.Law
/-! # Two programs that agree but for tests of values that no call has shown -/
noncomputable section
open Common
namespace Flurry.Tag
open Classical Function
open scoped ENNReal
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {ε : ℝ≥0∞}

/-- The two programs take the same steps, and the list holds the points that both have read. At most n times the first
tests a point outside the list and goes on as the second does, unless the value lies in a set of probability at most ε. -/
inductive Sim (ν : (z : Z) → PMF (V z)) (ε : ℝ≥0∞) (P : α → List Z → Prop) :
    ℕ → List Z → Prog Z V α → Prog Z V α → Prop
  | ret {n l a} : P a l → Sim ν ε P n l (.ret a) (.ret a)
  | draw {n l} {γ : Type} (q : PMF γ) (k k' : γ → Prog Z V α) : (∀ b, Sim ν ε P n l (k b) (k' b)) →
      Sim ν ε P n l (.draw q k) (.draw q k')
  | ask {n l} (z : Z) (k k' : V z → Prog Z V α) : (∀ v, Sim ν ε P n (z :: l) (k v) (k' v)) →
      Sim ν ε P n l (.ask z k) (.ask z k')
  | test {n l} (z : Z) (k : V z → Prog Z V α) (p p' : Prog Z V α) (bad : V z → Prop) : z ∉ l →
      mean (ν z) (fun v => ind (bad v)) ≤ ε → (∀ v, ¬ bad v → k v = p) → Sim ν ε P n l p p' →
      Sim ν ε P (n + 1) l (.ask z k) (.ask z fun _ => p')
variable {P : α → List Z → Prop} {P' : β → List Z → Prop} {n m : ℕ} {l : List Z} {p p' : Prog Z V α}

theorem Sim.le (h : Sim ν ε P n l p p') (φ : α → ℝ≥0∞) (one : ∀ a, φ a ≤ 1) :
    ∀ T : Tab V, (∀ z ∉ l, T z = none) → mean (lazy ν p T) φ ≤ mean (lazy ν p' T) φ + n * ε := by
  induction h with
  | ret _ => intro T _; exact le_self_add
  | @draw n l γ q k k' _ ih =>
    intro T hT
    simp only [lazy_draw, mean_bind]
    rw [← mean_const q (n * ε), ← mean_add]
    exact mean_mono _ fun b _ => ih b T hT
  | ask z k k' _ ih =>
    intro T hT
    refine mean_ask_le z k k' T φ φ _ fun v T' h' => ih v T' fun z' hz => ?_
    rw [List.mem_cons, not_or] at hz
    exact (h' _ hz.1).trans (hT _ hz.2)
  | test z k p p' bad hz hb hk _ ih =>
    intro T hT
    have e : lazy ν (.ask z fun _ => p') T = lazy ν p' T := extra (call z) p' T
    rw [e]
    refine (mean_fresh_le z k p T (hT z hz) φ (fun v => ind (bad v)) fun v T' => ?_).trans ?_
    · by_cases b : bad v
      · exact (mean_le _ fun r _ => one r).trans (by simp [ind, b])
      · rw [hk v b]; exact le_add_self
    · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, add_comm]
      exact add_le_add (ih T hT) hb
theorem Sim.more (h : Sim ν ε P n l p p') (m : ℕ) : Sim ν ε P (m + n) l p p' := by
  induction h with
  | ret h => exact .ret h
  | draw q k k' _ ih => exact .draw q k k' ih
  | ask z k k' _ ih => exact .ask z k k' ih
  | test z k p p' bad hz hb hk _ ih => exact .test z k p p' bad hz hb hk ih
theorem Sim.upTo (h : Sim ν ε P n l p p') (i : n ≤ m) : Sim ν ε P m l p p' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' i
  exact h.more k
theorem Sim.bind {f f' : α → Prog Z V β} (h : Sim ν ε P n l p p')
    (hf : ∀ a l, P a l → Sim ν ε P' m l (f a) (f' a)) : Sim ν ε P' (m + n) l (p >>= f) (p' >>= f') := by
  show Sim ν ε P' (m + n) l (p.bind f) (p'.bind f')
  induction h with
  | ret h => exact (hf _ _ h).upTo (Nat.le_add_right ..)
  | draw q k k' _ ih => exact .draw q _ _ ih
  | ask z k k' _ ih => exact .ask z _ _ ih
  | test z k p p' bad hz hb hk _ ih => exact .test z _ (p.bind f) (p'.bind f') bad hz hb (fun v b => by rw [hk v b]) ih
theorem Sim.imp {P₁ : α → List Z → Prop} (h : Sim ν ε P n l p p') (i : ∀ a l, P a l → P₁ a l) : Sim ν ε P₁ n l p p' := by
  induction h with
  | ret h => exact .ret (i _ _ h)
  | draw q k k' _ ih => exact .draw q k k' ih
  | ask z k k' _ ih => exact .ask z k k' ih
  | test z k p p' bad hz hb hk _ ih => exact .test z k p p' bad hz hb hk ih
theorem Sim.map (h : Sim ν ε P n l p p') (f : α → β) (i : ∀ a l, P a l → P' (f a) l) :
    Sim ν ε P' n l (f <$> p) (f <$> p') :=
  Nat.zero_add n ▸ h.bind (f := fun a => pure (f a)) (f' := fun a => pure (f a)) fun a l ha => .ret (i a l ha)
theorem Sim.refl (p : Prog Z V α) (l : List Z) : Sim ν ε (fun _ _ => True) 0 l p p := by
  induction p generalizing l with
  | ret a => exact .ret trivial
  | draw q k ih => exact .draw q k k fun b => ih b l
  | ask z k ih => exact .ask z k k fun v => ih v _
theorem Sim.sample (q : PMF α) (h : ∀ a, P a l) : Sim ν ε P 0 l (sample q) (sample q) := .draw q _ _ fun a => .ret (h a)
theorem Sim.call {z : Z} {P : V z → List Z → Prop} (h : ∀ v, P v (z :: l)) : Sim ν ε P 0 l (call z) (call z) :=
  .ask z _ _ fun v => .ret (h v)
/-- Two hosts that keep I, with at most c tests for each marked call and none for the others. -/
theorem Sim.serve {h h' : (x : Q) → σ → Prog Z V (R x × σ)} (I : σ → List Z → Prop) (o : Q → Bool) (c : ℕ)
    (step : ∀ x s l, I s l → Sim ν ε (fun r l => I r.2 l) (c * (o x).toNat) l (h x s) (h' x s)) (p : Prog Q R α) :
    ∀ q s l, p.Calls o q → I s l → Sim ν ε (fun r l => I r.2 l) (c * q) l (p.serve h s) (p.serve h' s) := by
  induction p with
  | ret a => intro q s l _ i; exact .ret i
  | draw u k ih => intro q s l hq i; exact .draw u _ _ fun b => ih b q s l (hq b) i
  | ask x k ih =>
    intro q s l hq i
    refine ((step x s l i).bind fun r l' i' => ih r.1 _ r.2 l' (hq.2 r.1) i').upTo (le_of_eq ?_)
    rw [← mul_add, Nat.sub_add_cancel hq.1]
end Flurry.Tag
