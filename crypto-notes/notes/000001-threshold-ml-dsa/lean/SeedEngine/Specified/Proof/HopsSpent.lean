import SeedEngine.Keyed.Statement.Parts
import Common.Tools.Coupled
/-! Rules for budgets of calls with weights. -/
noncomputable section
namespace SeedEngine.Specified.Proof.HopsSpent
open Finset Function Classical Common
variable {Q Q' α β σ ι : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {w' : Q' → ℕ}

theorem mono {p : Prog Q R α} {a b : ℕ} (h : p.Spent w a) (hab : a ≤ b) : p.Spent w b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw l k ih => exact fun y => ih y (h y) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hab _)⟩

theorem pure (a : α) (m : ℕ) : (Pure.pure a : Prog Q R α).Spent w m := trivial

theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Spent w a) (hf : ∀ x, (f x).Spent w b) :
    (p >>= f).Spent w (a + b) := by
  induction p generalizing a with
  | ret x => exact mono (hf x) (Nat.le_add_left _ _)
  | draw l k ih => exact fun y => ih y (hp y)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - w x = a - w x + b by have := hp.1; omega]

theorem bind_le {p : Prog Q R α} {f : α → Prog Q R β} {a b m : ℕ} (hp : p.Spent w a) (hf : ∀ x, (f x).Spent w b)
    (l : a + b ≤ m) : (p >>= f).Spent w m := mono (bind hp hf) l

theorem map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : p.Spent w a) : (f <$> p).Spent w a :=
  bind (b := 0) hp fun _ => trivial

theorem sample (l : PMF α) (m : ℕ) : (Common.sample l : Prog Q R α).Spent w m := fun _ => trivial

theorem call (x : Q) : (Common.call x : Prog Q R (R x)).Spent w (w x) := ⟨le_rfl, fun _ => trivial⟩

theorem call_le {x : Q} {m : ℕ} (h : w x ≤ m) : (Common.call x : Prog Q R (R x)).Spent w m := ⟨h, fun _ => trivial⟩

theorem ite {c : Prop} [Decidable c] {p p' : Prog Q R α} {m : ℕ} (h : p.Spent w m) (h' : p'.Spent w m) :
    (if c then p else p').Spent w m := by split_ifs <;> assumption

theorem each {n : ℕ} {f : Fin n → Prog Q R α} {a : ℕ} (hf : ∀ i, (f i).Spent w a) : (Common.each n f).Spent w (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [each_succ]
    exact bind_le (hf 0) (fun _ => bind (b := 0) (ih fun i => hf i.succ) fun _ => trivial) (by rw [Nat.succ_mul]; omega)

theorem every {n : ℕ} {γ : Fin n → Type} {f : (i : Fin n) → Prog Q R (γ i)} {a : ℕ} (hf : ∀ i, (f i).Spent w a) :
    (Keyed.every n f).Spent w (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact bind_le (hf 0) (fun _ => bind (b := 0) (ih fun i => hf i.succ) fun _ => trivial) (by rw [Nat.succ_mul]; omega)

/-- With weight zero at each call, nothing is spent. -/
theorem of_calls_zero {o : Q → Bool} {p : Prog Q R α} (h : p.Calls o 0) (hw : ∀ x, o x = false → w x = 0) : p.Spent w 0 := by
  induction p with
  | ret x => trivial
  | draw l k ih => exact fun y => ih y (h y)
  | ask x k ih =>
    have e : o x = false := by simpa using h.1
    exact ⟨(hw x e).le, fun r => by simpa using ih r (by simpa using h.2 r)⟩

/-- The host spends at most k i on a call of the class c i, and the program makes at most m i calls of that class. -/
theorem serve_sum (J : Finset ι) (c : ι → Q → Bool) (k : ι → ℕ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Spent w' (∑ i ∈ J, k i * (c i x).toNat)) {p : Prog Q R α} {m : ι → ℕ}
    (hp : ∀ i ∈ J, p.Calls (c i) (m i)) (s : σ) : (p.serve h s).Spent w' (∑ i ∈ J, k i * m i) := by
  induction p generalizing s m with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (fun i hi => hp i hi b) s
  | ask x f ih =>
    refine mono (bind (hh x s) fun r => ih r.1 (fun i hi => (hp i hi).2 r.1) r.2) ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => by rw [← Nat.mul_add, Nat.add_sub_cancel' (hp i hi).1]

/-- The same for a host with no state. -/
theorem via_sum (J : Finset ι) (c : ι → Q → Bool) (k : ι → ℕ) {g : (x : Q) → Prog Q' R' (R x)}
    (hg : ∀ x, (g x).Spent w' (∑ i ∈ J, k i * (c i x).toNat)) {p : Prog Q R α} {m : ι → ℕ}
    (hp : ∀ i ∈ J, p.Calls (c i) (m i)) : (p.via g).Spent w' (∑ i ∈ J, k i * m i) := by
  induction p generalizing m with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b fun i hi => hp i hi b
  | ask x f ih =>
    refine mono (bind (hg x) fun r => ih r fun i hi => (hp i hi).2 r) ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => by rw [← Nat.mul_add, Nat.add_sub_cancel' (hp i hi).1]

/-- Two classes of calls. -/
theorem serve_two {o o' : Q → Bool} {k k' m m' : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Spent w' (k * (o x).toNat + k' * (o' x).toNat)) {p : Prog Q R α} (hp : p.Calls o m) (hp' : p.Calls o' m')
    (s : σ) : (p.serve h s).Spent w' (k * m + k' * m') := by
  simpa using serve_sum (univ : Finset Bool) (fun b => cond b o o') (fun b => cond b k k') (m := fun b => cond b m m') (p := p)
    (fun x s => by simpa using hh x s) (fun b _ => by cases b <;> assumption) s

/-- The same for a host with no state. -/
theorem via_two {o o' : Q → Bool} {k k' m m' : ℕ} {g : (x : Q) → Prog Q' R' (R x)}
    (hg : ∀ x, (g x).Spent w' (k * (o x).toNat + k' * (o' x).toNat)) {p : Prog Q R α} (hp : p.Calls o m) (hp' : p.Calls o' m') :
    (p.via g).Spent w' (k * m + k' * m') := by
  simpa using via_sum (univ : Finset Bool) (fun b => cond b o o') (fun b => cond b k k') (m := fun b => cond b m m') (p := p)
    (fun x => by simpa using hg x) fun b _ => by cases b <;> assumption

/-- A host that spends on each call at most the weight of the call. -/
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Spent w' (w x)) {p : Prog Q R α} {n : ℕ} (hp : p.Spent w n) :
    (p.via g).Spent w' n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact bind_le (hg x) (fun r => ih r (hp.2 r)) (by have := hp.1; omega)

/-- The same for a host with a state. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Spent w' (w x)) {p : Prog Q R α} {n : ℕ}
    (hp : p.Spent w n) (s : σ) : (p.serve h s).Spent w' n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact bind_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)

end SeedEngine.Specified.Proof.HopsSpent
