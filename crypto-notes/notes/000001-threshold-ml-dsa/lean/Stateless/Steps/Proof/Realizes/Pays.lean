import Stateless.Steps.Statement.Party
import Common.Tools.Coupled
/-! # Prices along the paths of a program

A call may cost a price that depends on its answer. `Pays` bounds the sum of the prices along each path, by the result at its end.
`Costs` is the form for a plain program, and `Stops` the form for one that may refuse, where a refusal may cost `δ` more. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common

variable {Q Q' α β ι σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- On each path `Φ` holds of the result and the sum of the prices, where the call `x` with the answer `r` costs `c x r`. -/
def Pays (c : (x : Q) → R x → ℕ) : Prog Q R α → (α → ℕ → Prop) → Prop
  | .ret a, Φ => Φ a 0
  | .draw _ k, Φ => ∀ b, Pays c (k b) Φ
  | .ask x k, Φ => ∀ r, Pays c (k r) fun a m => Φ a (c x r + m)
variable {c : (x : Q) → R x → ℕ}
namespace Pays
theorem mono {p : Prog Q R α} {Φ Ψ : α → ℕ → Prop} (h : Pays c p Φ) (i : ∀ a m, Φ a m → Ψ a m) : Pays c p Ψ := by
  induction p generalizing Φ Ψ with
  | ret a => exact i _ _ h
  | draw l k ih => exact fun b => ih b (h b) i
  | ask x k ih => exact fun r => ih r (h r) fun _ _ => i _ _
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {Φ : β → ℕ → Prop}
    (h : Pays c p fun a m => Pays c (f a) fun b k => Φ b (m + k)) : Pays c (p >>= f) Φ := by
  induction p generalizing Φ with
  | ret a => exact mono h fun _ _ e => by simpa using e
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r ((h r).mono fun _ _ e => e.mono fun _ _ e => by rwa [← add_assoc])
theorem map {p : Prog Q R α} {f : α → β} {Φ : β → ℕ → Prop} (h : Pays c p fun a => Φ (f a)) : Pays c (f <$> p) Φ :=
  bind (f := fun a => pure (f a)) h
/-- A forger's calls of two kinds, served at the prices `a` and `b`. -/
theorem serve {Z Z' : Type} {V : Z ⊕ Z' → Type} {h : (x : Z ⊕ Z') → σ → Prog Q R (V x × σ)} {a b : ℕ}
    (hh : ∀ x s, Pays c (h x s) fun _ m => m ≤ if x.isLeft then a else b) {p : Prog (Z ⊕ Z') V α} {i j : ℕ}
    (hi : a = 0 ∨ p.Calls Sum.isLeft i) (hj : p.Calls Sum.isRight j) (s : σ) :
    Pays c (p.serve h s) fun _ m => m ≤ a * i + b * j := by
  induction p generalizing i j s with
  | ret x => exact Nat.zero_le _
  | draw l k ih => exact fun y => ih y (hi.imp_right fun e => e y) (hj y) s
  | ask x k ih =>
    refine bind ((hh x s).mono fun r m e => (ih r.1 (hi.imp_right fun e => e.2 r.1) (hj.2 r.1) r.2).mono fun _ m' e' => ?_)
    have e₁ := hi.imp_right And.left
    have e₂ := hj.1
    rcases x with x | x
    · rcases e₁ with rfl | e₁
      · simp at *; omega
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by simp at e₁; omega⟩
        simp [mul_add] at *; omega
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp at e₂; omega⟩
      simp [mul_add] at *; omega
theorem spent_mono {w : Q → ℕ} {p : Prog Q R α} {a b : ℕ} (h : p.Spent w a) (l : a ≤ b) : p.Spent w b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
/-- A bound on prices bounds each smaller cost that the calls alone set. -/
theorem spent (ne : ∀ x, Nonempty (R x)) {w : Q → ℕ} (hw : ∀ x r, w x ≤ c x r) {p : Prog Q R α} {n : ℕ}
    (h : Pays c p fun _ m => m ≤ n) : p.Spent w n := by
  suffices ∀ s, (Pays c p fun _ m => s + m ≤ n) → s ≤ n ∧ p.Spent w (n - s) from (this 0 (by simpa using h)).2
  clear h
  induction p with
  | ret a => exact fun s h => ⟨h, trivial⟩
  | draw l k ih =>
    obtain ⟨b, -⟩ := l.support_nonempty
    exact fun s h => ⟨(ih b s (h b)).1, fun b => (ih b s (h b)).2⟩
  | ask x k ih =>
    intro s h
    have := fun r => ih r (s + c x r) ((h r).mono fun _ _ e => by omega)
    obtain ⟨r⟩ := ne x
    have l := (this r).1; have l' := hw x r
    exact ⟨by omega, by omega, fun r => spent_mono (this r).2 (by have := hw x r; omega)⟩
/-- A quantity that each answer raises by at most its price. -/
theorem law {h : (x : Q) → σ → PMF (R x × σ)} {μ : σ → ℕ} (hh : ∀ x s, ∀ r ∈ (h x s).support, μ r.2 ≤ μ s + c x r.1)
    {p : Prog Q R α} {Φ : α → ℕ → Prop} (hp : Pays c p Φ) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, ∃ m, Φ r.1 m ∧ μ r.2 ≤ μ s + m := by
  induction p generalizing s Φ with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨0, hp, le_rfl⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) s r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨m, e, l⟩ := ih y.1 (hp y.1) y.2 r hb
    exact ⟨_, e, by have := hh x s y hy; omega⟩
end Pays
/-- A host that answers each call within its cost makes at most the calls that the program spends. -/
theorem calls_via_spent {w : Q → ℕ} {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls o (w x))
    {p : Prog Q R α} {n : ℕ} (hp : p.Spent w n) : (p.via g).Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact Prog.Calls.bind_le (hg x) (fun r => ih r (hp.2 r)) (by have := hp.1; omega)

/-! ## Plain programs -/
variable (c) in
/-- Each path costs at most `a`. -/
def Costs (p : Prog Q R α) (a : ℕ) : Prop := Pays c p fun _ m => m ≤ a
namespace Costs
variable {p : Prog Q R α} {a b m : ℕ}
theorem mono (h : Costs c p a) (l : a ≤ b) : Costs c p b := Pays.mono h fun _ _ e => e.trans l
theorem pure (x : α) : Costs c (Pure.pure x) a := Nat.zero_le a
theorem call {x : Q} (h : ∀ r, c x r ≤ a) : Costs c (call x) a := h
theorem bind {f : α → Prog Q R β} (h : Costs c p a) (l : a ≤ m) (hf : ∀ x, Costs c (f x) (m - a)) : Costs c (p >>= f) m :=
  Pays.bind (Pays.mono h fun x _ _ => Pays.mono (hf x) fun _ _ _ => by omega)
theorem free {f : α → Prog Q R β} (h : Costs c p 0) (hf : ∀ x, Costs c (f x) m) : Costs c (p >>= f) m := h.bind m.zero_le hf
theorem map {f : α → β} (h : Costs c p a) : Costs c (f <$> p) a := Pays.map h
theorem ite {e : Prop} [Decidable e] {p' : Prog Q R α} (h : Costs c p a) (h' : Costs c p' a) :
    Costs c (if e then p else p') a := by split <;> assumption
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Costs c (f i) 0) : Costs c (each n f) 0 := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).free fun _ => (ih fun i => h i.succ).free fun _ => pure _
theorem mapM {f : ι → Prog Q R α} (h : ∀ i, Costs c (f i) 0) (l : List ι) : Costs c (l.mapM f) 0 := by
  induction l with
  | nil => rw [List.mapM_nil]; exact pure _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).free fun _ => ih.free fun _ => pure _
end Costs

/-! ## Programs that may refuse -/
variable (c) in
/-- A path with a result costs at most `a` and its result meets `T`. A path that refuses costs at most `a + δ`. -/
def Stops (δ : ℕ) (p : OptionT (Prog Q R) α) (a : ℕ) (T : α → Prop := fun _ => True) : Prop :=
  Pays c p.run fun o m => o.elim (m ≤ a + δ) fun x => m ≤ a ∧ T x
namespace Stops
variable {δ a b m : ℕ} {p : OptionT (Prog Q R) α} {T T' : α → Prop} {U : β → Prop}
theorem mono (h : Stops c δ p a T) (l : a ≤ b) (i : ∀ x, T x → T' x := by exact fun _ e => e) : Stops c δ p b T' :=
  Pays.mono h fun o _ e => by
    cases o
    · exact le_trans e (Nat.add_le_add_right l _)
    · exact ⟨e.1.trans l, i _ e.2⟩
theorem ret {x : α} (h : T x) : Stops c δ (Pure.pure x) a T := ⟨a.zero_le, h⟩
theorem pure (x : α) : Stops c δ (Pure.pure x) a := ret trivial
theorem fail : Stops c δ (failure : OptionT (Prog Q R) α) a T := Nat.zero_le _
theorem bind {f : α → OptionT (Prog Q R) β} (h : Stops c δ p a T) (l : a ≤ m) (hf : ∀ x, T x → Stops c δ (f x) (m - a) U) :
    Stops c δ (p >>= f) m U := by
  refine Pays.bind (Pays.mono h fun o k e => ?_)
  cases o with
  | none => exact le_trans e (Nat.add_le_add_right l _)
  | some x =>
    refine Pays.mono (hf x e.2) fun o' k' e' => ?_
    have := e.1
    cases o' with
    | none => simp only [Option.elim] at *; omega
    | some y => exact ⟨by have := e'.1; omega, e'.2⟩
theorem free {f : α → OptionT (Prog Q R) β} (h : Stops c δ p 0 T) (hf : ∀ x, T x → Stops c δ (f x) m U) :
    Stops c δ (p >>= f) m U := h.bind m.zero_le hf
theorem lift {p : Prog Q R α} (h : Costs c p a) : Stops c δ (OptionT.lift p) a :=
  Pays.bind (Pays.mono h fun _ _ e => ⟨e, trivial⟩)
theorem mk {p : Prog Q R (Option α)} (h : Costs c p a) : Stops c δ (OptionT.mk p) a :=
  Pays.mono h fun o _ e => by cases o; exacts [e.trans le_self_add, ⟨e, trivial⟩]
theorem map {f : α → β} (h : Stops c δ p a fun x => U (f x)) : Stops c δ (f <$> p) a U := by
  rw [← bind_pure_comp]; exact h.bind le_rfl fun _ e => ret e
theorem ite {e : Prop} [Decidable e] {p' : OptionT (Prog Q R) α} (h : e → Stops c δ p a T) (h' : ¬ e → Stops c δ p' a T) :
    Stops c δ (if e then p else p') a T := by split; exacts [h ‹_›, h' ‹_›]
theorem need (e : Prop) : Stops c δ (need e) a fun _ => e := ite (fun h => ret h) fun _ => fail
theorem some' (o : Option α) : Stops c δ (some' o) a := mk (.pure _)
theorem each {n : ℕ} {f : Fin n → OptionT (Prog Q R) α} {T : Fin n → α → Prop} (h : ∀ i, Stops c δ (f i) a (T i)) :
    Stops c δ (each n f) (n * a) fun v => ∀ i, T i (v i) := by
  induction n with
  | zero => exact ret fun i => i.elim0
  | succ n ih =>
    refine (h 0).bind (by rw [add_mul]; omega) fun x e => (ih fun i => h i.succ).bind (by rw [add_mul]; omega) fun v e' => ?_
    exact ret fun i => Fin.cases e e' i
theorem forM {f : ι → OptionT (Prog Q R) Unit} (h : ∀ i, Stops c δ (f i) 0) (l : List ι) : Stops c δ (l.forM f) 0 := by
  induction l with
  | nil => exact pure _
  | cons i l ih => exact (h i).free fun _ _ => ih
/-- A loop over numbered entries, with a bound `rest n` on the cost from entry `n` on. -/
theorem foldlM {f : α → ι × ℕ → OptionT (Prog Q R) α} {N : ℕ} {w rest : ℕ → ℕ}
    (h : ∀ x i, ∀ n < N, Stops c δ (f x (i, n)) (w n)) (hw : ∀ n < N, w n + rest (n + 1) ≤ rest n) (l : List ι) (n : ℕ)
    (hn : n + l.length ≤ N) (x : α) : Stops c δ ((l.zipIdx n).foldlM f x) (rest n) := by
  induction l generalizing n x with
  | nil => exact pure _
  | cons i l ih =>
    rw [List.length_cons] at hn
    have := hw n (by omega)
    rw [List.zipIdx_cons, List.foldlM_cons]
    exact (h x i n (by omega)).bind (by omega) fun y _ => (ih (n + 1) (by omega) y).mono (by omega)
theorem costs (h : Stops c δ p a T) : Costs c p.run (a + δ) :=
  Pays.mono h fun o _ e => by cases o; exacts [e, e.1.trans le_self_add]
end Stops
end Stateless.Steps.Ops
