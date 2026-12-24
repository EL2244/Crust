import Sylvanite.Spec.Lemmas.Traced.LogicMore
import Sylvanite.TCB.Model.Select
import Sylvanite.Spec.Lemmas.Eqns.Spec.Leak.Trace
/-! Bounds on the length of traces, for proofs by hand. -/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak
variable {α β : Type} {A : ℕ}

theorem of_spec {x : Result α} {P a} (h : WP.spec x P) (e : x = ok a) : P a := by
  subst e; exact (WP.spec_ok _).1 h

/-- A plain step, or an allocation of at most `A` bytes. -/
def tame (A : ℕ) : Ev → Prop
  | .op | .arm _ | .see _ | .call | .ret => True
  | .alloc n => n ≤ A
  | _ => False

/-- At most `n` events, all tame. -/
def Sm (A : ℕ) (t : Trace) (n : ℕ) : Prop := t.length ≤ n ∧ ∀ e ∈ t, tame A e

namespace Sm
theorem mono {t n m} (h : Sm A t n) (e : n ≤ m) : Sm A t m := ⟨h.1.trans e, h.2⟩
theorem widen {t n A'} (h : Sm A t n) (e : A ≤ A') : Sm A' t n :=
  ⟨h.1, fun x hx => by have := h.2 x hx; cases x <;> first | exact this | exact le_trans this e⟩
theorem one {e} (h : tame A e) : Sm A [e] 1 := ⟨le_rfl, by simpa⟩
theorem op : Sm A [.op] 1 := one trivial
theorem see (v) : Sm A [.see v] 1 := one trivial
theorem append {t u n m} (h : Sm A t n) (k : Sm A u m) : Sm A (t ++ u) (n + m) :=
  ⟨by simpa using Nat.add_le_add h.1 k.1, fun e he => (List.mem_append.1 he).elim (h.2 e) (k.2 e)⟩
theorem pre {t u n m} (h : Sm A t n) (k : Sm A u m) : Sm A (Tr.pre t u) (n + m) := h.append k
theorem arm (i) {t n} (h : Sm A t n) : Sm A (Tr.arm i t) (1 + n) := (one (e := .arm i) trivial).append h
theorem call {t n} (h : Sm A t n) : Sm A (Tr.call t) (1 + n + 1) :=
  ((one (e := .call) trivial).append h).append (one (e := .ret) trivial)
theorem seq {t n m} {x : Result α} {u : α → Trace} (h : Sm A t n) (k : ∀ a, x = ok a → Sm A (u a) m) :
    Sm A (Tr.seq t x u) (n + m) := by
  refine h.append ?_
  unfold Tr.after
  split
  · exact k _ (Result.match.isOk.1 ‹_›)
  · exact ⟨Nat.zero_le _, by simp⟩
theorem ite {p : Prop} [Decidable p] {t u n} (h : p → Sm A t n) (k : ¬ p → Sm A u n) :
    Sm A (if p then t else u) n := by split; exacts [h ‹_›, k ‹_›]
theorem ite' {p : Prop} [Decidable p] {t u n m} (h : Sm A t n) (k : Sm A u m) :
    Sm A (if p then t else u) (max n m) := ite (fun _ => h.mono (by simp)) fun _ => k.mono (by simp)
theorem uncurry {f : α → β → Trace} {p n} (h : Sm A (f p.1 p.2) n) : Sm A (Std.uncurry f p) n := h
theorem alloc {n} (h : n ≤ A) : Sm A [.alloc n] 1 := one h
theorem flatMap {l : List α} {f : α → Trace} {c} (h : ∀ x ∈ l, Sm A (f x) c) :
    Sm A (l.flatMap f) (l.length * c) := by
  induction l with
  | nil => exact ⟨by simp, by simp⟩
  | cons a l ih =>
    exact ((h a (by simp)).append (ih fun x hx => h x (by simp [hx]))).mono
      (by simp [Nat.succ_mul, Nat.add_comm])

/-- A loop that returns, with a measure that falls. -/
theorem loop {body : α → Result (ControlFlow α β)} {bt : α → Trace} {x c} (μ : α → ℕ) (I : α → Prop)
    {P} (hok : WP.spec (Std.loop body x) P) (hb : ∀ x, Sm A (bt x) c)
    (hI : ∀ x y, I x → body x = ok (.cont y) → I y ∧ μ y < μ x) (hx : I x) :
    Sm A (Tr.loop body bt x) ((μ x + 1) * c) := by
  obtain ⟨y, hy, -⟩ := WP.spec_imp_exists hok
  obtain ⟨xs, h⟩ := Iter.of_ok hy
  rw [h.tr]
  refine (flatMap fun x _ => hb x).mono (Nat.mul_le_mul_right _ ?_)
  clear hy hok
  induction h with
  | done => simp
  | cont e _ ih => have := hI _ _ hx e; have := ih this.1; simp; omega

theorem loop' {body : α → Result (ControlFlow α β)} {bt : α → Trace} {x c} (μ : α → ℕ) (I : α → Prop)
    (hb : ∀ x, Sm A (bt x) c)
    (hI : ∀ x, I x → WP.spec (body x) fun r => ∀ y, r = .cont y → I y ∧ μ y < μ x) (hx : I x) :
    Sm A (Tr.loop body bt x) ((μ x + 1) * c) :=
  loop μ I (P := fun _ => True) (Std.loop.spec_decr_nat μ I _ _ x (fun x hx => WP.spec_mono (hI x hx)
    fun r h => by cases r; exacts [h _ rfl, trivial]) hx) hb (fun x y h e => of_spec (hI x h) e y rfl) hx
end Sm

end Sylvanite.Leak
