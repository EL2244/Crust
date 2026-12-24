import Faest.QAll
import Potluck.All
import Rep3.All
/-! The bounds on quantum adversaries restrict counts and nothing else: a program with `n` steps that call or query
anything, in any superposition, is within each of them. -/
open Faest

abbrev Steps {S : Sig} {m d : Nat} {α : Type} (p : QProg S m d α) (n : Nat) := p.AtMost (fun _ => true) (fun _ => true) n

theorem Steps.all {S : Sig} {m d : Nat} {α : Type} {p : QProg S m d α} {n : Nat} (h : Steps p n) {P P'} :
    p.AtMost P P' n := by
  induction p generalizing n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query x k ih => exact QProg.atMost_query.2 ⟨fun _ => h.1, fun r => (ih r (h.2 r)).mono (by split <;> omega)⟩
  | gate U hU k ih => exact ih h
  | measure b k ih => exact fun r => ih r (h r)
  | qquery x put hk k ih =>
    replace h := QProg.atMost_qquery.1 h
    have t : QProg.touches P' x = true → QProg.touches (fun _ => true) x = true := fun e =>
      let ⟨w, hw, _⟩ := List.any_eq_true.1 e; List.any_eq_true.2 ⟨w, hw, rfl⟩
    refine QProg.atMost_qquery.2 ⟨fun e => h.1 (t e), (ih h.2).mono ?_⟩
    cases e : QProg.touches P' x <;> cases e' : QProg.touches (fun _ => true) x <;> simp_all

variable {C : Ctx} {G : Group} {n : Nat}

theorem steps_v3 {A : C.QForger} (h : ∀ pk, Steps (A.run pk) n) : C.QBounded A (fun _ => n) n ∧ C.QRepeats A n :=
  ⟨fun pk => ⟨fun _ => (h pk).all, (h pk).all⟩, fun pk _ => (h pk).all⟩
theorem steps_pre {A : C.QPreForger} (h : ∀ pk, Steps (A.run pk) n) : C.QPreBounded A n n n :=
  fun pk => ⟨fun _ => (h pk).all, (h pk).all, (h pk).all⟩
theorem steps_adaptive {A : G.QuantumForger} (h : ∀ pk, Steps (A.run pk) n) : G.QuantumBounded A ⟨fun _ => n, n, n, n, n, n⟩ :=
  fun pk => ⟨fun _ => (h pk).all, (h pk).all, (h pk).all, (h pk).all, (h pk).all, (h pk).all⟩
theorem steps_static {A : Static.QuantumForger G} (h : ∀ pk x, Steps (A.run pk x) n) :
    Static.QuantumBounded A ⟨fun _ => n, n, n, n, n, n⟩ :=
  fun pk x => ⟨fun _ => (h pk x).all, (h pk x).all, (h pk x).all, (h pk x).all, (h pk x).all, (h pk x).all⟩
theorem steps_rep3 {A : Rep3.E2E.QuantumAdversary C} (h : ∀ x, Steps (A.run x) n) : A.Bounded n n n :=
  fun x => ⟨fun _ => (h x).all, (h x).all, (h x).all⟩
theorem steps_rep3_adaptive {A : Rep3.E2E.Adaptive.QuantumAttacker C} (h : ∀ x, Steps (A.run x) n) : A.Bounded n n n :=
  fun x => ⟨fun _ => (h x).all, (h x).all, (h x).all⟩
