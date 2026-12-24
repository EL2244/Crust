import NistP.GoSmall.Words.Link
/-! # Word code that calls assembly (the two definitions are part of the statements) -/
namespace NistP.GoSmall.Words
open Isa NistP.Word NistP.Edge NistP.Edge.Sym

/-- As `Acts`, for functions without a value, with the functions `X` outside the program. -/
def ActsWith (P : Program) (X : Outside) (u : Sum) (R : List W → List W → Prop) : Prop :=
  ∀ m args x, P.Loaded m → Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) →
    Call P X u.name args m fun v m' => m'.size = m.size ∧ Frame m m' (Outside' u args) ∧ v = .unset ∧
      ∃ y, R x y ∧ Ins m' u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 y

/-- The call of `u` acts so if the calls `us` of assembly, which has no code in the program, write what their functions give; that can be. -/
def Served (P : Program) (us : List (Sum × (List W → List W))) (u : Sum) (R : List W → List W → Prop) : Prop :=
  formed u = true ∧ (∀ e ∈ us, P.funcs.lookup e.1.name = none) ∧ (∃ X, ∀ e ∈ us, ActsWith P X e.1 fun x y => y = e.2 x) ∧
    ∀ X, (∀ e ∈ us, ActsWith P X e.1 fun x y => y = e.2 x) → ActsWith P X u R

def checkWith (P : Program) (T : Table) (us : List Sum) (jobs : List Job) : Bool :=
  wfTable 0 T && checkJobs (base P) T us jobs && us.all fun u => !u.ret && u.fault.isNone && (fnAt T u.id).isNone && (P.funcs.lookup u.name).isNone

theorem checkWith_of {P T us} {jobs : List Job} (a : (wfTable 0 T && us.all fun u => !u.ret && u.fault.isNone && (fnAt T u.id).isNone && (P.funcs.lookup u.name).isNone) = true)
    (b : checkJobs (base P) T us jobs = true) : checkWith P T us jobs = true := by
  rw [Bool.and_eq_true] at a; rw [checkWith, a.1, a.2, b]; rfl

theorem Served.of {P T us jobs} (φ : Nat → List W → List W) (c : checkWith P T us jobs = true) {j : Job} (hj : j ∈ jobs) {R} (n : j.sum.fault = none ∧ j.sum.ret = false) (f : formed j.sum = true)
    (met : ∃ X, ∀ e ∈ us.map fun u => (u, φ u.id), ActsWith P X e.1 fun x y => y = e.2 x)
    (h : ∀ F : Calls, (∀ i g, fnAt T i = some g → ∀ x, F.fn i x = g.eval F x) → (∀ u ∈ us, F.fn u.id = φ u.id) → ∀ x, R x (F.fn j.sum.id x)) :
    Served P (us.map fun u => (u, φ u.id)) j.sum R := by
  simp only [checkWith, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at c
  have M := Means.of (close_implements ⟨φ, fun _ _ => True⟩ T c.1.1)
  have o (u) (hu : u ∈ us) := (close_open ⟨φ, fun _ _ => True⟩ T u.id fun f e => by have := (c.2 u hu).1.2; simp [fnAt, e] at this).1
  refine ⟨f, List.forall_mem_map.2 fun u hu => (c.2 u hu).2, met, fun X hX m args x ld I pw => ?_⟩
  have := checkJobs_sound (X := X) ⟨rfl, rfl, goRules_ok⟩ M (fun u hu m args x ld I pw _ => (hX _ (List.mem_map_of_mem hu) m args x ld I pw).mono
    fun v m' ⟨a, b, e, y, k, l⟩ => ⟨a, b, y, by simp [(c.2 u hu).1.1.1, k]; exact congrFun (o u hu) x, l, by simpa [(c.2 u hu).1.1.1] using e⟩) c.1.2 j hj m args x ld I pw (by simp [n.1])
  exact this.mono fun v m' ⟨a, b, y, e, k, l⟩ => ⟨a, b, by simpa [n.2] using l, y, by simpa [n.2, e] using h _ M.2 o x, k⟩

theorem Served.ids {P us us' u R} (h : Served P us u R) (e : us.map (fun e => ({ e.1 with id := 0 }, e.2)) = us') : Served P us' { u with id := 0 } R :=
  ⟨h.1, e ▸ List.forall_mem_map.2 h.2.1, e ▸ h.2.2.1.imp fun _ k => List.forall_mem_map.2 k, fun X hX => h.2.2.2 X fun a he => hX ({ a.1 with id := 0 }, a.2) (e ▸ List.mem_map.2 ⟨a, he, rfl⟩)⟩

end NistP.GoSmall.Words
