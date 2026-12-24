import NistP.Small.Text.Survey
import NistP.Small.Check.Returns
import NistP.Small.Text.Forget
/-! # The call returns what its one run on secrets gave (statement and soundness of the check) -/
namespace NistP.Small.Returns
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.Small.Text

/-- y holds k words of output, k words that the run on secrets gave, the number of such runs, the status of the run, and that of the call. -/
def Agree (k : ℕ) (y : List W) : Prop := y.length = 2 * k + 3 ∧
  (y.getD (2 * k) 0 = 0 ∧ y.getD (2 * k + 2) 0 = 1 ∨ y.getD (2 * k) 0 = 1 ∧ (y.getD (2 * k + 2) 0 = 0 ↔ y.getD (2 * k + 1) 0 = 0)) ∧
  (y.getD (2 * k + 2) 0 = 0 → ∀ j < k, y.getD j 0 = y.getD (k + j) 0)
/-- The call ends for all inputs.  It fails without a run on secrets, or makes one such run, succeeds if that does, and then returns its output. -/
def Returned (P : Program) (Y : Outside) (D : Dump) (a n : ℕ) : Prop := ∀ m args x, P.Loaded m → Sym.Ins m (entry D a n).objs (entry D a n).params args x →
  ((entry D a n).params.zip args).Pairwise (PairOk (entry D a n)) → ∃ y, Edge.Call P Y (entry D a n).name args m ((entry D a n).Gives m args y) ∧ Agree (cells D a) y

variable {F : Calls}
theorem value (g : Fn) (x i) : (g.eval F x).getD i 0 = (g.outs.getD i (.c 0)).eval (g.nodes F.fn x) := by
  simp only [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map]; cases g.outs[i]? <;> rfl
theorem equal_sound {g l l'} (h : equal g l l' = true) (x) : l.map ((g.eval F x).getD · 0) = l'.map ((g.eval F x).getD · 0) := by
  simpa only [value, List.map_map, Function.comp_def] using congrArg (List.map (Atom.eval (g.nodes F.fn x))) (beq_iff_eq.1 h)

theorem leaf_sound {k π g x} (c : leafOk k π g = true) (o : OnWay F g π x) : Agree k ((g.eval F x).drop π.length) := by
  have d (i) : ((g.eval F x).drop π.length).getD i 0 = (g.eval F x).getD (π.length + i) 0 := by simp [List.getD_eq_getElem?_getD]
  have is {i v} (h : g.outs[π.length + i]? = some (.c v)) : (g.eval F x).getD (π.length + i) 0 = v := by rw [value, List.getD_eq_getElem?_getD, h]; rfl
  have one {i j} (h : equal g [i] [j] = true) : (g.eval F x).getD i 0 = (g.eval F x).getD j 0 := (List.cons.inj (equal_sound h x)).1
  simp only [leafOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Nat.add_assoc] at c
  rcases c with ⟨⟨b, -, p, q⟩, e⟩ | ⟨len, c⟩
  · have := (o _ _ p).symm.trans (one e ▸ o _ _ q); cases b <;> simp at this
  simp only [Agree, d]
  refine ⟨by simp [Fn.eval, len], ?_⟩
  rcases c with ⟨q, r | r⟩ | ⟨⟨⟨q, r⟩, s⟩, e⟩
  · exact ⟨.inl ⟨is r, is q⟩, fun z => absurd (z.symm.trans (is q)) (by decide)⟩
  · exact ⟨.inr ⟨is r.1, by rw [is q, is r.2]⟩, fun z => absurd (z.symm.trans (is q)) (by decide)⟩
  · refine ⟨.inr ⟨is r, by rw [is q, is s]⟩, fun _ j hj => ?_⟩
    have := congrArg (·[j]?) (equal_sound (F := F) e x)
    simpa [hj, Nat.add_assoc] using this

def ok (P : Program) (D : Dump) (T : Table) (aids : List Fn) (jobs : List Job) (a length : ℕ) : Bool :=
  let (r, n) := (T.length + aids.length, min length D.form.size)
  unitsOk P (T ++ aids.map some ++ machines D n r) jobs && (outsides D n r).all (fun u => (P.funcs.lookup u.name).isNone) && (used n).all (lowRun D) &&
    pathsOk P D (jobs.map (·.sum) ++ outsides D n r) a length

theorem returned [Routines] {C : Curve} {D : Dump} {X : Format C.p} {R : C.S} {P T aids jobs a n Y f J control} (c : ok P D T aids jobs a n = true) (O : Obeys Y C D R X f) (Lv : Leaves Y D J control) :
    Returned P Y D a n := by
  simp only [ok, pathsOk, Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_exists] at c
  obtain ⟨F, t, -, -, -, hs, -⟩ := world (Nat.min_le_right _ _) rfl c.1.1.1 c.1.1.2 c.1.2 O Lv
  obtain ⟨g, e⟩ := c.2
  obtain ⟨-, -, φ, h, -⟩ := spanned_sound (F := F) (Q := fun x y => (∀ m args, P.Loaded m → Sym.Ins m (entry D a n).objs (entry D a n).params args x →
      ((entry D a n).params.zip args).Pairwise (PairOk (entry D a n)) → Edge.Call P Y (entry D a n).name args m ((entry D a n).Gives m args y)) ∧ Agree (cells D a) y)
    (fun π g x e o => by
      obtain ⟨e, k⟩ := Option.filter_eq_some_iff.1 e
      refine ⟨fun m args ld I pw => pathFn_sound t rules_ok hs e ld I pw fun z hz => ?_, leaf_sound k o⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      obtain ⟨p, q⟩ := List.getElem?_zip_eq_some.1 hi
      simpa [List.getD_eq_getElem?_getD, p] using o i _ q) _ _ _ e
  exact fun m args x ld I pw => ⟨φ x, (h x nofun).1 m args ld I pw, (h x nofun).2⟩

theorem returned_ways [Routines] {C : Curve} {D : Dump} {X : Format C.p} {R : C.S} {P T} {aids : List Fn} {jobs a l n r Y f J control} (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true)
    (h : (decide (n ≤ D.form.size) && (outsides D n r).all fun u => (P.funcs.lookup u.name).isNone) = true)
    (c : Walks P rules (jobs.map (·.sum) ++ outsides D n r) (entry D a l) (fans 0 0 (fun _ => true) fun w => leafOk (cells D a) w.π w.fn)) (O : Obeys Y C D R X f) (Lv : Leaves Y D J control) : Returned P Y D a l := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨F, t, -, -, -, hs, -⟩ := world' h.1 hr.symm U wf (List.all_eq_true.1 h.2) O Lv
  exact fans_call t hs c (R := fun _ y => Agree (cells D a) y) fun w k x o => leaf_sound k o

end NistP.Small.Returns
