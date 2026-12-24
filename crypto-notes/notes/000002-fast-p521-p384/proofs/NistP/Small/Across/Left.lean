import NistP.Small.Across.Acts
import NistP.Small.Across.Strict
import NistP.Small.Served.Joined
import NistP.Small.Settle
import NistP.Small.Check.Settle
import NistP.Small.Aeneas.Join.Acts
/-! # What is proved of a machine, as the crossing takes it -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa Isa.Core Isa.X86 Isa.Sym

variable (env : Env) (p : Program)

/-- The code ends with the results y, also where its output lies on its inputs. -/
def Halts (c : Contract) (y : List W → List W) : Prop :=
  ∀ β x s u, Layout env p { c with regions := apartFrom [p.data.length + 6] c.regions } β → Layout env p { c with regions := apartFrom [p.data.length + 4, p.data.length + 5] c.regions } β →
    c.Pre env p β x s → ∃ n s' e, run env n u s = some (s', e) ∧ c.Post env p β x (y x) s s' ∧ ∀ v ∈ e, Event.Safe β (c.all p) v

/-- A constant, an address, a result or one of the first n inputs. -/
def given (n : ℕ) : Val → Bool | .any => false | .inp i | .low i _ => i < n | _ => true
def Spares (A : Abi) (c : Contract) : Prop := ∀ l ∈ still A, ∀ v, c.post.lookup (.reg l) = some v → ∃ w, v = .c w ∧ (l, w) ∈ A.fixed
def Kept (A : Abi) (g : Call) : Prop := ∃ c y, Halts env p c y ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ Spares A c

/-- The results depend on the words of the call only, all that it writes to the memory is told by addresses, these words and the results, and the registers of `still` stay. -/
def Told (A : Abi) (g : Call) : Prop :=
  (∃ c y, Halts env p c y ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ (∀ x, y x = y (words x (List.range g.nArg))) ∧
    ∀ k < memoryWords, ∀ v, c.post.lookup (.cell (p.data.length + 2) k) = some v → given g.nArg v) ∧ Kept env p A g

/-- Word 0 of the results is the status and nothing else. -/
def statusOnly : List Arg → Bool
  | .data 0 [0] :: l => l.all fun | .elem _ l | .data _ l => !l.contains 0 | .bits j .. => j != 0 | .const _ => true
  | _ => false

/-- Without routines: the run does not end behind one. -/
def shallow (r : Run) : Bool := Paces.even r.prog r.secret r.out

def fits (D : Dump) : Bool := (reach D).all fun i => (D.wantOf i ++ if i < 100 then D.refusing i else []).all (Arg.inside (D.runOf i).results)
def sound (D : Dump) : Bool := fits D && 119 < D.constants.length && D.constants.length ≤ fieldAt && (reach D).all fun i =>
  let r := D.runOf i
  (D.givenOf i).all (·.below r.nArg) && statusOnly (D.wantOf i) && (100 ≤ i || statusOnly (D.refusing i)) &&
    (if r.secret && i < 100 && i != 98 then r.keeps.isEmpty else r.out == 0 && i != 98 || Paces.beyond.contains i) && (r.memOut.all (· < memoryWords) && shallow r)

/-- As `Performs`, with the output on the inputs in any case; 98 reads digests too. -/
def Performed (A : Abi) (g : Call) (i : ℕ) (f : List W → List W) : Prop :=
  ∃ c, Halts env p c f ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ (100 ≤ i ∨ i = 98 → g.unwritten p.data.length c)

structure AssemblyAt (As : List Abi) (entry : List ℕ → ℕ) (stack : List ℕ → ℕ → ℕ) (call : Run → Call) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (free : List ℕ) : Prop where
  some : As ≠ []
  form : ∀ r, ∃ more shown un, call r = { toRun := { r with consts := r.consts.filter (!un.contains ·.1), keeps := more ++ r.keeps }, entry := entry r.prog, stack := (call r).stack, shown } ∧
    free ⊆ un ∧ (∀ k ∈ un, k ∈ free ∧ k ≠ 119 ∨ k ∈ more) ∧ (call r).stack % 8 = 0
  deep : ∀ (r : Run) v, r.consts = (D.paced v).constants.zipIdx.map (·.swap) → shallow r → (call r).stack = stack r.prog r.out
  sound : sound D
  serves : ∀ A ∈ As, ∀ v, ∀ i ∈ reach D, v ∈ Paces.of (D.runOf i) → Serves env p A call C (D.paced v) R X i
  told : ∀ A ∈ As, ∀ v, ∀ i ∈ reach D, v ∈ Paces.of (D.runOf i) → Told env p A (call ((D.paced v).runOf i))
  output : ∀ A ∈ As, ∀ v, ∀ i ∈ Paces.beyond, v ∈ Paces.of (D.runOf i) → i = 98 ∨ (D.runOf i).secret = false ∧ (D.runOf i).out ≠ 0 →
    ∃ f, Performed env p A (call ((D.paced v).runOf i)) i f ∧ ∀ x, Computes C (D.paced v) R X i x (f x) := by exact fun _ _ _ _ h => nomatch h
  cleans : ∀ A ∈ As, ∀ v ∈ Paces.of (wipeRun D), (∃ wide, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ Kept env p A (call (wipeRun (D.paced v)))
/-- All runs have one entry. -/
abbrev AssemblyBy (As : List Abi) (entry : ℕ) := AssemblyAt env p As fun _ => entry
/-- And one depth of stack. -/
abbrev Assembly (As : List Abi) (entry stack : ℕ) := AssemblyBy env p As entry fun _ _ => stack

omit [Routines] [Paces] in
theorem held {l free un mo keeps : List ℕ} (kp : ∀ k ∈ un, k ∈ free ∧ k ≠ 119 ∨ k ∈ mo) {j} (a : j < l.length) (b : j ∉ free ∨ j = 119) :
    j ∈ (mo ++ keeps) ++ ((l.zipIdx.map (·.swap)).filter (!un.contains ·.1)).map (·.1) := by
  by_cases u : j ∈ un
  · exact List.mem_append_left _ (List.mem_append_left _ ((kp j u).resolve_left fun q => b.elim (· q.1) q.2))
  · exact List.mem_append_right _ (List.mem_map.2 ⟨(j, _), List.mem_filter.2 ⟨List.mem_map.2 ⟨(_, j), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem a), rfl⟩, by simpa using u⟩, rfl⟩)

variable {env p} {A : Abi} {g : Call} {c : Contract} {y}

theorem Halts.of_over (h : ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] y) : Halts env p c y := fun β x s u a b pre =>
  let ⟨_, v⟩ := h; let ⟨n, s', e, q, z⟩ := v β x s u a b pre; ⟨n, s', _, e, q, z⟩

theorem Halts.of_valid (h : Isa.Valid env p c y fun _ => True) (o : g.opens A p.data.length c) (z : g.out = 0) : Halts env p c y := fun β x s u a _ pre => by
  obtain ⟨_, v⟩ := h
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  have : apartFrom [p.data.length + 6] c.regions = c.regions := List.filter_eq_self.2 fun r hr => by
    simp only [o.1.1.1.2, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, z, decide_eq_true_eq] at hr
    obtain ⟨hr, lt⟩ := hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at lt ⊢
  obtain ⟨n, s', e, q, z⟩ := v β x s u (by rw [this] at a; exact a) pre trivial
  exact ⟨n, s', _, e, q, z⟩

theorem Kept.sysV (v : Halts env p c y) (o : g.opens sysV p.data.length c) (r : g.returns sysV p.data.length c) : Kept env p sysV g := ⟨c, y, v, o, r, nofun⟩

theorem Told.of_settled {f} (h : Settled env p A g f) (z : g.out = 0) (k : Kept env p A g) : Told env p A g :=
  let ⟨c, v, o, r, st, cut⟩ := h
  ⟨⟨c, f, .of_valid v o z, o, r, cut, fun k _ w hw => by
    have := List.all_eq_true.1 st _ (List.mem_append_right _ (Aeneas.Join.lookup_mem hw))
    cases w <;> simpa [given] using this⟩, k⟩

theorem Told.of_settled86 {f} (h : Settled env p sysV g f) (z : g.out = 0) : Told env p sysV g :=
  let ⟨_, v, o, r, _⟩ := h; .of_settled h z (.sysV (.of_valid v o z) o r)

theorem Told.of_tidy (v : Halts env p c y) (o : g.opens A p.data.length c) (r : g.returns A p.data.length c) (cut : ∀ x, y x = y (words x (List.range g.nArg)))
    (w : g.tidy A p.data.length c) (k : Kept env p A g) : Told env p A g :=
  ⟨⟨c, y, v, o, r, cut, fun k _ u hu => by
    have := List.all_eq_true.1 w _ (Aeneas.Join.lookup_mem hu)
    cases u <;> try rfl
    all_goals simp at this
    all_goals refine decide_eq_true (?_ : (_ : ℕ) < g.atControl + 1 + memoryWords + cellsOf g.out)
    all_goals first | omega | (rcases this with q | q <;> first | omega | exact Nat.lt_of_lt_of_le (by have := q.1; have := q.2; omega) (Nat.le_add_right _ _))⟩, k⟩

/-- The cells that are not kept are results. -/
theorem Told.of_unwritten (v : Halts env p c y) (o : g.opens A p.data.length c) (r : g.returns A p.data.length c) (cut : ∀ x, y x = y (words x (List.range g.nArg)))
    (w : g.unwritten p.data.length c) (all : ∀ k < memoryWords, k ∈ g.keeps ∨ k ∈ g.memOut) (k : Kept env p A g) : Told env p A g :=
  ⟨⟨c, y, v, o, r, cut, fun k hk u hu => by
    rcases all k hk with h | h
    · simp only [Call.unwritten, List.all_eq_true, Option.isNone_iff_eq_none] at w
      exact absurd (List.mem_map_of_mem (f := (·.1)) (Aeneas.Join.lookup_mem hu)) (Aeneas.Join.placeTrie_none (w k (List.mem_append_left _ h)))
    · simp only [Call.returns, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at r
      obtain ⟨j, hj⟩ := List.getElem?_of_mem (show Isa.Place.cell (p.data.length + 2) k ∈ g.outs A p.data.length from .tail _ (List.mem_append_right _ (List.mem_map_of_mem h)))
      rw [r.2 (_, j) (List.mem_zipIdx_iff_getElem?.2 hj)] at hu
      cases hu; rfl⟩, k⟩

end NistP.Small.Across
