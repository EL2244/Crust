import NistP.Small.Text.Whole
import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Edge.QuietSound
import NistP.Edge.Sym.CheckSound
import NistP.Edge.Sym.FormsSound
/-! # Constant time of the secret runs, as text -/
namespace NistP.Small.Text
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym

/-- On arguments of the right sizes, what a call shows (branches, addresses, shift counts, comparisons, divisions, calls) depends on the pointers only, and the call ends.
This says nothing of what a compiler makes of the text. -/
def Steady (P : Program) (u : Sum) : Prop :=
  ∃ shown : Nat → List Edge.Val → List Edge.Event, ∀ X m args x, P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) →
    (∀ v m' seen, Runs P X u.name args m v m' seen → seen = shown m.size args) ∧ ∃ v m' seen, Runs P X u.name args m v m' seen

omit rt in
theorem less {P : Program} {X : Outside} {g : String} : ∀ n f a, Sim [] (run (without P g) (fun _ _ _ => none) n f a) (run P X n f a)
  | 0, _, _ => Sim.stuck_left _
  | n + 1, f, a => by
    cases e : (without P g).funcs.lookup f with
    | none => intro v m s r v' m' s' h; simp [run_none e] at h
    | some F =>
      have e' : P.funcs.lookup f = some F := by
        simp only [without] at e
        generalize P.funcs = l at e
        induction l with
        | nil => cases e
        | cons x l ih =>
          by_cases c : f = x.1
          · subst c
            by_cases k : x.1 = g
            · obtain ⟨a, b, h, -⟩ := List.lookup_eq_some_iff.1 e
              have : (x.1, F) ∈ (x :: l).filter (·.1 != g) := by simp [h]
              simp [k] at this
            · simpa [List.filter, k, List.lookup, bne_iff_ne.2 k] using e
          · have c' : (f == x.1) = false := by simpa using c
            rw [List.lookup, c']
            refine ih ?_
            by_cases k : x.1 = g
            · simpa [List.filter, k] using e
            · simpa [List.filter, bne_iff_ne.2 k, List.lookup, c'] using e
      simp only [run, e, e']
      refine Sim.bind' (Sim.see' _) fun _ => Sim.bind' (Sim.need' _) fun _ => Sim.bind' (Sim.act' fun _ _ _ => rfl) fun x => ?_
      obtain ⟨b, old⟩ := x
      exact Sim.closing' (Sim.tryCatch' (Sim.bind' (Sim.eval' (less n) (Nat.le_refl _) _) fun _ => Sim.pure' _)
        fun j => by cases j <;> first | exact Sim.pure' _ | exact Sim.stuck')

omit rt in
theorem before {m objs} : ∀ {ps args x}, Sym.Ins m objs ps args x → ∀ a ∈ args, a.before m.size
  | [], [], _, _ => nofun
  | .word :: _, _ :: _, _, ⟨_, _, _, e, h⟩ => List.forall_mem_cons.2 ⟨e ▸ rfl, before h⟩
  | .num _ :: _, _ :: _, _, ⟨e, h⟩ => List.forall_mem_cons.2 ⟨e ▸ rfl, before h⟩
  | .arr .. :: _, _ :: _, _, ⟨_, _, _, _, _, e, ok, _, _, _, _, _, h⟩ =>
    List.forall_mem_cons.2 ⟨e ▸ decide_eq_true ((Mem.ok_iff ..).1 ok).1, before h⟩

/-- The slots, digits and scratch are zero at the end, and each word of an element is zero or as it was. -/
def Clears (P : Program) (r : Run) (i : Nat) : Prop := SmallBase.Words.Acts P (whole r i 0) fun x y => ∀ k < memoryWords,
  (y.drop (1 + cellsOf r.out)).getD k 1 = 0 ∨ fieldAt ≤ k ∧ ∃ j, r.memIn[j]? = some k ∧ (y.drop (1 + cellsOf r.out)).getD k 1 = x.getD j 0

omit rt in
theorem clears {P T jobs set r i} (c : clearsOk P T jobs set r i = true) : Clears P r i := by
  simp only [clearsOk, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, decide_eq_true_eq] at c
  obtain ⟨u, g, e, ⟨l, n⟩, s⟩ := c
  obtain ⟨F, t, G, hs⟩ := units_sound u
  intro Y m args x ld I pw _
  refine (pathFn_sound t rules_ok (hs Y) e ld I pw (by simp)).mono fun v m' ⟨a, b, y, ey, q⟩ => ⟨a, b, y, fun k hk => ?_, q⟩
  have := sameFn_sound (G.inlines _) s x
  erw [← ey]
  have d : (g.eval F x).drop (1 + cellsOf r.out) = Fn.eval F { g with outs := g.outs.drop (1 + cellsOf r.out) } x := by simp [Fn.eval, Fn.nodes, List.map_drop]
  rw [List.length_nil, List.drop_zero, d, this]
  generalize g.outs.drop _ = o at l
  have hk' : k < o.length := l ▸ hk
  simp only [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some, Nat.zero_add]
  cases o[k] with
  | c w => exact .inl rfl
  | n j =>
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.getElem?_toArray] at h
      exact .inr ⟨h.1, j, h.2, (Fn.nodes_in F ⟨g.nIn, [], _⟩ x j (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 h.2).1 n)).trans (List.getD_eq_getElem?_getD ..)⟩
    · exact .inl rfl

omit rt in
theorem reached_step {F : Calls} {σ τ : Nat → W} : ∀ (l : List Stmt) (t : Array Bool), (∀ j, t.getD j true = false → σ j = τ j) → Sat F σ t.size l → Sat F τ t.size l →
    ∀ j, (l.foldl reach t).getD j true = false → σ j = τ j
  | [], _, h, _, _ => h
  | s :: l, t, h, ⟨a, a'⟩, ⟨b, b'⟩ => by
    refine reached_step l _ (fun j hj => ?_) (by simpa [reach] using a') (by simpa [reach] using b')
    unfold reach at hj
    by_cases c : j < t.size
    · exact h j (by simpa [Array.getD, Array.getElem_append_left c, c, Nat.lt_add_right _ c] using hj)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
      by_cases d : k < s.width
      case neg => simp [Array.getD, d] at hj
      have e : ∀ x ∈ s.atoms, x.eval σ = x.eval τ := fun x hx => by
        cases x with
        | c _ => rfl
        | n i => exact h i (by simp [Array.getD, d] at hj; simpa [Array.getD] using hj _ hx)
      cases s with
      | op o x y z =>
        obtain rfl : k = 0 := by simpa [Stmt.width] using d
        refine a.trans (Eq.trans ?_ (b : _ = _).symm)
        rw [e x, e y, e z] <;> simp [Stmt.atoms]
      | cat p =>
        obtain rfl : k = 0 := by simpa [Stmt.width] using d
        refine a.trans (Eq.trans ?_ (b : _ = _).symm)
        have : ∀ p : List Slice, (∀ x ∈ p, x.src.eval σ = x.src.eval τ) → catNat σ p = catNat τ p := fun p => by
          induction p with
          | nil => intro _; rfl
          | cons x p ih => intro g; simp only [catNat, g x (.head _), ih fun y hy => g y (.tail _ hy)]
        simp only [catEval, this p fun x hx => e _ (List.mem_map_of_mem hx)]
      | sel x p =>
        obtain rfl : k = 0 := by simpa [Stmt.width] using d
        refine a.trans (Eq.trans ?_ (b : _ = _).symm)
        rw [e x (by simp [Stmt.atoms]), List.getD_eq_getElem?_getD]
        cases g : p[(x.eval τ).toNat]? with
        | none => rfl
        | some y => exact e y (by simp [Stmt.atoms, List.mem_of_getElem? g])
      | app f p n => rw [a k d, b k d, List.map_congr_left (l := p) e]
      | assert _ => cases d

omit rt in
theorem refuses {P D a n} (c : refusesOk P D a n = true) : SmallBase.Words.Acts P (entry D a n) fun x y => y = (untouched D a).eval ⟨fun _ _ => [], fun _ _ => True⟩ x := by
  simp only [refusesOk, Option.any_eq_true] at c
  obtain ⟨g, e, c⟩ := c
  intro Y m args x ld I pw _
  refine (pathFn_sound (F := ⟨fun _ _ => [], fun _ _ => True⟩) (fun _ _ => trivial) rules_ok (by simp) e ld I pw (by simp)).mono fun v m' ⟨a, b, y, ey, q⟩ => ⟨a, b, y, ?_, q⟩
  exact ey.symm.trans (sameFn_sound (fun _ _ h => by simp at h) c x)

/-- There is a plan for the checker of time. -/
def Planned (P : Program) (far : List String) (entries : List (String × List Nat)) (fixed : List String) : Prop := ∃ K, quietBy K P far entries fixed = true
omit rt in
theorem Planned.intro {P far entries fixed P' entries' K} (hp : P = P') (he : entries = entries') (_ : Isa.Kernel.Hint (plan P' far entries' fixed) K) (h : quietBy K P' far entries' fixed = true) :
    Planned P far entries fixed := ⟨K, by subst_vars; exact h⟩
omit rt in
theorem Planned.quiet {P far entries fixed X} (h : Planned P far entries fixed) (t : Tame X far fixed) : ∀ e ∈ entries, Quiet P X e.1 e.2 far := let ⟨_, h⟩ := h; Q.quiet_all t h
open Lean Meta in
initialize Isa.Kernel.statements.modify (·.push fun g t => do
  unless t.isAppOf ``Planned do return false
  for h in ← g.applyConst ``Planned.intro { newGoals := .all } do
    if ← isProp (← h.getType) then unsafe Isa.Kernel.kernelDecide h
  return true)

omit rt in
theorem time_of {P} {l : List Sum} (e : ∀ u ∈ l, ∀ m args x, P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) →
      Edge.Call (without P "modulus.c:all_zero") (fun _ _ _ => none) u.name args m fun _ _ => True)
    (d : Planned (without P "modulus.c:all_zero") ["modulus.c:all_zero"] (l.map fun u => (u.name, [])) ["modulus.c:all_zero"]) : ∀ u ∈ l, Steady P u := by
  intro u hu
  obtain ⟨shown, q⟩ := d.quiet (X := fun _ _ _ => none) (fun _ _ _ _ _ _ h => nomatch h) (u.name, []) (List.mem_map_of_mem hu)
  refine ⟨fun s a => shown s (publicArgs [] a), fun X m args x ld I pw => ?_⟩
  obtain ⟨v', m'', ran, -⟩ := e u hu m args x ld I pw
  obtain ⟨seen', r'⟩ := ran.runs
  refine ⟨fun v m' seen r => ?_, v', m'', seen', let ⟨k, r⟩ := runs_iff.1 r'; runs_iff.2 ⟨k, by simpa using less (X := X) _ _ _ _ _ _ _ _ _ _ r⟩⟩
  obtain ⟨k, r⟩ := runs_iff.1 r
  refine Eq.trans ?_ (q args m v' m'' seen' ld (before I) r').1
  obtain ⟨k', r'⟩ := runs_iff.1 r'
  have a := Sim.run' (t := []) (Nat.le_max_left k k') _ _ _ _ _ _ _ _ _ r
  have b := Sim.run' (t := []) (Nat.le_max_right k k') _ _ _ _ _ _ _ _ _ (less (X := X) _ _ _ _ _ _ _ _ _ _ r')
  simp only [List.append_nil] at a b
  rw [a] at b
  simp only [Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at b
  exact b.2.2.2

omit rt in
theorem time_sound {P T jobs l} (c : ends (without P "modulus.c:all_zero") T jobs l = true) (d : Planned (without P "modulus.c:all_zero") ["modulus.c:all_zero"] (l.map fun u => (u.name, [])) ["modulus.c:all_zero"]) : ∀ u ∈ l, Steady P u := by
  simp only [ends, Bool.and_eq_true, List.all_eq_true] at c
  obtain ⟨F, t, -, hs⟩ := units_sound c.1
  refine time_of (fun u hu m args x ld I pw => ?_) d
  obtain ⟨h, e⟩ := Option.isSome_iff_exists.1 (c.2 u hu)
  exact (pathFn_sound t rules_ok (hs _) e (P := without P _) ld I pw (by simp)).mono fun _ _ _ => trivial

end NistP.Small.Text
