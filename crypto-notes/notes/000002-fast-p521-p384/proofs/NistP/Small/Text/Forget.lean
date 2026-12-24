import NistP.Small.Text.Across
import NistP.Small.Check.Forget
/-! # What a call leaves in the work area (statement and soundness of the check) -/
namespace NistP.Small.Text
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym

/-- The results from place first on, but for those named and the status, which is last. -/
def Equally (first : ℕ) (but : ℕ → Bool) (y y' : List W) : Prop := ∀ j, but j = false → first + j + 1 < y.length → y.getD (first + j) 0 = y'.getD (first + j) 0

/-- The call ends for all inputs.  Calls on inputs that differ in the first k words only, and that end with the same status, leave the same. -/
def Forgets (P : Program) (Y : Outside) (u : Sum) (k first : ℕ) (but : ℕ → Bool) : Prop := ∃ φ : List W → List W,
  (∀ m args x, P.Loaded m → Sym.Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Edge.Call P Y u.name args m (u.Gives m args (φ x))) ∧
  ∀ x x', (∀ i, k ≤ i → x.getD i 0 = x'.getD i 0) → (φ x).getLast? = (φ x').getLast? → Equally first but (φ x) (φ x')

variable {F : Calls}

omit rt in
theorem blind_eval {k g a} {x x' : List W} (wf : wfBody g.nIn g.body = true) (s : ∀ i, k ≤ i → x.getD i 0 = x'.getD i 0) (h : blind k g a = true) :
    a.eval (g.nodes F.fn x) = a.eval (g.nodes F.fn x') := by
  have r := reached_step (F := F) (σ := g.nodes F.fn x) (τ := g.nodes F.fn x') g.body ((Array.range g.nIn).map (· < k)) (fun i hi => by
    by_cases d : i < g.nIn
    · rw [Fn.nodes_in F g x i d, Fn.nodes_in F g x' i d]; exact s i (by simpa [Array.getD, d] using hi)
    · simp [Array.getD, d] at hi) (by simpa using g.nodes_sat F x wf) (by simpa using g.nodes_sat F x' wf)
  cases a with
  | c _ => rfl
  | n i => exact r i (by simpa [blind, reached] using h)

def OnWay (F : Calls) (g : Fn) (π : List Bool) (x : List W) : Prop := ∀ i b, π[i]? = some b → ((g.eval F x).getD i 0 ≠ 0 ↔ b = true)

omit rt in
theorem on_snoc {g π b x} : OnWay F g (π ++ [b]) x ↔ OnWay F g π x ∧ ((g.eval F x).getD π.length 0 ≠ 0 ↔ b = true) := by
  refine ⟨fun h => ⟨fun i c e => h i c (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e), h _ _ (by simp)⟩, fun h i c e => ?_⟩
  rcases Nat.lt_or_ge i π.length with l | l
  · exact h.1 i c (by rwa [List.getElem?_append_left l] at e)
  · have := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : i = π.length := by simp at this; omega
    obtain rfl : b = c := by simpa using e
    exact h.2

omit rt in
theorem eval_getD {g : Fn} {x i} (h : i < g.outs.length) : (g.eval F x).getD i 0 = (g.outs.getD i (.c 0)).eval (g.nodes F.fn x) := by
  simp [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

omit rt in
theorem spanned_sound {fn l k first but} {Q : List W → List W → Prop} (hf : ∀ π g x, fn π = some g → OnWay F g π x → Q x ((g.eval F x).drop π.length)) :
    ∀ n π a, spanned fn l k first but n π = some a → wfBody a.nIn a.body = true ∧ π.length < a.outs.length ∧ ∃ φ : List W → List W, (∀ x, OnWay F a π x → Q x (φ x)) ∧
      (∀ x x', (∀ i, k ≤ i → x.getD i 0 = x'.getD i 0) → OnWay F a π x → OnWay F a π x' → (φ x).getLast? = (φ x').getLast? → Equally first but (φ x) (φ x')) ∧
      (l.contains π = true → ∀ v, finalWord a = some v → ∀ x, (φ x).getLast? = some v)
  | 0, _, _, h => by cases h
  | n + 1, π, a, h => by
    unfold spanned at h
    split at h
    · simp only [Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨e, ⟨wf, lt⟩, c⟩ := h
      refine ⟨wf, lt, fun x => (a.eval F x).drop π.length, fun x => hf π a x e, fun x x' s _ _ _ j hj l => ?_, fun _ v hv x => ?_⟩
      · have l : π.length + (first + j) + 1 < a.outs.length := by simp [Fn.eval] at l; omega
        have d (y : List W) : (y.drop π.length).getD (first + j) 0 = y.getD (π.length + (first + j)) 0 := by simp [List.getD_eq_getElem?_getD]
        rw [d, d, eval_getD (by omega), eval_getD (by omega)]
        have := c (a.outs.getD (π.length + (first + j)) (.c 0), j) (List.mem_zipIdx_iff_getElem?.2 (by
          simp [List.getElem?_dropLast, Nat.add_assoc, show π.length + (first + j) < a.outs.length - 1 by omega, show π.length + (first + j) < a.outs.length by omega]))
        exact blind_eval wf s (by simpa [hj] using this)
      · unfold finalWord at hv
        split at hv <;> cases hv
        rename_i q
        rw [List.getLast?_drop, if_neg (by simp [Fn.eval]; omega)]
        simp [Fn.eval, List.getLast?_map, q, Atom.eval]
    · rename_i out
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a', ea, b, eb, h⟩ := h
      split at h <;> cases h
      rename_i c
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists, bne_iff_ne] at c
      obtain ⟨wf, la, φ, a1, a2, a3⟩ := spanned_sound hf n _ _ ea
      obtain ⟨-, -, ψ, b1, b2, b3⟩ := spanned_sound hf n _ _ eb
      simp only [List.length_append, List.length_singleton] at la
      have same (x i) (hi : i ≤ π.length) : (a.eval F x).getD i 0 = (b.eval F x).getD i 0 := by
        have := congrArg (·.getD i 0) (sameFn_sound (F := F) (fun _ _ h => by simp at h) c.1 x)
        simpa [firsts, Fn.eval, Fn.nodes, List.map_take, List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_succ_of_le hi] using this
      have yes {x} (o : OnWay F a π x) (t : (a.eval F x).getD π.length 0 ≠ 0) : OnWay F a (π ++ [true]) x := on_snoc.2 ⟨o, by simp only [iff_true]; exact t⟩
      have no {x} (o : OnWay F a π x) (t : ¬ (a.eval F x).getD π.length 0 ≠ 0) : OnWay F b (π ++ [false]) x :=
        on_snoc.2 ⟨fun i c e => same x i (List.getElem?_eq_some_iff.1 e).1.le ▸ o i c e, by rw [← same x _ le_rfl]; simpa using t⟩
      refine ⟨wf, by omega, fun x => if (a.eval F x).getD π.length 0 ≠ 0 then φ x else ψ x, fun x o => ?_, fun x x' s o o' e => ?_, fun q => absurd q out⟩
      · dsimp only; split
        exacts [a1 x (yes o ‹_›), b1 x (no o ‹_›)]
      · have clash {y y'} (s : ∀ i, k ≤ i → y.getD i 0 = y'.getD i 0) (t : (a.eval F y).getD π.length 0 ≠ 0) (t' : ¬ (a.eval F y').getD π.length 0 ≠ 0) (e : (φ y).getLast? = (ψ y').getLast?) : False := by
          rcases c.2 with q | ⟨⟨⟨⟨p1, p2⟩, v, hv⟩, w, hw⟩, ne⟩
          · rw [eval_getD (by omega)] at t t'; exact t' (blind_eval wf s q ▸ t)
          · rw [a3 p1 v hv, b3 p2 w hw] at e; exact ne (by rw [hv, hw, e])
        dsimp only at e ⊢
        by_cases t : (a.eval F x).getD π.length 0 ≠ 0 <;> by_cases t' : (a.eval F x').getD π.length 0 ≠ 0 <;> simp only [t, t', if_true, if_false, not_false_eq_true, ne_eq] at e ⊢
        · exact a2 x x' s (yes o t) (yes o' t') e
        · exact (clash s t t' e).elim
        · exact (clash (fun i h => (s i h).symm) t' t e.symm).elim
        · exact b2 x x' s (no o t) (no o' t') e

omit rt in
theorem left_sound {P Y D sums a n but} (t : ∀ i x, F.pre i x) (hs : ∀ v ∈ sums, v.Holds P Y F) (c : leftOk P D sums a n but = true) :
    Forgets P Y (entry D a n true) 27 (cellsOf (outBytes D.form.size a)) but := by
  simp only [leftOk, List.any_eq_true, Option.isSome_iff_exists] at c
  obtain ⟨l, -, g, e⟩ := c
  obtain ⟨-, -, φ, h1, h2, -⟩ := spanned_sound (F := F) (Q := fun x y => ∀ m args, P.Loaded m → Sym.Ins m (entry D a n true).objs (entry D a n true).params args x →
      ((entry D a n true).params.zip args).Pairwise (PairOk (entry D a n true)) → Edge.Call P Y (entry D a n true).name args m ((entry D a n true).Gives m args y))
    (fun π g x e o m args ld I pw => pathFn_sound t rules_ok hs e ld I pw fun z hz => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      obtain ⟨p, q⟩ := List.getElem?_zip_eq_some.1 hi
      simpa [List.getD_eq_getElem?_getD, p] using o i _ q) _ _ _ e
  exact ⟨φ, fun m args x => h1 x nofun m args, fun x x' s => h2 x x' s nofun nofun⟩

/-- No word of the work area depends on d, k and the digest. -/
def textForgets (P : Program) (D : Dump) (T : Table) (jobs : List Job) (a n : ℕ) : Bool := unitsOk P T jobs && leftOk P D (jobs.map (·.sum)) a n fun _ => false

omit rt in
theorem forgets_text {P D T jobs a n} (c : textForgets P D T jobs a n = true) (Y) : Forgets P Y (entry D a n true) 27 (cellsOf (outBytes D.form.size a)) fun _ => false := by
  simp only [textForgets, Bool.and_eq_true] at c
  obtain ⟨F, t, -, hs⟩ := units_sound c.1
  exact left_sound t (hs Y) c.2

/-- The same over the assembly, but for the memory of the machine, which begins at word first of what is shown. -/
def overForgets (P : Program) (D : Dump) (T : Table) (aids : List Fn) (jobs : List Job) (first a n : ℕ) : Bool :=
  let r := T.length + aids.length
  n ≤ D.form.size && unitsOk P (T ++ aids.map some ++ machines D n r) jobs && (outsides D n r).all (fun u => (P.funcs.lookup u.name).isNone) && (used n).all (lowRun D) &&
    leftOk P D (jobs.map (·.sum) ++ outsides D n r) a n fun j => first ≤ j && j < first + memoryWords

theorem forgets_over {C : Curve} {D : Dump} {X : Format C.p} {R : C.S} {P T aids jobs first a n Y f J control} (c : overForgets P D T aids jobs first a n = true) (O : Obeys Y C D R X f) (Lv : Leaves Y D J control) :
    Forgets P Y (entry D a n true) 27 (cellsOf (outBytes D.form.size a)) fun j => first ≤ j && j < first + memoryWords := by
  simp only [overForgets, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
  obtain ⟨F, t, -, -, -, hs, -⟩ := world c.1.1.1.1 rfl c.1.1.1.2 c.1.1.2 c.1.2 O Lv
  exact left_sound t hs c.2

end NistP.Small.Text
