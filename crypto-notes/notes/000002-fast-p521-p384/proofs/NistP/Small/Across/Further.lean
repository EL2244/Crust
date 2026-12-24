import NistP.Small.Across.QuietMachine
import NistP.Small.Across.Sound
import NistP.Small.Extra.Over
import NistP.Small.Extra.Quiet
/-! # The crossing for the programs of fastp_extend -/
namespace NistP.Small.Across
variable [Routines]
open Isa Isa.Core Isa.X86
variable {env : Env} {p : Program} {As : List Abi} {entry stack : ℕ} {call : Run → Call} {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {free l : List ℕ} {h : ∀ i ∈ l, i < 100}

/-- With the runs l beside the others -/
@[reducible] def Paces.beside (l : List ℕ) (h : ∀ i ∈ l, i < 100) : Paces := { Paces.low with beyond := l, small := h }

/-- The runs on public data without an output -/
def inner (long : Bool) : List ℕ := if long then extraLong else extraPublics
/-- The programs of fastp_extend; with them the run that reads eight digests -/
@[reducible] def Paces.further (long : Bool) : Paces := .beside (extraSecrets ++ inner long ++ extraOutputs ++ []) (by cases long <;> decide)
@[reducible] def Paces.eights (long : Bool) : Paces := .beside ([98] ++ (extraSecrets ++ inner long ++ extraOutputs ++ [])) (by cases long <;> decide)

theorem Told.of_over {A g f} (h : SettledOver env p A g f) (k : Kept env p A g) : Told env p A g :=
  let ⟨c, v, o, r, st, cut⟩ := h
  ⟨⟨c, f, .of_over v, o, r, cut, fun k _ w hw => by
    have := List.all_eq_true.1 st _ (List.mem_append_right _ (Aeneas.Join.lookup_mem hw))
    cases w <;> simpa [given] using this⟩, k⟩

theorem Assembly.further {l₀ : List ℕ} {h₀ : ∀ i ∈ l₀, i < 100} {h : ∀ i ∈ l ++ l₀, i < 100} (M : @Assembly _ (.beside l₀ h₀) env p As entry stack call C D R X free) (s : @Across.sound (.beside (l ++ l₀) h) D)
    (k : ∀ A ∈ As, ∀ v, ∀ i ∈ l, v ∈ Paces.low.of (D.run i) → let g := call ((D.paced v).run i); Told env p A g ∧ ∃ f, Performs env p A g i f ∧ (∀ x, Computes C (D.paced v) R X i x (f x)) ∧
      (i = 98 ∨ (D.run i).secret = false ∧ (D.run i).out ≠ 0 → Performed env p A g i f)) :
    @Assembly _ (.beside (l ++ l₀) h) env p As entry stack call C D R X free :=
  have r {E : Dump} {i} (hi : i ∈ l) : E.runOf i = E.run i := if_pos (h i (List.mem_append_left _ hi))
  have lt {i v} (hi : i ∈ l) (hv : v ∈ Paces.low.of (D.runOf i)) : v ∈ Paces.low.of (D.run i) := r hi ▸ hv
  have cases {i} (hi : i ∈ l ++ l₀ ++ D.numbers) : i ∈ l ∨ i ∈ l₀ ++ D.numbers := List.mem_append.1 (List.append_assoc .. ▸ hi)
  letI := Paces.beside l₀ h₀
  have ⟨a, b, c, _, d, e, o, z⟩ := M
  @AssemblyAt.mk _ (.beside (l ++ l₀) h) env p As (fun _ => entry) (fun _ _ => stack) call C D R X free a b c s
    (fun A hA v i hi hv => (cases hi).elim (fun hi => let ⟨_, f, a, b, _⟩ := k A hA v i hi (lt hi hv); ⟨f, r hi ▸ a, b⟩) (d A hA v i · hv))
    (fun A hA v i hi hv => (cases hi).elim (fun hi => r hi ▸ (k A hA v i hi (lt hi hv)).1) (e A hA v i · hv))
    (fun A hA v i hi hv s => (List.mem_append.1 hi).elim (fun hi => let ⟨_, f, _, b, c⟩ := k A hA v i hi (lt hi hv); ⟨f, r hi ▸ c (r hi ▸ s), b⟩) (o A hA v i · hv s)) z

omit [Routines] in
theorem run_strided (D : Dump) (n : ℕ) {i} (ne : i ≠ 98) : (D.strided n).runOf i = D.runOf i ∧ (D.strided n).run i = D.run i := by
  have c : (D.strided n).cells = D.cells := by funext x; cases x <;> rfl
  have l (l k) : (D.strided n).places k l = D.places k l := by induction l generalizing k <;> simp only [Dump.places, *]
  have m (i a b j x y z s) : (D.strided n).make i a b j x y z s = D.make i a b j x y z s := by simp only [Dump.make, c, l]; rfl
  have b (j) : (D.strided n).batch j = D.batch j := by unfold Dump.batch; simp only [c, m]; split <;> rfl
  have e : (D.strided n).run i = D.run i := by
    simp only [Dump.run, Dump.plain, Dump.idle, Dump.lift, c, m, b, show (D.strided n).has = D.has from rfl, show (D.strided n).sums = D.sums from rfl]
    split <;> first | rfl | contradiction | (split_ifs <;> rfl)
  exact ⟨by unfold Dump.runOf; rw [e]; rfl, e⟩

theorem computes_strided {n i x y} (ne : i ≠ 98) (h : Computes C D R X i x y) : Computes C (D.strided n) R X i x y := by
  have t : treeOf (α := C.F) (δ := List ℕ) (D.strided n).consts i = treeOf D.consts i := by
    funext S; unfold treeOf Expect.program; split
    · split <;> first | rfl | contradiction
    · rfl
  simpa only [Computes, Dump.givenOf, Dump.wantOf, Dump.refusing, (run_strided D n ne).2, t, Spoilt, Bad, Bad8, show (D.strided n).form = D.form from rfl, show (D.strided n).constant = D.constant from rfl] using h

/-- The length of eight digests matters to run 98 alone. -/
theorem Assembly.strided [Paces] (M : Assembly env p As entry stack call C D R X free) (ne : 98 ∉ reach D) {n} (s : Across.sound (D.strided n)) : Assembly env p As entry stack call C (D.strided n) R X free :=
  have q {i} (hi : i ∈ reach D) : i ≠ 98 := fun e => ne (e ▸ hi)
  have r (v) {i} (hi : i ∈ reach D) : ((D.strided n).paced v).runOf i = (D.paced v).runOf i := (run_strided (D.paced v) n (q hi)).1
  ⟨M.some, M.form, M.deep, s,
    fun A hA v i hi hv => let ⟨f, a, b⟩ := M.serves A hA v i hi ((run_strided D n (q hi)).1 ▸ hv); ⟨f, r v hi ▸ a, fun x => computes_strided (D := D.paced v) (q hi) (b x)⟩,
    fun A hA v i hi hv => r v hi ▸ M.told A hA v i hi ((run_strided D n (q hi)).1 ▸ hv),
    fun A hA v i hi hv s => have hi' : i ∈ reach D := List.mem_append_left _ hi
      let ⟨f, a, b⟩ := M.output A hA v i hi ((run_strided D n (q hi')).1 ▸ hv) ((run_strided D n (q hi')).1 ▸ s); ⟨f, r v hi' ▸ a, fun x => computes_strided (D := D.paced v) (q hi') (b x)⟩,
    M.cleans⟩

omit [Routines] in
theorem Silent.strided [Paces] (S : Silent env p As call D) (ne : 98 ∉ reach D) {n} : Silent env p As call (D.strided n) :=
  have q {i} (hi : i ∈ reach D) : i ≠ 98 := fun e => ne (e ▸ hi)
  ⟨fun A hA v i hi hv s => (show ((D.strided n).paced v).runOf i = _ from (run_strided (D.paced v) n (q hi)).1) ▸ S.wipes A hA v i hi ((run_strided D n (q hi)).1 ▸ hv) ((run_strided D n (q hi)).1 ▸ s),
    fun i hi s => (run_strided D n (q hi)).1 ▸ S.bare i hi ((run_strided D n (q hi)).1 ▸ s)⟩

omit [Routines] in
theorem over_of_valid {A} {g : Call} {c y} (h : Isa.Valid env p c y fun _ => True) (o : g.opens A p.data.length c) (z : g.out = 0) :
    ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] y := by
  obtain ⟨T, v⟩ := h
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  have : apartFrom [p.data.length + 6] c.regions = c.regions := List.filter_eq_self.2 fun r hr => by
    simp only [o.1.1.1.2, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, z, decide_eq_true_eq] at hr
    obtain ⟨hr, lt⟩ := hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at lt ⊢
  exact ⟨T, fun β x s u a _ pre => v β x s u (by rw [this] at a; exact a) pre trivial⟩

/-- And the run that reads eight digests -/
theorem Assembly.eight {h' : ∀ i ∈ [98] ++ l, i < 100} (M : @Assembly _ (.beside l h) env p As entry stack call C D R X free) (s : @Across.sound (.beside ([98] ++ l) h') D)
    (e : paired (D.run 98) = false) (k : ∀ A ∈ As, ∀ v < 16, let g := call ((D.paced v).run 98); Serves8 env p A call C (D.paced v) R X ∧ Kept env p A g ∧ ∃ f, Settled env p A g f) :
    @Assembly _ (.beside ([98] ++ l) h') env p As entry stack call C D R X free := M.further s fun A hA v i hi hv => by
  obtain rfl := List.mem_singleton.1 hi
  obtain ⟨⟨f, ⟨c, w, o, r, u⟩, b⟩, kp, y, a⟩ := k A hA v (low_lt e hv)
  obtain ⟨_, _, _, form, -⟩ := @AssemblyAt.form _ (.beside l h) env p _ _ _ _ _ _ _ _ _ M ((D.paced v).run 98)
  have z : (call ((D.paced v).run 98)).out = 0 := by rw [form]; rfl
  have w := w.elim id fun w => over_of_valid w.1 o z
  exact ⟨.of_settled a z kp, f, ⟨c, .inl w, o, r, by omega⟩, b, fun _ => ⟨c, .of_over w, o, r, fun _ => u le_rfl⟩⟩

theorem Silent.further (S : Silent env p As call D) (m : ∀ i ∈ l, paired (D.run i) = false ∧ ((D.run i).secret → (D.run i).memOut = [] ∧ 119 ∉ (D.run i).memIn))
    (k : ∀ A ∈ As, ∀ v < 16, ∀ i ∈ l, (D.run i).secret → ∃ c y margin, let g := call ((D.paced v).run i)
      Halts env p c y ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ g.wipes A p.data.length margin c) : @Silent (.beside l h) env p As call D :=
  have r {E : Dump} {i} (hi : i ∈ l) : E.runOf i = E.run i := if_pos (h i hi)
  @Silent.mk (.beside l h) env p As call D
    (fun A hA v i hi hv s => (List.mem_append.1 hi).elim (fun hi => r hi ▸ k A hA v (low_lt (r hi ▸ (m i hi).1) hv) i hi (r hi ▸ (Bool.and_eq_true_iff.1 s).1)) (S.wipes A hA v i · hv s))
    fun i hi s => (List.mem_append.1 hi).elim (fun hi => r hi ▸ (m i hi).2 (r hi ▸ (Bool.and_eq_true_iff.1 s).1)) (S.bare i · s)

end NistP.Small.Across
