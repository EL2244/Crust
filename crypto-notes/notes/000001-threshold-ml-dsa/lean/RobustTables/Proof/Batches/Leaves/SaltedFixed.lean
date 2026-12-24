import RobustTables.Proof.Batches.Leaves.Salted

/-! # Salted leaves: the hosts on fixed cells -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Function Classical
open scoped ENNReal
namespace OnFixed
variable {I S M A D Z α β : Type} {V : Z → Type}

section General
variable (g : (z : Z) → V z)
theorem fixed_seq (q : Prog Z V α) (f : α → Prog Z V β) : fixed g (q >>= f) = (fixed g q).bind fun a => fixed g (f a) := by
  induction q with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact ih _
theorem fixed_map (f : α → β) (q : Prog Z V α) : fixed g (f <$> q) = (fixed g q).map f := fixed_seq g q _
theorem fixed_sample (l : PMF α) : fixed g (sample l : Prog Z V α) = l := PMF.bind_pure l
/-- Code with no draw has one value. -/
theorem fixed_plain {q : Prog Z V α} (h : NoDraw q) : ∃ v, fixed g q = .pure v := by
  induction q with
  | ret a => exact ⟨a, rfl⟩
  | draw l k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
end General

variable (g : (c : Z ⊕ I) → Two V (fun _ => S) c)
theorem fixed_lift (q : Prog Z V α) : fixed g (lift q) = fixed (fun z => g (.inl z)) q := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
/-- The salt of an index. -/
def saltAt (i : I) : S := g (.inr i)
/-- The values of the code for messages. -/
def Gives (code : I → A → Prog Z V M) (val : I → A → M) : Prop := ∀ i a, fixed g (lift (code i a)) = .pure (val i a)
theorem gives_exists {code : I → A → Prog Z V M} (h : ∀ i a, NoDraw (code i a)) : ∃ val, Gives g code val := by
  choose val e using fun i a => fixed_plain (fun z => g (.inl z)) (h i a)
  exact ⟨val, fun i a => (fixed_lift g _).trans (e i a)⟩
/-- A logged salt is the true one. -/
def Bad (l : List (I × S)) : Prop := ∃ γ ∈ l, saltAt g γ.1 = γ.2
theorem fixed_anyTrue (l : List (I × S)) : fixed g (anyTrue l) = .pure (Bad g l) := by
  induction l with
  | nil => exact congrArg PMF.pure (by simp [Bad])
  | cons γ l ih =>
    rw [anyTrue, fixed_seq, fixed_map]
    show (PMF.map _ (.pure (saltAt g γ.1))).bind _ = _
    rw [PMF.pure_map, PMF.pure_bind, fixed_seq, ih, PMF.pure_bind]
    exact congrArg PMF.pure (by simp [Bad])

variable [Fintype S] [Nonempty S] [Fintype D] [Nonempty D] (val : I → A → M)
/-- A read of the oracle for leaves. -/
def lookAt (e : Store I S M D) (z : I × S × M) : PMF (D × Store I S M D) := (ro (fun _ => unif D) z e.table).map fun r => (r.1, { e with table := r.2 })
/-- The store with the message and the salt of an index. -/
def formAt (e : Store I S M D) (i : I) (a : A) : Store I S M D := { e with formed := update e.formed i (saltAt g i, val i a) }
/-- The two hosts on fixed cells. -/
def hostAt (late : Bool) : (x : Op I S M A ⊕ Z) → Store I S M D → PMF (Two (Op.Val D) V x × Store I S M D)
  | .inr z, e => .pure (g (.inl z), e)
  | .inl (.ask z), e => (e.set z).elim (lookAt e z) fun d => .pure (d, e)
  | .inl (.note i a), e => .pure ((), if late then e else formAt g val e i a)
  | .inl (.leaf i), e => if late then (unif D).map fun d => (d, { e with leaf := update e.leaf i d }) else lookAt e (i, e.formed i)
  | .inl (.take i a), e => .pure ((), if late then formAt g val e i a else e)
  | .inl (.send i), e => .pure (e.formed i, if late then { e with set := update e.set (i, e.formed i) (some (e.leaf i)) } else e)
/-- The host that hides salts, on fixed cells. -/
def hiddenAt : (x : Op I S M A ⊕ Z) → Store I S M D × Set I × List (I × S) → PMF (Two (Op.Val D) V x × Store I S M D × Set I × List (I × S))
  | .inr z, u => .pure (g (.inl z), u)
  | .inl (.ask z), (e, K, l) => (e.set z).elim ((lookAt e z).map fun r => (r.1, r.2, K, if z.1 ∈ K then l else (z.1, z.2.1) :: l)) fun d => .pure (d, e, K, l)
  | .inl (.note ..), u => .pure ((), u)
  | .inl (.leaf i), (e, u) => (unif D).map fun d => (d, { e with leaf := update e.leaf i d }, u)
  | .inl (.take i a), (e, u) => .pure ((), { e with formed := update e.formed i ((e.formed i).1, val i a) }, u)
  | .inl (.send i), (e, K, l) => .pure ((saltAt g i, (e.formed i).2),
      { e with set := update e.set (i, saltAt g i, (e.formed i).2) (some (e.leaf i)) }, insert i K, l)

variable {g val} {code : I → A → Prog Z V M}
omit [Fintype S] [Nonempty S] in
theorem fixed_look (e : Store I S M D) (z : I × S × M) : fixed g (e.look z) = lookAt e z := by rw [Store.look, fixed_map, fixed_sample, lookAt]
omit [Fintype S] [Nonempty S] [Fintype D] [Nonempty D] in
theorem fixed_form (h : Gives g code val) (e : Store I S M D) (i : I) (a : A) :
    fixed g (e.form (fun i a => lift (code i a)) (fun i => own (V := fun _ => S) i) i a) = .pure ((), formAt g val e i a) := by
  rw [Store.form, fixed_seq, h, PMF.pure_bind]; rfl
omit [Fintype S] [Nonempty S] in
theorem fixed_host (h : Gives g code val) (late : Bool) (x : Op I S M A ⊕ Z) (e : Store I S M D) :
    fixed g (host (fun z => lift (call z)) (fun i a => lift (code i a)) (fun i => own (V := fun _ => S) i) late x e) = hostAt g val late x e := by
  rcases x with (z | ⟨i, a⟩ | i | ⟨i, a⟩ | i) | z
  · simp only [host, hostAt]
    cases e.set z with
    | none => exact fixed_look e z
    | some d => rfl
  · cases late
    · exact fixed_form h e i a
    · rfl
  · cases late
    · exact fixed_look e _
    · exact (fixed_map g _ _).trans (congrArg _ (fixed_sample g _))
  · cases late
    · rfl
    · exact fixed_form h e i a
  · rfl
  · rfl
omit [Fintype S] [Nonempty S] in
theorem fixed_hidden (h : Gives g code val) (x : Op I S M A ⊕ Z) (u : Store I S M D × Set I × List (I × S)) :
    fixed g (hidden (fun z => lift (call z)) (fun i a => lift (code i a)) (fun i => own (V := fun _ => S) i) x u) = hiddenAt g val x u := by
  obtain ⟨e, K, l⟩ := u
  rcases x with (z | ⟨i, a⟩ | i | ⟨i, a⟩ | i) | z
  · simp only [hidden, hiddenAt]
    cases e.set z with
    | none => exact (fixed_map g _ _).trans (congrArg _ (fixed_look e z))
    | some d => rfl
  · rfl
  · exact (fixed_map g _ _).trans (congrArg _ (fixed_sample g _))
  · exact (fixed_map g _ _).trans ((congrArg _ (h i a)).trans (PMF.pure_map _ _))
  · rfl
  · rfl
omit [Fintype S] [Nonempty S] in
theorem fixed_onCells (h : Gives g code val) (e : Store I S M D) (q : Caller I S M A D V Prop) (late : Bool) :
    fixed g (onCells code e q late) = lawWith (hostAt g val late) q e := by
  rw [onCells, fixed_serve]; exact congrArg (lawWith · q e) (funext fun x => funext fun e => fixed_host h late x e)
omit [Fintype S] [Nonempty S] in
theorem fixed_second (h : Gives g code val) (e : Store I S M D) (q : Caller I S M A D V Prop) :
    fixed g (second code e q) = (lawWith (hiddenAt g val) q (e, ∅, [])).map fun r => (r.1, Bad g r.2.2.2) := by
  rw [second, fixed_seq, fixed_serve, PMF.map, funext fun x => funext fun u => fixed_hidden h x u]
  refine congrArg _ (funext fun r => ?_)
  rw [fixed_seq, fixed_anyTrue, PMF.pure_bind]; rfl
end OnFixed

end RobustTables.Batch.Leaves
