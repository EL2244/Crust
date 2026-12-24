import NistP.Scalar.RecodeThm

/-!
# Chains of doublings and additions: from integers to an implementation

An implementation has states `S` (an accumulator) and entries `E` (points that are added), related to
group elements by `Rep` and `RepE`.  Its operations need to be right only where they are not
exceptional.  If the chain on integers meets no exception modulo the order of `P`, the
implementation ends in a state that represents the right multiple of `P`.

Many fast formulas give the negative of the double or of the sum; the flags `negDbl`, `negAdd` and
`negDblAdd` say so, and the entries are then supplied with the sign that the accumulator has.

The theorems take the operations as hypotheses; `WindowInstance` meets them with formulas on coordinates.
-/
namespace NistP

/-- The step is not exceptional at the multiple `a` of a point of order `n`. -/
def Op.Ok (n : ℕ) (a : ℤ) : Op ℤ → Prop
  | .dbl => NzMod n a
  | .add d => AddOkZ n a d
  | .dblAdd d => DblAddOkZ n a d

/-- No step of the chain that starts at `a` is exceptional. -/
def ChainOk (n : ℕ) : ℤ → List (Op ℤ) → Prop
  | _, [] => True
  | a, o :: os => o.Ok n a ∧ ChainOk n (o.val a) os

instance (n : ℕ) (a : ℤ) (o : Op ℤ) : Decidable (o.Ok n a) := by
  cases o <;> unfold Op.Ok <;> infer_instance

instance decChainOk (n : ℕ) : ∀ (os : List (Op ℤ)) (a : ℤ), Decidable (ChainOk n a os)
  | [], _ => isTrue trivial
  | o :: os, a => have := decChainOk n os (o.val a); by unfold ChainOk; infer_instance

theorem chainOk_append {n : ℕ} {a : ℤ} {l₁ l₂ : List (Op ℤ)} :
    ChainOk n a (l₁ ++ l₂) ↔ ChainOk n a l₁ ∧ ChainOk n (l₁.foldl Op.val a) l₂ := by
  induction l₁ generalizing a with
  | nil => simp [ChainOk]
  | cons o os ih => simp [ChainOk, ih, and_assoc]

theorem foldl_replicate_dbl (w : ℕ) (a : ℤ) :
    (List.replicate w (Op.dbl : Op ℤ)).foldl Op.val a = 2 ^ w * a := by
  induction w generalizing a with
  | zero => simp
  | succ w ih => rw [List.replicate_succ, List.foldl_cons, ih, Op.val]; ring

theorem chainOk_replicate_dbl {n : ℕ} (hn : n % 2 = 1) (w : ℕ) {a : ℤ} (h : NzMod n a) :
    ChainOk n a (List.replicate w .dbl) := by
  induction w generalizing a with
  | zero => trivial
  | succ w ih => exact ⟨h, ih (h.two_mul hn)⟩

/-- An implementation of the three steps, right where they are not exceptional.  `RepE` is for the entries of
additions and `RepF` for those of steps `2 R + T`; an implementation that lacks one of the two steps takes
the empty relation there and any function for the step. -/
structure PointChain (G : Type*) [AddCommGroup G] (S E : Type*) where
  Rep : S → G → Prop
  RepE : E → G → Prop
  RepF : E → G → Prop
  dbl : S → S
  add : S → E → S
  dblAdd : S → E → S
  negDbl : Bool
  negAdd : Bool
  negDblAdd : Bool
  dbl_rep : ∀ {s A}, Rep s A → A ≠ 0 → Rep (dbl s) (sgn negDbl • (A + A))
  add_rep : ∀ {s e A B}, Rep s A → RepE e B → AddOk A B → Rep (add s e) (sgn negAdd • (A + B))
  dblAdd_rep : ∀ {s e A B}, Rep s A → RepF e B → DblAddOk A B →
    Rep (dblAdd s e) (sgn negDblAdd • (A + A + B))

namespace PointChain
variable {G : Type*} [AddCommGroup G] {S E : Type*} (c : PointChain G S E)

def step (s : S) : Op E → S
  | .dbl => c.dbl s
  | .add e => c.add s e
  | .dblAdd e => c.dblAdd s e

/-- The sign of the accumulator after a step. -/
def turn {α : Type*} (τ : Bool) : Op α → Bool
  | .dbl => τ ^^ c.negDbl
  | .add _ => τ ^^ c.negAdd
  | .dblAdd _ => τ ^^ c.negDblAdd

/-- The program `es` follows the integer chain `os`, and each entry represents its digit times `P` with
the sign `τ` that the accumulator has at that step. -/
def Follows (P : G) : Bool → List (Op E) → List (Op ℤ) → Prop
  | _, [], [] => True
  | τ, .dbl :: es, .dbl :: os => Follows P (τ ^^ c.negDbl) es os
  | τ, .add e :: es, .add d :: os => c.RepE e ((sgn τ * d) • P) ∧ Follows P (τ ^^ c.negAdd) es os
  | τ, .dblAdd e :: es, .dblAdd d :: os =>
    c.RepF e ((sgn τ * d) • P) ∧ Follows P (τ ^^ c.negDblAdd) es os
  | _, _, _ => False

/-- STATUS: Loop theorem.  If a relation between states and points is kept by doubling on finite points
and by additions on non-exceptional pairs, and the chain on integers meets no exception modulo the order
of `P`, then the program ends in a state that represents the chain's value times `P` (with the sign
that the steps have turned). -/
theorem run {P : G} {n : ℕ} (hP : addOrderOf P = n) :
    ∀ (os : List (Op ℤ)) (es : List (Op E)) (τ : Bool) (a : ℤ) (s : S),
      ChainOk n a os → c.Follows P τ es os → c.Rep s ((sgn τ * a) • P) →
      c.Rep (es.foldl c.step s) ((sgn (os.foldl c.turn τ) * os.foldl Op.val a) • P)
  | [], [], _, _, _, _, _, h => h
  | [], o :: _, _, _, _, _, hf, _ => by cases o <;> exact hf.elim
  | _ :: _, [], _, _, _, _, hf, _ => hf.elim
  | o :: os, e :: es, τ, a, s, hok, hf, h => by
    cases o <;> cases e <;> try exact hf.elim
    · refine run hP os es _ _ _ hok.2 hf ?_
      have := c.dbl_rep h ((nzMod_iff hP _).1 (NzMod.sgn_mul hok.1 τ))
      rw [← add_smul, smul_smul] at this
      refine (congrArg₂ c.Rep rfl (congrArg (· • P) ?_)).mp this
      simp only [Op.val, PointChain.turn, sgn_xor]; ring
    · refine run hP os es _ _ _ hok.2 hf.2 ?_
      have := c.add_rep h hf.1 ((addOkZ_iff hP _ _).1 (AddOkZ.sgn_mul hok.1 τ τ))
      rw [← add_smul, smul_smul] at this
      refine (congrArg₂ c.Rep rfl (congrArg (· • P) ?_)).mp this
      simp only [Op.val, PointChain.turn, sgn_xor]; ring
    · refine run hP os es _ _ _ hok.2 hf.2 ?_
      have := c.dblAdd_rep h hf.1 ((dblAddOkZ_iff hP _ _).1 (DblAddOkZ.sgn_mul hok.1 τ))
      rw [← add_smul, ← add_smul, smul_smul] at this
      refine (congrArg₂ c.Rep rfl (congrArg (· • P) ?_)).mp this
      simp only [Op.val, PointChain.turn, sgn_xor]; ring

/-- The program that follows an integer chain, with entries from a table lookup `ent τ d`. -/
def dress (ent : Bool → ℤ → E) : Bool → List (Op ℤ) → List (Op E)
  | _, [] => []
  | τ, .dbl :: os => .dbl :: dress ent (τ ^^ c.negDbl) os
  | τ, .add d :: os => .add (ent τ d) :: dress ent (τ ^^ c.negAdd) os
  | τ, .dblAdd d :: os => .dblAdd (ent τ d) :: dress ent (τ ^^ c.negDblAdd) os

theorem follows_dress {P : G} {ent : Bool → ℤ → E} : ∀ (os : List (Op ℤ)) (τ : Bool),
    (∀ τ d, .add d ∈ os → c.RepE (ent τ d) ((sgn τ * d) • P)) →
    (∀ τ d, .dblAdd d ∈ os → c.RepF (ent τ d) ((sgn τ * d) • P)) →
    c.Follows P τ (c.dress ent τ os) os
  | [], _, _, _ => trivial
  | .dbl :: os, _, h, h' => follows_dress os _ (fun τ d hd => h τ d (List.mem_cons_of_mem _ hd))
      fun τ d hd => h' τ d (List.mem_cons_of_mem _ hd)
  | .add d :: os, τ, h, h' => ⟨h τ d (by simp), follows_dress os _
      (fun τ d hd => h τ d (List.mem_cons_of_mem _ hd))
      fun τ d hd => h' τ d (List.mem_cons_of_mem _ hd)⟩
  | .dblAdd d :: os, τ, h, h' => ⟨h' τ d (by simp), follows_dress os _
      (fun τ d hd => h τ d (List.mem_cons_of_mem _ hd))
      fun τ d hd => h' τ d (List.mem_cons_of_mem _ hd)⟩

theorem turn_replicate_dbl (w : ℕ) (τ : Bool) :
    (List.replicate w (Op.dbl : Op ℤ)).foldl c.turn τ = (τ ^^ (c.negDbl && decide (w % 2 = 1))) := by
  induction w generalizing τ with
  | zero => simp
  | succ w ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, turn]
    have : decide ((w + 1) % 2 = 1) = !decide (w % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one w with h | h <;> simp [Nat.add_mod, h]
    rw [this]
    cases τ <;> cases c.negDbl <;> cases decide (w % 2 = 1) <;> rfl

/-- STATUS: The sign after a list of windows: turned once for each doubling that negates and once for each
addition that negates. -/
theorem turn_oddOps (K : ℕ) : ∀ (ws : List ℕ) (τ : Bool), (oddOps K ws).foldl c.turn τ =
    (τ ^^ (c.negDbl && decide (ws.sum % 2 = 1)) ^^ (c.negAdd && decide (ws.length % 2 = 1)))
  | [], τ => by simp [oddOps]
  | w :: ws, τ => by
    rw [oddOps, List.foldl_append, turn_replicate_dbl, List.foldl_cons, turn_oddOps K ws, turn,
      List.sum_cons, List.length_cons]
    have h1 : decide ((w + ws.sum) % 2 = 1) = (decide (w % 2 = 1) ^^ decide (ws.sum % 2 = 1)) := by
      rcases Nat.mod_two_eq_zero_or_one w with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one ws.sum with h' | h' <;> simp [Nat.add_mod, h, h']
    have h2 : decide ((ws.length + 1) % 2 = 1) = !decide (ws.length % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one ws.length with h | h <;> simp [Nat.add_mod, h]
    rw [h1, h2]
    cases τ <;> cases c.negDbl <;> cases c.negAdd <;> cases decide (w % 2 = 1) <;>
      cases decide (ws.sum % 2 = 1) <;> cases decide (ws.length % 2 = 1) <;> rfl

end PointChain

/-- The group itself is an implementation (the hypotheses of `PointChain` can be met). -/
example (G : Type*) [AddCommGroup G] : PointChain G G G where
  Rep := Eq
  RepE := Eq
  RepF := Eq
  dbl A := -(A + A)
  add A B := A + B
  dblAdd A B := A + A + B
  negDbl := true
  negAdd := false
  negDblAdd := false
  dbl_rep := by rintro _ _ rfl _; simp [sgn]
  add_rep := by rintro _ _ _ _ rfl rfl _; simp [sgn]
  dblAdd_rep := by rintro _ _ _ _ rfl rfl _; simp [sgn]

/-- What step `i` of an implementation has to do, with a relation that may differ from step to step. -/
def Op.Impl {G S : Type*} [AddCommGroup G] (Rep : ℕ → S → G → Prop) (st : ℕ → S) (P : G) (i : ℕ) :
    Op ℤ → Prop
  | .dbl => ∀ A, Rep i (st i) A → A ≠ 0 → Rep (i + 1) (st (i + 1)) (A + A)
  | .add d => ∀ A, Rep i (st i) A → AddOk A (d • P) → Rep (i + 1) (st (i + 1)) (A + d • P)
  | .dblAdd d => ∀ A, Rep i (st i) A → DblAddOk A (d • P) → Rep (i + 1) (st (i + 1)) (A + A + d • P)

/-- STATUS: The loop theorem for a sequence of states and a relation that may depend on the step (signs,
formats, a last doubling that omits what only a further doubling needs): if each step is right where it is
not exceptional and the integer chain meets no exception, the last state represents the chain's value
times `P`. -/
theorem chain_trace {G S : Type*} [AddCommGroup G] {P : G} {n : ℕ} (hP : addOrderOf P = n)
    (Rep : ℕ → S → G → Prop) (st : ℕ → S) : ∀ (os : List (Op ℤ)) (i : ℕ) (a : ℤ), ChainOk n a os →
      (∀ j (o : Op ℤ), os[j]? = some o → o.Impl Rep st P (i + j)) → Rep i (st i) (a • P) →
      Rep (i + os.length) (st (i + os.length)) (os.foldl Op.val a • P)
  | [], _, _, _, _, h => h
  | o :: os, i, a, hok, himp, h => by
    rw [List.length_cons, Nat.add_comm os.length, ← Nat.add_assoc, List.foldl_cons]
    refine chain_trace hP Rep st os (i + 1) _ hok.2
      (fun j o' hj => by rw [Nat.add_assoc, Nat.add_comm 1]; exact himp (j + 1) o' hj) ?_
    have h0 := himp 0 o rfl
    cases o with
    | dbl => simpa [Op.val, two_mul, add_smul] using h0 _ h ((nzMod_iff hP _).1 hok.1)
    | add d => simpa [Op.val, add_smul] using h0 _ h ((addOkZ_iff hP _ _).1 hok.1)
    | dblAdd d => simpa [Op.val, two_mul, add_smul] using h0 _ h ((dblAddOkZ_iff hP _ _).1 hok.1)

/-- STATUS: Loop theorem for a sequence of states, one for each window, counted down from `m` to `0`.
Let the points `acc i` obey `acc i = 2 ^ (w i) acc (i + 1) + ent i` with none of these doublings and
additions exceptional. If the loop starts at `acc m` and its body is right on non-exceptional input, the
last state represents `acc 0`. The relation may depend on the round (signs, formats). -/
theorem window_loop {G S : Type*} [AddCommGroup G] (Rep : ℕ → S → G → Prop) (st : ℕ → S)
    (acc ent : ℕ → G) (w : ℕ → ℕ) (m : ℕ)
    (hacc : ∀ i < m, acc i = 2 ^ w i • acc (i + 1) + ent i)
    (hdbl : ∀ i < m, ∀ j ≤ w i, 2 ^ j • acc (i + 1) ≠ 0)
    (hadd : ∀ i < m, AddOk (2 ^ w i • acc (i + 1)) (ent i))
    (body : ∀ i < m, ∀ A, Rep (i + 1) (st (i + 1)) A → (∀ j ≤ w i, 2 ^ j • A ≠ 0) →
      AddOk (2 ^ w i • A) (ent i) → Rep i (st i) (2 ^ w i • A + ent i))
    (start : Rep m (st m) (acc m)) : Rep 0 (st 0) (acc 0) := by
  suffices h : ∀ j ≤ m, Rep (m - j) (st (m - j)) (acc (m - j)) by simpa using h m le_rfl
  intro j
  induction j with
  | zero => intro _; exact start
  | succ j ih =>
    intro hj
    have e : m - j = m - (j + 1) + 1 := by omega
    have hi : m - (j + 1) < m := by omega
    have := ih (by omega)
    rw [e] at this
    rw [hacc _ hi]
    exact body _ hi _ this (hdbl _ hi) (hadd _ hi)

end NistP
