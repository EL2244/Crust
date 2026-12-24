import Sylvanite.Spec.Lemmas.Math.Quantum.AlgDefs
/-!
Reductions as quantum algorithms. A game on the compressed oracle is compiled to a short list of
operations `COp` on the register `W × Db`, and each of them is an instrument or one query to the
oracle that is not compressed.
-/
open ENNReal Matrix
namespace Sylvanite
set_option linter.unusedSectionVars false

/-- `sim` with handlers that may abort. -/
def Comp.simE {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type}
    (h : ∀ q, σ → Comp Q' R' (Option (R q × σ))) : Comp Q R α → σ → Comp Q' R' (Option (α × σ))
  | .pure a, s => .pure (some (a, s))
  | .query q k, s => (h q s).bind fun o => o.elim (.pure none) fun o => (k o.1).simE h o.2
  | .sample p k, s => .sample p fun b => (k b).simE h s

namespace Quantum

/-- Operators that preserve the total weight, as an instrument. -/
noncomputable def Instr.ofLin {B β : Type} [Fintype B] [DecidableEq B] [Fintype β] (K : β → Lin B)
    (h : ∀ ψ, ∑ b, nsq (K b ψ) = nsq ψ) : Instr B where
  n := Fintype.card β
  K j := LinearMap.toMatrix' (K ((Fintype.equivFin β).symm j))
  sum := ((Fintype.equivFin β).symm.sum_comp fun b =>
    (LinearMap.toMatrix' (K b))ᴴ * LinearMap.toMatrix' (K b)).trans (sum_conj_mul_of_nsq K h)

variable {Q Q₂ Y β : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}

/-- Runs the instrument of `K` and returns the index. -/
noncomputable def perform {M : Reg Q₂} {γ : Type} [Fintype γ] (K : γ → Lin M.W)
    (h : ∀ ψ, ∑ b, nsq (K b ψ) = nsq ψ) : Prog R₂ M Y RY γ :=
  .query (.inl (.act (.ofLin K h))) fun j => .pure ((Fintype.equivFin γ).symm j)

/-- A query that reads the compressed oracle `R`, the other oracle `R₂` at `rgt`, or neither. -/
structure Mixed (R : Q → Type) (M : Reg Q) (R₂ : Q₂ → Type) (D₂ : Finset Q₂) where
  q : (∀ c, R₂ c) → Query R M
  rgt : M.W → Option Q₂
  same : ∀ H H', (q H).at' = (q H').at'
  dom : ∀ w c, rgt w = some c → c ∈ D₂
  reads : ∀ G H H' w, (∀ c, rgt w = some c → H c = H' c) → (q H).σ G w = (q H').σ G w
  keeps : ∀ G H w, rgt ((q H).σ G w) = rgt w

/-- A query to `R` alone. -/
def Mixed.ofQuery {M : Reg Q} {D₂ : Finset Q₂} (q : Query R M) : Mixed R M R₂ D₂ where
  q _ := q
  rgt _ := none
  same _ _ := rfl
  dom _ _ h := by cases h
  reads _ _ _ _ _ := rfl
  keeps _ _ _ := rfl

/-- A query to the sum of the two oracles. -/
def Mixed.ofSum {M : Reg (Q ⊕ Q₂)} (q : Query (SumR R R₂) M) : Mixed R M.left R₂ M.D.toRight where
  q := q.left
  rgt w := (q.at' w).bind Sum.getRight?
  same _ _ := rfl
  dom w c h := by
    rcases e : q.at' w with _ | c' | c' <;> simp [e] at h
    subst h; simpa using q.dom w _ e
  reads G H H' w h := q.reads _ _ w fun c e => by
    rcases c with c | c
    · rfl
    · exact h c (by simp [e])
  keeps G H w := by simp only [Query.left]; rw [q.keeps]

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)]

variable (R) in
/-- The adversary's register with the database, querying a second oracle on `D₂`. -/
@[reducible] noncomputable def Reg.withDb (M : Reg Q) (D₂ : Finset Q₂) : Reg Q₂ where
  W := Bas R M
  dec := Classical.decEq _
  D := D₂
  init := ⟨start R M, sum_sq_start M⟩

variable {M : Reg Q} {D₂ : Finset Q₂}

/-- A fixed function, for queries that do not read the second oracle. -/
noncomputable def Mixed.any (m : Mixed R M R₂ D₂) : Query R M := m.q fun _ => Classical.arbitrary _

/-- The query controlled by the view, as a query to the second oracle. -/
noncomputable def Mixed.mid (m : Mixed R M R₂ D₂) (L : Log Q R) : Query R₂ (M.withDb R D₂) where
  at' b := m.rgt b.1
  σ H := Equiv.prodCongrLeft fun db => (m.q H).σ (view L db).total
  dom b := m.dom b.1
  reads _ _ _ h := Prod.ext (m.reads _ _ _ _ h) rfl
  keeps _ _ := m.keeps _ _ _

variable (R M R₂ D₂ β) in
/-- The operations of a reduction. -/
inductive COp
  /-- An instrument of the adversary, on its own register. -/
  | act (I : Instr M.W)
  /-- The reflection on the database entry that the query reads. -/
  | swap (L : Log Q R) (m : Mixed R M R₂ D₂)
  /-- The adversary's query circuit, fed from the table or the database. -/
  | ctrl (L : Log Q R) (m : Mixed R M R₂ D₂)
  /-- The same with one query to the second oracle. -/
  | oracle (L : Log Q R) (m : Mixed R M R₂ D₂)
  /-- Decompresses, measures and clears one entry. -/
  | read (x : M.D)
  /-- Measures a function of the view. -/
  | meas (g : Part R → β) (L : Log Q R)

abbrev COpR : COp β R R₂ M D₂ → Type
  | .act I => Fin I.n
  | .swap .. => Unit
  | .ctrl .. => Unit
  | .oracle .. => Unit
  | .read x => Option (R x)
  | .meas .. => β

/-- The Kraus operators of a read; `none` finds `⊥`. -/
noncomputable def readKraus (x : M.D) : Option (R x) → Lin (Bas R M)
  | none => proj (fun b => b.2 x = none) ∘ₗ swap x
  | some r => take x r ∘ₗ swap x

theorem nsq_readKraus (x : M.D) (ψ : Vec (Bas R M)) : ∑ o, nsq (readKraus x o ψ) = nsq ψ := by
  rw [Fintype.sum_option, add_comm, ← nsq_swap x ψ]
  have := wsq_take x (m := fun _ => 1) (fun _ _ => rfl) (swap x ψ)
  simp only [wsq_one] at this
  exact this

open Classical in
/-- Each operation as an instrument on `W × Db`, or one query. -/
noncomputable def COp.run : ∀ o : COp β R R₂ M D₂, Prog R₂ (M.withDb R D₂) Y RY (COpR o)
  | .act I => perform (fun j => onW (I.K j)) (nsq_onW I)
  | .swap L m => perform (fun _ => swapAt L m.any) fun ψ => by simp [nsq_swapAt]
  | .ctrl L m => perform (fun _ => Quantum.ctrl L m.any) fun ψ => by simp [nsq_ctrl]
  | .oracle L m => Comp.ask (Q := Op R₂ _ ⊕ Y) (R := SumR OpR RY) (.inl (.query (m.mid L)))
  | .read x => perform (readKraus x) (nsq_readKraus x)
  | .meas g L => Subtype.val <$> perform _ (nsq_meas g L)

/-- Programs of these operations and further calls `Y`. -/
abbrev CProg (β : Type) (R : Q → Type) (R₂ : Q₂ → Type) (M : Reg Q) (D₂ : Finset Q₂) (Y : Type)
    (RY : Y → Type) := Comp (COp β R R₂ M D₂ ⊕ Y) (SumR COpR RY)

def cop (o : COp β R R₂ M D₂) : CProg β R R₂ M D₂ Y RY (COpR o) :=
  Comp.ask (Q := COp β R R₂ M D₂ ⊕ Y) (R := SumR COpR RY) (.inl o)

/-- The quantum program. -/
noncomputable def CProg.run {α : Type} (c : CProg β R R₂ M D₂ Y RY α) :
    Prog R₂ (M.withDb R D₂) Y RY α :=
  c.subst fun
    | .inl o => o.run
    | .inr y => Comp.ask (Q := Op R₂ _ ⊕ Y) (R := SumR OpR RY) (.inr y)

open Classical in
noncomputable def Mixed.compile (m : Mixed R M R₂ D₂) (L : Log Q R) :
    CProg β R R₂ M D₂ Y RY Unit := do
  cop (.swap L m)
  if ∀ w, m.rgt w = none then cop (.ctrl L m) else cop (.oracle L m)
  cop (.swap L m)

/-- Reads and programming; `none` aborts. -/
noncomputable def AP.compile : ∀ x : AP R, Log Q R →
    CProg β R R₂ M D₂ Y RY (Option (APR x × Log Q R))
  | .ask q, L =>
    match L.get q with
    | some r => pure (some (r, L))
    | none => Option.map (fun r => (r, ⟨q, r⟩ :: L)) <$>
      if h : q ∈ M.D then cop (.read ⟨q, h⟩) else some <$> Comp.coin (unif R q)
  | .prog q r, L => pure (some ((), ⟨q, r⟩ :: L))

/-- The calls of a game in which all of `R` is compressed. -/
noncomputable def compile : ∀ x : ((Op R M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y, Log Q R →
    CProg β R R₂ M D₂ Y RY (Option (SumR (SumR (SumR OpR APR) fun _ => β) RY x × Log Q R))
  | .inl (.inl (.inl (.act I))), L => (fun j => some (j, L)) <$> cop (.act I)
  | .inl (.inl (.inl (.query q))), L => (fun j => some (j, L)) <$> (Mixed.ofQuery q).compile L
  | .inl (.inl (.inr x)), L => x.compile L
  | .inl (.inr g), L => (fun j => some (j, L)) <$> cop (.meas g L)
  | .inr y, L => (fun j => some (j, L)) <$>
      Comp.ask (Q := COp β R R₂ M D₂ ⊕ Y) (R := SumR COpR RY) (.inr y)

/-- The calls of a game over two oracles, of which the left one is compressed. -/
noncomputable def compile₁ {M : Reg (Q ⊕ Q₂)} :
    ∀ x : ((Op (SumR R R₂) M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y, Log Q R →
    CProg β R R₂ M.left M.D.toRight Y RY
      (Option (SumR (SumR (SumR OpR APR) fun _ => β) RY x × Log Q R))
  | .inl (.inl (.inl (.act I))), L => (fun j => some (j, L)) <$> cop (.act (M := M.left) I)
  | .inl (.inl (.inl (.query q))), L => (fun j => some (j, L)) <$> (Mixed.ofSum q).compile L
  | .inl (.inl (.inr x)), L => x.compile L
  | .inl (.inr g), L => (fun j => some (j, L)) <$> cop (.meas g L)
  | .inr y, L => (fun j => some (j, L)) <$>
      Comp.ask (Q := COp β R R₂ M.left M.D.toRight ⊕ Y) (R := SumR COpR RY) (.inr y)

end Quantum
end Sylvanite
