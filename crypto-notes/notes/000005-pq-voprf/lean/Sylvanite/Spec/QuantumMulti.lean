import Sylvanite.Spec.QuantumThin
import Sylvanite.Spec.Math.Quantum.TableDefs
/-!
Programs whose queries read one entry of a compressed inner oracle `R₁` and up to `k` values of an
outer oracle `R₂`. The outer values are loaded into `k` slots, used, and unloaded.
-/
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Q₁ Q₂ Y β α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RY : Y → Type}

variable (R₁ R₂) in
/-- A query to `R₁` that depends on `R₂`, in basis state `w` only at the points `p j w`. -/
structure Multi (M : Reg Q₁) (D₂ : Finset Q₂) (k : ℕ) where
  F : (∀ c, R₂ c) → Query R₁ M
  p : Fin k → M.W → Option Q₂
  dom : ∀ j w c, p j w = some c → c ∈ D₂
  at_eq : ∀ H H' w, (∀ j c, p j w = some c → H c = H' c) → (F H).at' w = (F H').at' w
  σ_eq : ∀ H H' w, (∀ j c, p j w = some c → H c = H' c) → ∀ G, (F H).σ G w = (F H').σ G w
  keeps : ∀ H G j w, p j ((F H).σ G w) = p j w

variable (R R₁ R₂) in
/-- How an input `q` is answered: from the inner value at `inner q` and the outer values at
`outer q j`. Where `val` is `none` the query does nothing; `idle` says whether it acts on the basis
states that read no input. -/
structure Overlay (k : ℕ) where
  inner : Q → Option Q₁
  outer : Q → Fin k → Option Q₂
  val : ∀ q, (∀ t, R₁ t) → (∀ c, R₂ c) → Option (R q)
  idle : Bool
  reads : ∀ q G G' H H', (∀ t, inner q = some t → G t = G' t) →
    (∀ j c, outer q j = some c → H c = H' c) → val q G H = val q G' H'

variable {k : ℕ} {D₁ : Finset Q₁} {D₂ : Finset Q₂}

/-- The query with the answers `v`. It is the identity on basis states whose input has no answer,
and acts on those that read no input only if `idle` is set. -/
noncomputable def Query.given [∀ q, Nonempty (R q)] {M : Reg Q} (q : Query R M) (idle : Bool)
    (v : Part R) : Equiv.Perm M.W where
  toFun w := if (q.at' w).elim idle (v · |>.isSome) then q.σ v.total w else w
  invFun w := if (q.at' w).elim idle (v · |>.isSome) then (q.σ v.total).symm w else w
  left_inv w := by by_cases h : (q.at' w).elim idle (v · |>.isSome) <;> simp [h, q.keeps]
  right_inv w := by
    have : q.at' ((q.σ v.total).symm w) = q.at' w := by rw [← q.keeps v.total, Equiv.apply_symm_apply]
    by_cases h : (q.at' w).elim idle (v · |>.isSome) <;> simp [h, this]

theorem Query.at_given [∀ q, Nonempty (R q)] {M : Reg Q} (q : Query R M) (idle v w) :
    q.at' (q.given idle v w) = q.at' w := by
  simp only [given, Equiv.coe_fn_mk]; split_ifs <;> simp [q.keeps]

theorem Query.given_congr [∀ q, Nonempty (R q)] {M : Reg Q} (q : Query R M) (idle) {v v' w}
    (h : ∀ c, q.at' w = some c → v c = v' c) : q.given idle v w = q.given idle v' w := by
  simp only [given, Equiv.coe_fn_mk]
  rw [q.reads v.total v'.total w fun c e => by simp only [Part.total, h c e]]
  cases e : q.at' w with
  | none => rfl
  | some c => simp only [Option.elim_some, h c e]; rfl

/-- `D₁` and `D₂` hold the points that the register can reach. -/
def Overlay.Dom (V : Overlay R R₁ R₂ k) (M : Reg Q) (D₁ : Finset Q₁) (D₂ : Finset Q₂) : Prop :=
  ∀ q ∈ M.D, (∀ t, V.inner q = some t → t ∈ D₁) ∧ ∀ j c, V.outer q j = some c → c ∈ D₂

/-- The adversary's query `q`, answered through `V`. -/
noncomputable def Overlay.multi [∀ q, Nonempty (R q)] {M : Reg Q} (V : Overlay R R₁ R₂ k)
    (hD : V.Dom M D₁ D₂) (q : Query R M) : Multi R₁ R₂ (M.on D₁) D₂ k where
  F H :=
    { at' w := (q.at' w).bind V.inner
      σ G := q.given V.idle fun c => V.val c G H
      dom w t h := by
        obtain ⟨c, e, e'⟩ := Option.bind_eq_some_iff.1 h
        exact (hD c (q.dom w c e)).1 t e'
      reads G G' w h := q.given_congr _ fun c e =>
        V.reads c _ _ _ _ (fun t e' => h t (by simp [e, e'])) fun _ _ _ => rfl
      keeps G w := by rw [q.at_given] }
  p j w := (q.at' w).bind (V.outer · j)
  dom j w c h := by
    obtain ⟨x, e, e'⟩ := Option.bind_eq_some_iff.1 h
    exact (hD x (q.dom w x e)).2 j c e'
  at_eq _ _ _ _ := rfl
  σ_eq H H' w h G := q.given_congr _ fun c e =>
    V.reads c _ _ _ _ (fun _ _ => rfl) fun j x e' => h j x (by simp [e, e'])
  keeps H G j w := by simp only [q.at_given]

variable (β R₁ R₂) in
/-- An instrument of the adversary, a query, a classical read or write of the inner oracle, a
read that returns `none` where the other aborts, and a measurement of the inner oracle. -/
inductive MOp (M : Reg Q₁) (D₂ : Finset Q₂) (k : ℕ)
  | act (I : Instr M.W)
  | query (m : Multi R₁ R₂ M D₂ k)
  | ap (x : AP R₁)
  | peek (q : Q₁)
  | meas (g : Part R₁ → β)

variable {M : Reg Q₁}

abbrev MOpR : MOp β R₁ R₂ M D₂ k → Type
  | .act I => Fin I.n
  | .query _ => Unit
  | .ap x => APR x
  | .peek q => Option (R₁ q)
  | .meas _ => β

variable (β R₁ R₂) in
/-- Programs of these operations and classical calls `Y`, the outer oracle among them. -/
abbrev MProg (M : Reg Q₁) (D₂ : Finset Q₂) (k : ℕ) (Y : Type) (RY : Y → Type) :=
  Comp (MOp β R₁ R₂ M D₂ k ⊕ Y) (SumR MOpR RY)

def MProg.op (o : MOp β R₁ R₂ M D₂ k) : MProg β R₁ R₂ M D₂ k Y RY (MOpR o) :=
  ask (Q := MOp β R₁ R₂ M D₂ k ⊕ Y) (R := SumR MOpR RY) (.inl o)
def MProg.call (y : Y) : MProg β R₁ R₂ M D₂ k Y RY (RY y) :=
  ask (Q := MOp β R₁ R₂ M D₂ k ⊕ Y) (R := SumR MOpR RY) (.inr y)

abbrev Held (R₂ : Q₂ → Type) (D₂ : Finset Q₂) (k : ℕ) := Slots (fun c : D₂ => R₂ c) k

variable [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

/-- The register with the slots, which start empty. -/
@[reducible] noncomputable def Reg.held (M : Reg Q₁) (R₂ : Q₂ → Type) [∀ q, Fintype (R₂ q)]
    (D₂ : Finset Q₂) (k : ℕ) : Reg Q₁ where
  W := M.W × Held R₂ D₂ k
  D := M.D
  init := ⟨fun w => if w.2 = fun _ => none then M.init.1 w.1 else 0, by
    simp [Fintype.sum_prod_type, apply_ite, M.init.2]⟩

/-- The slot content for the point `o`. -/
def entryOf (H : ∀ c, R₂ c) (o : Option Q₂) : Option (Σ c : D₂, R₂ c) :=
  o.bind fun c => if h : c ∈ D₂ then some ⟨⟨c, h⟩, H c⟩ else none

/-- The values in the slots, as a function. -/
noncomputable def Held.fn (a : Held R₂ D₂ k) (c : Q₂) : R₂ c :=
  if h : c ∈ D₂ then Slots.tab a ⟨c, h⟩ else Classical.arbitrary _

/-- Loads or unloads slot `j`: one query to the outer oracle. -/
noncomputable def Multi.load (m : Multi R₁ R₂ M D₂ k) (j : Fin k) :
    Mixed R₁ (M.held R₂ D₂ k) R₂ D₂ where
  q H :=
    { at' _ := none
      σ _ := Equiv.prodCongrRight fun w => flipAt j (entryOf H (m.p j w))
      dom _ _ h := by cases h
      reads _ _ _ _ := rfl
      keeps _ _ := rfl }
  rgt w := m.p j w.1
  same _ _ := rfl
  dom w := m.dom j w.1
  reads G H H' w h := by
    cases e : m.p j w.1 with
    | none => simp [Equiv.prodCongrRight, e, entryOf]
    | some x => simp [Equiv.prodCongrRight, e, entryOf, h x e]
  keeps _ _ _ := rfl

/-- The query with the outer values read from the slots. -/
noncomputable def Multi.fed (m : Multi R₁ R₂ M D₂ k) : Query R₁ (M.held R₂ D₂ k) where
  at' w := (m.F w.2.fn).at' w.1
  σ G := Equiv.prodCongrLeft fun a => (m.F a.fn).σ G
  dom w := (m.F w.2.fn).dom w.1
  reads G G' w h := Prod.ext ((m.F w.2.fn).reads G G' w.1 h) rfl
  keeps G w := (m.F w.2.fn).keeps G w.1

variable [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]

noncomputable def Multi.loads (m : Multi R₁ R₂ M D₂ k) (L : Log Q₁ R₁) :
    List (Fin k) → CProg β R₁ R₂ (M.held R₂ D₂ k) D₂ Y RY Unit
  | [] => pure ()
  | j :: js => cop (.oracle L (m.load j)) >>= fun _ => loads m L js

/-- Each call as operations; the state is the classical table of the inner oracle. -/
noncomputable def compileM : ∀ x : MOp β R₁ R₂ M D₂ k ⊕ Y, Log Q₁ R₁ →
    CProg β R₁ R₂ (M.held R₂ D₂ k) D₂ Y RY (Option (SumR MOpR RY x × Log Q₁ R₁))
  | .inl (.act I), L => (fun j => some (j, L)) <$>
      cop (.act (M := M.held R₂ D₂ k) (I.onLeft (Equiv.refl _)))
  | .inl (.query m), L => m.loads L (List.finRange k) >>= fun _ =>
      (Mixed.ofQuery m.fed).compile L >>= fun _ =>
      (fun j => some (j, L)) <$> m.loads L (List.finRange k)
  | .inl (.ap x), L => x.compile L
  | .inl (.peek q), L => (fun o => some (o.elim (none, L) fun a => (some a.1, a.2))) <$>
      (AP.ask q).compile L
  | .inl (.meas g), L => (fun j => some (j, L)) <$> cop (.meas g L)
  | .inr y, L => (fun j => some (j, L)) <$>
      ask (Q := _ ⊕ Y) (R := SumR COpR RY) (.inr y)

variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] (κ₁ : M.D ↪ K₁) (κ₂ : D₂ ↪ K₂)

/-- The register, the slots and a list of at most `n` inner entries sorted by `κ₁`. -/
noncomputable abbrev Reg.listed (R₁ : Q₁ → Type) [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
    (R₂ : Q₂ → Type) [∀ q, Fintype (R₂ q)] (D₂ : Finset Q₂) (k n : ℕ) : Reg Q₂ :=
  Reg.withList (M := M.held R₂ D₂ k) R₁ κ₁ n D₂

/-- The program on one list, as a quantum program for the outer oracle; `none` is an abort. -/
noncomputable def MProg.onList (n : ℕ) (c : MProg β R₁ R₂ M D₂ k Y RY α) (L : Log Q₁ R₁) :
    Prog R₂ (Reg.listed κ₁ R₁ R₂ D₂ k n) Y RY (Option (α × Log Q₁ R₁)) :=
  CProg.runS (M := M.held R₂ D₂ k) κ₁ n (c.simE compileM L)

/-- The algorithm without a random oracle: the inner oracle on a list of at most `n₁` entries and
the outer one on a list of at most `n₂`, from the table `L`. An abort returns `false`. -/
noncomputable def MProg.algo (n₁ n₂ : ℕ) (c : MProg β R₁ R₂ M D₂ k (Q₂ ⊕ Y) (SumR R₂ RY) Bool)
    (L : Log Q₂ R₂) :=
  freeS (M := Reg.listed κ₁ R₁ R₂ D₂ k n₁) κ₂ n₂ ((fun o => o.any (·.1)) <$> c.onList κ₁ n₁ []) L false

end Sylvanite.Quantum
