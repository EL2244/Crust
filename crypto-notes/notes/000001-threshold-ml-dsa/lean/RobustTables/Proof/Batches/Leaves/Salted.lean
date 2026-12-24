import RobustTables.Statement.Parties
import MoulinCores.Proof.Wire.Locks.Tools
import Common.OracleGames.Main

/-! # Salted leaves: one caller, two hosts

A caller notes an index, takes its leaf, takes its message and sends it, in this order. The early host forms the message and the salt at the note, and reads the leaf
from the oracle. The late host draws the leaf, forms the message and the salt when the caller takes it, and sets the leaf over the oracle when the message is sent. -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Function Classical
open scoped ENNReal

/-- A call of the oracle for leaves, and the four acts on an index. -/
inductive Op (I S M A : Type) | ask (z : I × S × M) | note (i : I) (a : A) | leaf (i : I) | take (i : I) (a : A) | send (i : I)
variable {I S M A D Z Z' α β σ τ : Type} {V : Z → Type} {V' : Z' → Type}
abbrev Op.Val (D : Type) : Op I S M A → Type | ask _ | leaf _ => D | note .. | take .. => Unit | send _ => S × M
/-- Code that makes these calls and reads further oracles. -/
abbrev Caller (I S M A D : Type) {Z : Type} (V : Z → Type) := Prog (Op I S M A ⊕ Z) (Two (Op.Val D) V)
/-- The salts and messages, the drawn leaves, the values that were set, and the table of the oracle for leaves. -/
structure Store (I S M D : Type) where
  formed : I → S × M
  leaf : I → D
  set : I × S × M → Option D := fun _ => none
  table : I × S × M → Option D := fun _ => none

/-! ## The order of acts -/
inductive Phase (A : Type) | fresh | noted (a : A) | rooted (a : A) | taken
def May : Op I S M A ⊕ Z → (I → Phase A) → Prop
  | .inl (.note i _), G => G i = .fresh | .inl (.leaf i), G => ∃ a, G i = .noted a | .inl (.take i a), G => G i = .rooted a | .inl (.send i), G => G i = .taken
  | _, _ => True
def Phase.root : Phase A → Phase A | noted a => rooted a | y => y
def next : Op I S M A ⊕ Z → (I → Phase A) → I → Phase A
  | .inl (.note i a), G => update G i (.noted a) | .inl (.leaf i), G => update G i (G i).root | .inl (.take i _), G => update G i .taken
  | _, G => G
/-- On each path the acts come in order, and the result meets `Post`. -/
def Orderly : Caller I S M A D V α → (I → Phase A) → (α → (I → Phase A) → Prop) → Prop
  | .ret a, G, Post => Post a G
  | .draw l k, G, Post => ∀ b ∈ l.support, Orderly (k b) G Post
  | .ask x k, G, Post => May x G ∧ ∀ v, Orderly (k v) (next x G) Post
theorem Orderly.mono {q : Caller I S M A D V α} {G} {Post Post' : α → (I → Phase A) → Prop} (h : Orderly q G Post) (m : ∀ a G, Post a G → Post' a G) :
    Orderly q G Post' := by
  induction q generalizing G with
  | ret a => exact m _ _ h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Orderly.bind {q : Caller I S M A D V α} {f : α → Caller I S M A D V β} {G Post} (h : Orderly q G fun a G => Orderly (f a) G Post) :
    Orderly (q >>= f) G Post := by
  induction q generalizing G with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Orderly.map {q : Caller I S M A D V α} {f : α → β} {G Post} (h : Orderly q G fun a G => Post (f a) G) : Orderly (f <$> q) G Post := Orderly.bind h
theorem Orderly.serve {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Caller I S M A D V (R x × σ)} {Inv : σ → (I → Phase A) → Prop}
    (step : ∀ x s G, Inv s G → Orderly (h x s) G fun r G => Inv r.2 G) (q : Prog Q R α) {s G} (i : Inv s G) : Orderly (q.serve h s) G fun r G => Inv r.2 G := by
  induction q generalizing s G with
  | ret a => exact i
  | draw l k ih => exact fun b _ => ih b i
  | ask x k ih => exact Orderly.bind (q := h x s) ((step x s G i).mono fun r G i => ih r.1 i)
/-- Two hosts that a relation couples on acts in order, until the second reaches a bad state. -/
theorem Orderly.run {h : (x : Op I S M A ⊕ Z) → σ → PMF (Two (Op.Val D) V x × σ)} {h' : (x : Op I S M A ⊕ Z) → τ → PMF (Two (Op.Val D) V x × τ)}
    {Rel : (I → Phase A) → σ → τ → Prop} {Bad : τ → Prop}
    (step : ∀ x G s t, May x G → Rel G s t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Rel (next x G) r.2 r'.2) 1 0 (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) {q : Caller I S M A D V Prop} {G Post} (o : Orderly q G Post) {s t} (hs : Rel G s t) :
    mean (lawWith h q s) (fun r => ind r.1) ≤ mean (lawWith h' q t) fun r => ind (r.1 ∨ Bad r.2) := by
  have bad (q : Caller I S M A D V Prop) (t) (b : Bad t) : 1 ≤ mean (lawWith h' q t) fun r => ind (r.1 ∨ Bad r.2) :=
    le_mean _ fun r hr => (ind_pos (.inr (lawWith_inv (Inv := Bad) stays q b r hr))).symm.le
  induction q generalizing G s t with
  | ret a => simp only [lawWith, mean_pure]; exact ind_mono .inl
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono l fun b hb => ih b (o b hb) hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    simpa using step x G s t o.1 hs (fun r => mean (lawWith h (k r.1) r.2) fun r => ind r.1)
      (fun r => mean (lawWith h' (k r.1) r.2) fun r => ind (r.1 ∨ Bad r.2)) (fun _ => mean_ind_le_one _ _) fun r r' e => by
        rcases e with e | ⟨e, e'⟩
        · exact (mean_ind_le_one _ _).trans (bad _ _ e)
        · rw [← e]; exact ih _ (o.2 _) e'

/-! ## The hosts -/
variable [Fintype S] [Nonempty S] [Fintype D] [Nonempty D]
/-- A read of the oracle for leaves. -/
def Store.look (e : Store I S M D) (z : I × S × M) : Prog Z' V' (D × Store I S M D) :=
  (fun r => (r.1, { e with table := r.2 })) <$> sample (ro (fun _ => unif D) z e.table)
section Hosts
variable (up : (z : Z) → Prog Z' V' (V z)) (code : I → A → Prog Z' V' M) (salt : I → Prog Z' V' S)
/-- Forms the message and the salt. -/
def Store.form (e : Store I S M D) (i : I) (a : A) : Prog Z' V' (Unit × Store I S M D) := do
  let m ← code i a; let s ← salt i; pure ((), { e with formed := update e.formed i (s, m) })
/-- The two hosts, where `up` reads the further oracles, `code` forms a message and `salt` gives a salt. -/
def host (late : Bool) : (x : Op I S M A ⊕ Z) → Store I S M D → Prog Z' V' (Two (Op.Val D) V x × Store I S M D)
  | .inr z, e => (·, e) <$> up z
  | .inl (.ask z), e => (e.set z).elim (e.look z) fun d => pure (d, e)
  | .inl (.note i a), e => if late then pure ((), e) else e.form code salt i a
  | .inl (.leaf i), e => if late then (fun d => (d, { e with leaf := update e.leaf i d })) <$> sample (unif D) else e.look (i, e.formed i)
  | .inl (.take i a), e => if late then e.form code salt i a else pure ((), e)
  | .inl (.send i), e => pure (e.formed i, if late then { e with set := update e.set (i, e.formed i) (some (e.leaf i)) } else e)
/-- The late host that reads a salt when it is sent. It logs the salt of each call on an index that was not sent. -/
def hidden : (x : Op I S M A ⊕ Z) → Store I S M D × Set I × List (I × S) → Prog Z' V' (Two (Op.Val D) V x × Store I S M D × Set I × List (I × S))
  | .inr z, u => (·, u) <$> up z
  | .inl (.ask z), (e, K, l) => (e.set z).elim ((fun r => (r.1, r.2, K, if z.1 ∈ K then l else (z.1, z.2.1) :: l)) <$> e.look z) fun d => pure (d, e, K, l)
  | .inl (.note ..), u => pure ((), u)
  | .inl (.leaf i), (e, u) => (fun d => (d, { e with leaf := update e.leaf i d }, u)) <$> sample (unif D)
  | .inl (.take i a), (e, u) => (fun m => ((), { e with formed := update e.formed i ((e.formed i).1, m) }, u)) <$> code i a
  | .inl (.send i), (e, K, l) => (fun s => ((s, (e.formed i).2), { e with set := update e.set (i, s, (e.formed i).2) (some (e.leaf i)) }, insert i K, l)) <$> salt i
end Hosts

variable (ν : (z : Z) → PMF (V z)) (code : I → A → Prog Z V M) (e : Store I S M D) (q : Caller I S M A D V Prop)
/-- The chance that the caller wins against a host that draws its salts. -/
def win (late : Bool) : ℝ≥0∞ := mean (lazy ν (q.serve (host call code (fun _ => sample (unif S)) late) e) fun _ => none) fun r => ind r.1
/-- The laws of the further oracles and of one cell for each salt. -/
def both : (c : Z ⊕ I) → PMF (Two V (fun _ => S) c) | .inl z => ν z | .inr _ => unif S
/-- A run in which salts lie in cells. -/
def onCells (late : Bool) : Prog (Z ⊕ I) (Two V fun _ => S) (Prop × Store I S M D) :=
  q.serve (host (fun z => lift (call z)) (fun i a => lift (code i a)) (fun i => own (V := fun _ => S) i) late) e
/-- Some logged salt is the true one. -/
def anyTrue : List (I × S) → Prog (Z ⊕ I) (Two V fun _ => S) Prop
  | [] => pure False
  | γ :: l => do let a ← (· = γ.2) <$> own (V := fun _ => S) γ.1; let b ← anyTrue l; pure (a ∨ b)
/-- The result against the host that hides salts, and whether a logged salt is true. -/
def second : Prog (Z ⊕ I) (Two V fun _ => S) (Prop × Prop) := do
  let r ← q.serve (hidden (fun z => lift (call z)) (fun i a => lift (code i a)) fun i => own (V := fun _ => S) i) (e, ∅, [])
  let b ← anyTrue r.2.2.2; pure (r.1, b)
def asks : Op I S M A ⊕ Z → Bool | .inl (.ask _) => true | _ => false

/-! ## The steps -/
/-- A claim on all orderly callers, for code with no draw and a store with empty tables. -/
def All (P : ∀ {I S M A D Z : Type} {V : Z → Type} [Fintype S] [Nonempty S] [Fintype D] [Nonempty D], ((z : Z) → PMF (V z)) → (I → A → Prog Z V M) →
    Store I S M D → Caller I S M A D V Prop → Prop) : Prop :=
  ∀ (I S M A D Z : Type) (V : Z → Type) [Fintype S] [Nonempty S] [Fintype D] [Nonempty D] [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
    (code : I → A → Prog Z V M) (e : Store I S M D) (q : Caller I S M A D V Prop), (∀ i a, NoDraw (code i a)) → (e.set = fun _ => none) →
    (e.table = fun _ => none) → (Orderly q (fun _ => .fresh) fun _ _ => True) → P ν code e q
/-- A salt is drawn once for an index, so it may lie in a cell. -/
def Fresh : Prop := All fun ν code e q => win ν code e q false ≤ mean (lazy (both ν) (onCells code e q false) fun _ => none) (fun r => ind r.1) ∧
  mean (lazy (both ν) (onCells code e q true) fun _ => none) (fun r => ind r.1) ≤ win ν code e q true
/-- On fixed cells the early host and the host that hides salts agree until a logged salt is true. -/
def Swap : Prop := All fun _ code e q => ∀ g, mean (fixed g (onCells code e q false)) (fun r => ind r.1) ≤ mean (fixed g (second code e q)) fun r => ind (r.1 ∨ r.2)
/-- On fixed cells the time of a read does not matter. -/
def Moves : Prop := All fun _ code e q => ∀ g, mean (fixed g (second code e q)) (fun r => ind r.1) ≤ mean (fixed g (onCells code e q true)) fun r => ind r.1
/-- Each call tests one salt that has not been drawn. -/
def Rare : Prop := All fun {_ S _ _ _ _ _} _ _ _ _ ν code e q => ∀ n, Law.Calls asks q n →
  mean (lazy (both ν) (second code e q) fun _ => none) (fun r => ind r.2) ≤ n * (Fintype.card S : ℝ≥0∞)⁻¹
/-- Leaves may be set late. -/
def Hides : Prop := All fun {_ S _ _ _ _ _} _ _ _ _ ν code e q => ∀ n, Law.Calls asks q n →
  win ν code e q false ≤ win ν code e q true + n * (Fintype.card S : ℝ≥0∞)⁻¹

theorem hides_of (f : Fresh) (s : Swap) (m : Moves) (r : Rare) : Hides := by
  intro I S M A D Z V _ _ _ _ _ ν code e q plain h₁ h₂ o n calls
  have : ∀ c, Countable (Two V (fun _ : I => S) c) := fun | .inl _ | .inr _ => inferInstance
  obtain ⟨f₁, f₂⟩ := f I S M A D Z V ν code e q plain h₁ h₂ o
  refine f₁.trans <| (averaged _ _ _ _ (both ν) _ _ _ _ (s I S M A D Z V ν code e q plain h₁ h₂ o)).trans <| (mean_ind_or_le _ _ _).trans <| add_le_add ?_
    (r I S M A D Z V ν code e q plain h₁ h₂ o n calls)
  exact (averaged _ _ _ _ (both ν) _ _ _ _ (m I S M A D Z V ν code e q plain h₁ h₂ o)).trans f₂

end RobustTables.Batch.Leaves
