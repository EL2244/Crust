import Aggregate.Statement
import Quantum.Statement.Model

/-! # Quantum adversaries

An adversary may query the hash of the (outer) proof in superposition. It is a `Quantum.Tree`, and its shadow is an
adversary in the sense of `Aggregate.Statement`, with the same chance of a forgery. Queries in superposition leave no
log for an extractor. So the tree is also run against a compressed oracle (Zhandry, Crypto 2019), and the extractor
reads the record of classical calls and a database that is measured at the end. `Recorded` says that this run wins as
often as the shadow, and `Extraction` bounds the proof system's term in it. So the bounds hold with no new game.

**How to read the bounds.** Each term on the right is the chance of a run of a reduction. It runs the adversary once,
beside a compressed oracle that it measures at the end (or beside a random function, in `FlatDigest`), and it runs the
extractor. As written here these runs are classical programs on a state over all functions. The adversary gets the table
and the set-up value whole, and `Counts` does not count its reads of them. `Statement.QuantumTables` gives the same
bounds for adversaries that read both by counted calls, with each reduction named as a quantum program. So
unforgeability under classical signing calls, the hiding of the table and the inner game must hold against quantum
programs of that size: a database of `q + n` entries (about `(3 d + n) (3 q + 5 n)` comparisons on a sorted list, `Statement.QuantumSteps`),
and the extractor, which must be efficient for the terms to mean anything. Lean counts no gates. A tester must serve its
challenger's table, so for the lattice digests Module-LWE is read against programs that read samples in superposition.

**Limits.** Signing, corruption, registration and the submission are classical. A salt hash under queries in
superposition is the form whose set-up value is the whole salt function. The hash has finitely many inputs. Provers
are bounded in queries alone, so `QExtracts` fits proof systems that rest on the hash alone. -/

noncomputable section
namespace Aggregate.Quantum
open Classical Common Function _root_.Quantum Matrix

/-! ## Programs that query one hash -/
section Programs
variable (C V W : Type) [Fintype C] [Fintype V] [Nonempty V] [AddCommGroup V] [Fintype W] (K : ℕ)
/-- `K` slots, each with an input and an output of the hash, and a memory `W`. -/
abbrev regs : Regs := { X := C, V := V, W := W, K := K }
/-- A quantum program with classical calls `Q` and a hash from `C` to `V`. -/
abbrev Program (Q : Type) (A : Q → Type) := Tree (regs C V W K) (Q ⊕ C) (Two A fun _ => V)
/-- A state of the program beside each function from `C` to `V`. -/
abbrev Joint := (C → V) → (regs C V W K).Basis → ℂ
variable {C V W K} {Q α β : Type} {A : Q → Type}

/-- One classical call of the hash. -/
def query (c : C) : Prog (Q ⊕ C) (Two A fun _ => V) V := call (Sum.inr c)
/-- Each layer is the plain query, which adds the hash of a slot's input to its output. -/
def Plain : Program C V W K Q A α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Plain (k b)
  | .ask _ k => ∀ r, Plain (k r)
  | .act _ _ k => ∀ o, Plain (k o)
  | .layer _ f k => (∀ c, f c = query c) ∧ Plain k
/-- At most `q` queries in superposition in `d` layers, and `n` classical calls of the hash, on each branch. -/
def Counts (t : Program C V W K Q A α) (q d n : ℕ) : Prop := Plain t ∧ t.Caps (·.isRight) ⊤ q d n
/-- The program, and then a classical program of hash calls. -/
def andThen (fin : α → Prog C (fun _ => V) β) : Program C V W K Q A α → Program C V W K Q A (α × β)
  | .ret a => after ((fin a).via query) fun b => .ret (a, b)
  | .draw p k => .draw p fun b => andThen fin (k b)
  | .ask x k => .ask x fun r => andThen fin (k r)
  | .act m op k => .act m op fun o => andThen fin (k o)
  | .layer l f k => .layer l f (andThen fin k)

/-! ## The compressed oracle -/
/-- Each outcome in proportion to its weight, or all alike if no weight is positive. -/
def weighted {β : Type} [Fintype β] [Nonempty β] (w : β → ℝ) : PMF β :=
  if h : ∑' b, ENNReal.ofReal (w b) ≠ 0 then PMF.normalize (fun b => ENNReal.ofReal (w b)) h
    (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) else unif β
/-- The squared norm of a joint state. -/
def total (Ψ : Joint C V W K) : ℝ := ∑ h, mass (Ψ h)
/-- The compression map on one cell, from the value `v` to an empty cell or to a cell with a value. It sends the
uniform superposition of values to the empty cell, and fixes what is orthogonal to it. -/
def entry (o : Option V) (v : V) : ℂ :=
  match o with
  | none => 1 / (√(Fintype.card V) : ℝ)
  | some u => (if u = v then 1 else 0) - 1 / Fintype.card V
/-- The amplitude from the function `h` to the database `D`. The cells of the record `R` are not compressed. -/
def toDB (R D : C → Option V) (h : C → V) : ℂ :=
  ∏ c, if R c = none then entry (D c) (h c) else if D c = some (h c) then 1 else 0
/-- The run on a superposition of all functions. A first classical call at a cell measures its value and records it. At
the end the functions are compressed and the database is measured. It gives the result, the record and the database. -/
def recorded : Program C V W K Q A α → Joint C V W K → (C → Option V) → Prog Q A (α × (C → Option V) × (C → Option V))
  | .ret a, Ψ, R => .draw (weighted fun D => mass fun z => ∑ h, toDB R D h * Ψ h z) fun D => .ret (a, R, D)
  | .draw p k, Ψ, R => .draw p fun b => recorded (k b) Ψ R
  | .ask (.inl x) k, Ψ, R => .ask x fun r => recorded (k r) Ψ R
  | .ask (.inr c) k, Ψ, R => (R c).elim
      (.draw (weighted fun v => total fun h => if h c = v then Ψ h else 0) fun v =>
        recorded (k v) (fun h => if h c = v then Ψ h else 0) (update R c (some v)))
      fun v => recorded (k v) Ψ R
  | .act _ op k, Ψ, R => .draw (weighted fun o => total fun h => op o *ᵥ Ψ h) fun o =>
      recorded (k o) (fun h => op o *ᵥ Ψ h) R
  | .layer l _ k, Ψ, R => recorded k (fun h => shift l h (Ψ h)) R
/-- The same from the state `ψ` beside the uniform superposition of functions, with an empty record. -/
def record (t : Program C V W K Q A α) (ψ : (regs C V W K).Basis → ℂ) :=
  recorded t (fun _ z => ψ z / (√(Fintype.card (C → V)) : ℝ)) fun _ => none
end Programs

/-- An extractor that reads the record and the measured database. -/
abbrev Extractor {Stmt : Type} (S : ProofSystem Stmt) :=
  (S.In → Option S.Out) → (S.In → Option S.Out) → Stmt → S.Pf → S.Wit
/-- Straight-line extraction fails with probability at most `ε q d n` for quantum provers with these counts. -/
def QExtracts {Stmt : Type} (S : ProofSystem Stmt) [Fintype S.In] [AddCommGroup S.Out] (ext : Extractor S)
    (ε : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] (K : ℕ) (P : Program S.In S.Out W K Empty (fun _ => Unit) (Stmt × S.Pf)) ψ q d n,
    Counts P q d n → mass ψ = 1 → chance (do
      let ((y, ok), R, D) ← record (andThen (fun y => S.verify y.1 y.2) P) ψ
      pure (ok ∧ ¬ S.rel y.1 (ext R D y.1 y.2))) ≤ ε q d n

/-! ## Quantum adversaries against an aggregate -/
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)
  [Fintype F.proof.In] [AddCommGroup F.proof.Out] (W : Type) [Fintype W] (K : ℕ)
/-- A quantum adversary, with its first state. -/
structure Adversary where
  start : (regs F.proof.In F.proof.Out W K).Basis → ℂ
  tree : (Fin U → Γ.PK) → D.Table → F.Salt →
    Program F.proof.In F.proof.Out W K (F.Call U) Form.Call.Answer (F.Sub × F.proof.Pf)
namespace Adversary
variable {F U W K} (A : Adversary F U W K)
/-- The first state has norm 1, and each run keeps the counts. -/
def Meets (q d n : ℕ) : Prop := mass A.start = 1 ∧ ∀ pk T s, Counts (A.tree pk T s) q d n
/-- The shadow, which plays the game with a random oracle. -/
def shadow : F.Adversary U := fun pk T s => (A.tree pk T s).shadow A.start
/-- The adversary and the verifier against the compressed oracle, then the extractor. -/
def machine (ext : Extractor F.proof) : F.Machine U := fun pk T s₀ => do
  let (((o, π), ok), R, M) ← record (andThen (fun y => F.proof.verify (F.stmt T s₀ y.1) y.2) (A.tree pk T s₀)) A.start
  pure (o, ok, ext R M (F.stmt T s₀ o) π)
end Adversary
open Form

/-- **The compressed oracle changes no chance of a forgery.** -/
def Recorded : Prop := ∀ (A : Adversary F U W K) ext q d n, A.Meets q d n →
  advantage A.shadow.machine = advantage (A.machine ext)
/-- **The proof system's terms,** for a quantum adversary. -/
def Extraction : Prop := ∀ (A : Adversary F U W K) ext ε q d n, QExtracts F.proof ext ε → A.Meets q d n →
  unextracted (A.machine ext) ≤ ε q d n
/-- The soundness term needs no record. Here `ext` may search all witnesses, so the premise is soundness alone. -/
def Soundness : Prop := ∀ (A : Adversary F U W K) ext ε q d n aim, QExtracts F.proof ext ε → A.Meets q d n →
  unsound A.shadow.machine aim ≤ ε q d n

variable [Inhabited Γ.Sig]
/-- **Two layers, registered keys.** -/
def TwoLayer : Prop := ∀ (A : Adversary F U W K) ext ε q d n (addr : Γ.PK → Place),
  (∀ o e, F.place o e = addr e.1) → QExtracts F.proof ext ε → A.Meets q d n →
  let M := A.machine ext
  let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  advantage A.shadow.machine ≤ ε q d n + ∑ u, (D.gap (tester M (aim u) (· = u) F.proof.rel) +
    Γ.euf .closed (forger M (aim u) (· = u) u) + inner (player M (aim u) (· = u)))
/-- **Planting by position.** -/
def ByPosition : Prop := ∀ (A : Adversary F U W K) ext ε q d n, QExtracts F.proof ext ε → A.Meets q d n →
  let M := A.machine ext
  advantage A.shadow.machine ≤ ε q d n + ∑ α, (D.gap (tester M (fun _ => α) ⊤ F.proof.rel) +
    ∑ u, Γ.euf .closed (forger M (fun _ => α) ⊤ u) + inner (player M (fun _ => α) ⊤))
/-- **One proof that shows the digest.** No reduction keeps a record or runs an extractor. `Statement.Shown` has the form
for transcripts that do not bind the matrices. -/
def FlatDigest : Prop := ∀ (A : Adversary F U W K) ext ε q d n (addr : Γ.PK → Place),
  (∀ o e, F.place o e = addr e.1) → (∀ o w w' e, F.digest o w e = F.digest o w' e) → ∀ narrow, D.Binds narrow →
  F.Faithful → QExtracts F.proof ext ε → A.Meets q d n →
  let M := A.shadow.machine
  let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  advantage M ≤ U * ε q d n + ∑ u, (D.gap (tester M (aim u) (· = u) ⊤) + Γ.euf .closed (forger M (aim u) (· = u) u) +
    D.wide narrow)
/-- **One proof, no digest.** -/
def Flat (F : Form Γ (noDigest Γ.Sig)) (U : ℕ) [Fintype F.proof.In] [AddCommGroup F.proof.Out] (W : Type) [Fintype W]
    (K : ℕ) : Prop := ∀ (A : Adversary F U W K) ext ε q d n, F.Faithful → QExtracts F.proof ext ε → A.Meets q d n →
  advantage A.shadow.machine ≤ ε q d n + ∑ u, Γ.euf .closed (forger (A.machine ext) (fun _ => ()) (· = u) u)

end Aggregate.Quantum
