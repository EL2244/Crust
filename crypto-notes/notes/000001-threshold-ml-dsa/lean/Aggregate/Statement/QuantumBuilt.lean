import Aggregate.Statement.Quantum
import Quantum.Extract.Statement.Points
import Quantum.Statement.Built
/-! # The compressed oracle as a quantum program

`Statement.Quantum` writes the run against the compressed oracle as a classical program on a state over all functions
(`recorded`). Here the same run is a tree of `Quantum.Statement.Model`, on the adversary's registers and one more register that
holds the database of `Quantum.Extract`. Its operations are the adversary's own, one reflection of the queried cells
around each query, and measurements of the database. `Named` says that its shadow has the distribution of `record`, that it
queries no hash, and that no database on its run has more than `q + n` entries. `Statement.QuantumTables` adds the
verifier's calls to `n`, gives the distribution for layers that read tables, and states the bounds at such programs.

Limits. Lean counts no gates and no depth, and `out`, which holds the extractor, is free. A query touches its own cells
alone (`Quantum.Extract.Local`), and `Statement.QuantumSteps` counts about `(3 d + n) (3 q + 5 n)` comparisons of entries on a list. An entry
holds an input and a value: 2^24 and 7,040 or 13,824 bits for the built outer hashes as written, so `q = 2^64` takes 2^88
qubits. Slots that hold short inputs alone would need short entries alone, which is not stated. A
layer queries the hash in all its slots or in none, and a slot adds one value of the hash's size. The order on inputs and
the default value, which `Quantum.Extract` asks for, are free. -/
noncomputable section
namespace Aggregate.Quantum
open Classical Common Function _root_.Quantum
open _root_.Quantum.Extract (DB onDB onOwn part look measuring empty Thin)

section Named
variable {C V W : Type} [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ}
  {Q α β : Type} {A : Q → Type}
variable (C V W K) in
/-- The adversary's registers, with the database beside them. -/
abbrev dbRegs : Regs := Extract.regs (regs C V W K) C V
/-- A routine on the other calls alone. -/
def others (f : Prog (Q ⊕ C) (Two A fun _ => V) β) : Prog Q A β := f.via fun | .inl x => call x | .inr _ => pure default
/-- The program with the compressed oracle inside. A classical call measures its cell, which joins the cells `L` with the
values `R`. A layer of plain queries becomes one operation on the database, and any other layer stays. At the end the
database is measured, and `out` reads the result, the record and the database. -/
def named (out : α → (C → Option V) → DB C V → β) :
    Program C V W K Q A α → (C → Option V) → Finset C → Tree (dbRegs C V W K) Q A β
  | .ret a, R, _ => measuring (fun D => onDB (part (· = D))) fun D => .ret (out a R D)
  | .draw p k, R, L => .draw p fun b => named out (k b) R L
  | .ask (.inl x) k, R, L => .ask x fun r => named out (k r) R L
  | .ask (.inr c) k, R, L => measuring (look L c) fun v : V ⊕ V =>
      named out (k (v.elim id id)) (update R c (some (v.elim id id))) (insert c L)
  | .act m op k, R, L => .act m (fun i => onOwn (op i)) fun i => named out (k i) R L
  | .layer l f k, R, L => if f = query then
      .act 0 (fun _ => Extract.query (T := Unit) (R := A) L l fun c => .ask (.hash c) .ret) fun _ => named out k R L
    else .layer l (fun x => others (f x)) (named out k R L)
/-- At most `q` plain queries in `d` layers and `n` classical calls of the hash. Each other layer runs routines on the other
calls that meet `ok`, in at most `t` slots and `e` layers. -/
def Spends (ok : Prog Q A V → Prop) : Program C V W K Q A α → (q d n t e : ℕ) → Prop
  | .ret _, _, _, _, _, _ => True
  | .draw p k, q, d, n, t, e => ∀ b ∈ p.support, Spends ok (k b) q d n t e
  | .ask x k, q, d, n, t, e => x.isRight.toNat ≤ n ∧ ∀ r, Spends ok (k r) q d (n - x.isRight.toNat) t e
  | .act _ op k, q, d, n, t, e => ∑ i, (op i).conjTranspose * op i = 1 ∧ ∀ i, Spends ok (k i) q d n t e
  | .layer l f k, q, d, n, t, e => if f = query then l.card ≤ q ∧ 1 ≤ d ∧ Spends ok k (q - l.card) (d - 1) n t e
    else (∀ x, ok (others (f x)) ∧ (f x).Calls (·.isRight) 0) ∧ l.card ≤ t ∧ 1 ≤ e ∧ Spends ok k q d n (t - l.card) (e - 1)
variable (C V W K A α β) in
/-- **Named.** With plain layers alone, the named program has the distribution of `record` under every host. With other
layers too, it has the counts of these layers and of the other classical calls, and its databases hold at most `q + n`
entries. -/
def Named : Prop := ∀ (out : α → (C → Option V) → DB C V → β) (p : Program C V W K Q A α) ψ (q d n : ℕ), mass ψ = 1 →
  let B := named out p (fun _ => none) ∅
  (Counts p q d n → Same ((fun r => out r.1 r.2.1 r.2.2) <$> record p ψ) (B.shadow (empty ψ)) ∧ Spends ⊥ p q d n 0 0) ∧
  ∀ ok t e, Spends ok p q d n t e → Thin (q + n) B (empty ψ) ∧
    ∀ o m, Law.Calls (Sum.elim o fun _ => false) p.skel m → B.Caps o ok t e m
end Named
end Aggregate.Quantum
