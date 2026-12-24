import Aggregate.RandomSet.Statement.OnDemand
import Aggregate.Statement.QuantumForms
/-! # The random set, for quantum adversaries that read the table

The reductions of `RandomSet.Statement`, as quantum programs around a reader of `Statement.QuantumTables`. Each makes all
keys and the set before the first read, and holds the database of the hash. The tester takes the salt from a keyed
function, and the forgers take coins and salt from one. The player reads both tables from its challenger, and `NoTable`
says that this challenger can make each entry at its read.

Limits. Keyed functions cost about the square of the reads and the database about `(3 d + n) (3 q + 5 n)` comparisons, with the other limits
of `Statement.QuantumTables`. A pseudorandom function can stand for a keyed function (`Statement.QuantumPseudo`), but not
for the database. Each read in superposition also tests whether its place is in the set, at a scan of about `ϱ U`
addresses or with a memory that can be read in superposition, and Lean does not count this. -/
noncomputable section
namespace Aggregate.RandomSet.Readers
open Classical Common Function Form Finset _root_.Quantum Aggregate.Quantum Aggregate.Quantum.Tables
open OnDemand (atSet)
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Y : Layout F}
  (E : Lazy.Pointwise D) (R : Core U Y) (addr : Γ.PK → Place) (coin : PMF Bool)

/-- An entry from below, changed at each place of `P`, or a piece of the salt. -/
def passes (P : Finset Place) : (z : Place ⊕ Y.J) → Prog (Place ⊕ Y.J) Y.Value (Y.Value z)
  | .inl β => atSet E P β <$> call (Sum.inl β) | .inr y => call (Sum.inr y)
/-- The same, with the entry made from the secret `x` and the coins of its place. -/
def makes {G : Type} {RG : G → Type} (P : Finset Place) (x : E.Secret) : (z : Place ⊕ Y.J) →
    Prog (G ⊕ (Place ⊕ Y.J)) (Two RG (Two (fun _ => E.Coins) fun _ => Y.Piece)) (Y.Value z)
  | .inl β => (fun c => atSet E P β (E.make x c)) <$> call (Sum.inr (Sum.inl β)) | .inr y => call (Sum.inr (Sum.inr y))
/-- The tester reads entries from its challenger. -/
abbrev testing : Around Y U Unit Y.Value Prop := code
  (fun _ => do let keys ← inside (each U fun _ => Γ.keygen); pure (keys, ← sample (picks addr coin (pub keys))))
  Prod.fst (fun x => passes E x.2)
  fun x r X => (target r x.2 (pub x.1)).isSome ∧ F.proof.rel (F.stmt X.table X.salt r.sub) r.wit
@[inherit_doc testing] def tester (k : Keyed fun _ : Y.J => Y.Piece) : Attacker Unit Place (fun _ => D.Entry) Prop :=
  k.serves (R.inside (testing E addr coin))
/-- The forger puts its key at `u` and its address into the set, and draws a secret. -/
abbrev forging [Inhabited Γ.Sig] (u : Fin U) : Around Y U Γ.PK (Two (Two (fun _ : Empty => Unit) fun _ : Bytes => Option Γ.Sig)
    (Two (fun _ : Place => E.Coins) fun _ : Y.J => Y.Piece)) (Bytes × Γ.Sig) := code
  (fun pk => do
    let made ← inside (each U fun _ => Γ.keygen)
    let keys := update made u (pk, (made u).2)
    let P := insert (addr pk) (← sample (picks addr coin (pub keys)))
    pure (keys, P, ← sample (unif E.Secret))) Prod.fst (fun x => makes E x.2.1 x.2.2)
  (fun x r X => (target r x.2.1 (pub x.1)).elim default fun y =>
    (y.2.2, decoded (E.trapdoor x.2.2) X.table r.sub r.wit y.2))
  (sign := fun x i m => if i = u then call (Sum.inl (Sum.inr m)) else inside (Γ.sign (x.1 i).2 m))
@[inherit_doc forging] def forger [Inhabited Γ.Sig] (u : Fin U) (k : Keyed (Two (fun _ : Place => E.Coins) fun _ : Y.J => Y.Piece)) :
    Attacker Γ.PK (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Γ.Sig) (Bytes × Γ.Sig) :=
  k.serves (R.inside (forging E addr coin u))
/-- The player asks its challenger for salts of lists, and reads both tables from it. -/
def playing : Attacker ((Fin U → Γ.PK × Γ.SK) × Finset Place) (F.List' ⊕ (Place ⊕ Y.J)) (Two (fun _ => F.Salt) Y.Value)
    (Option F.Candidate) := around R pure Prod.fst (fun _ z => call (Sum.inr z)) (salt := fun l => call (Sum.inl l))
  fun x r _ => (target r x.2 (pub x.1)).map fun y => ⟨r.sub, r.wit, y.2⟩
@[inherit_doc playing] def player : Player F where
  State := (Fin U → Γ.PK × Γ.SK) × Finset Place
  names := do let keys ← each U fun _ => Γ.keygen; let P ← sample (picks addr coin (pub keys)); pure (P, keys, P)
  plays z _ T s := fixSide (Y.both T s) ((playing R).shadow z)
/-- The game on sets with its challenger, as one program that makes each entry at its read. -/
def refuting : Around Y U Unit (Two (fun _ : Empty => Unit) (Two (fun _ : Place => E.Coins) fun _ : Y.J => Y.Piece)) Prop := code
  (fun _ => do
    let keys ← inside (each U fun _ => Γ.keygen)
    pure (keys, ← sample (picks addr coin (pub keys)), ← sample (unif E.Secret))) Prod.fst (fun x => makes E x.2.1 x.2.2)
  fun x r X => ∃ y ∈ target r x.2.1 (pub x.1), F.proof.rel (F.stmt X.table X.salt r.sub) r.wit ∧
    ¬ Valid Γ y.2.1 y.2.2 (decoded (E.trapdoor x.2.2) X.table r.sub r.wit y.2)
/-- **The game on sets needs no table.** -/
def NoTable : Prop := ∀ M t e m L k, E.Lawful → Y.Local → R.Plays M → R.Reads t e m L → Keyed.Wise k (2 * t + (m + L)) →
  (R.inside (refuting E addr coin)).Caps (fun _ => true) 1 t e (m + L) ∧
    inner (player R addr coin) = chance ((k.serves (R.inside (refuting E addr coin))).shadow ())

variable [Inhabited Γ.Sig]
/-- **Counts,** at any keyed functions. Tester and player keep the slots and layers and make `L` more classical reads, and a
forger's layers call nothing. A forger asks for no more signatures than the core, and the player for no more salts. The
programs with their private calls still open meet the counts that `Tables.Exchange` asks for. -/
def Counts : Prop := ∀ t e m L, R.Reads t e m L →
  (∀ k, (tester E R addr coin k).Caps (fun _ => true) 1 t e (m + L)) ∧ (playing R).Caps Sum.isRight 1 t e (m + L) ∧
  (∀ s, R.Asks (· matches .sign ..) s → ∀ u k, (forger E R addr coin u k).Caps (fun _ => true) 0 t e s) ∧
  (∀ s, R.Asks (· matches .register _) s → ∀ z, Law.Calls Sum.isLeft ((playing R).tree z).skel s) ∧
  (R.inside (testing E addr coin)).Caps (fun _ => true) 1 t e (m + L) ∧
  ∀ u, (R.inside (forging E addr coin u)).Caps Sum.isRight 1 t e (m + L)

section
variable [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
  {V : Type} [Fintype V] {K : ℕ} (B : Reader U Y V K)
/-- The bound of `RandomSet.TwoLayer` at these programs, with `hides` at the tester. -/
def OnSets (b : Budget) (ext : Extractor F.proof) (ε : ℕ → ℕ → ℕ → ℝ) (ks : Keyed fun _ : Y.J => Y.Piece)
    (kc : Keyed (Two (fun _ : Place => E.Coins) fun _ : Y.J => Y.Piece)) (hides : Test Place D.Entry → ℝ) (W : ℕ) : Prop :=
  let R := B.recording b ext
  advantage B.whole.shadow.machine ≤ ε b.q b.d b.n +
    loss (rate coin) W U * (hides (tester E R addr coin ks) + inner (player R addr coin)) +
    loss (rate coin) W U * rate coin * ∑ u, Γ.euf .closed (forger E R addr coin u kc).shadow
/-- **Two layers, with a random set, for readers.** -/
def Bound : Prop := ∀ b ext ε ks kc hides W, Ready E B b ext ε ks kc → Tables.Covers E b hides → Covers F addr W →
  0 < rate coin → rate coin < 1 → OnSets E addr coin B b ext ε ks kc hides W
end

variable (Y) in
/-- The bound for one form, at the lattice problems of `Λ`, under the premises on the form. -/
def SetsAt (Λ : Solvers Place D.Entry) : Prop := ∀ [Fintype F.proof.In] [AddCommGroup F.proof.Out] ext ε c W, Y.Local →
  (∀ T s, QExtracts (F.at T s) ext ε) → (∀ x π, (F.proof.verify x π).Calls (fun _ => true) c) → Covers F addr W →
  0 < rate coin → rate coin < 1 → Each E Y Λ c fun B b ks kc hides _ => OnSets E addr coin B b ext ε ks kc hides W
open Digest.Family in
/-- **The module digest, each digest of the family and each source of streams,** at their own Module-LWE with samples read
in superposition. -/
def Lattices : Prop :=
  (∀ (F : Form Γ (moduleDigest Place)) (Y : Layout F),
    SetsAt Y (Lazy.streams Place) addr coin (.streams module Digest.plant)) ∧
  (∀ p (F : Form Γ (familyDigest p Place)) (Y : Layout F), SetsAt Y (Lazy.family p Place) addr coin (.family p)) ∧
  ∀ p (S : Streams.Source (KeyMatrix p)) (F : Form Γ (Streams.digest S Place)) (Y : Layout F),
    SetsAt Y (Streams.pointwise S Place) addr coin (.streams p S.write)
end Aggregate.RandomSet.Readers
