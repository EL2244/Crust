import Aggregate.Statement.QuantumSteps
import Aggregate.Statement.Lazy
import Aggregate.Statement.Tabled
import Quantum.Lift.Statement.Circuits
import Quantum.Statement.Independent
/-! # Quantum adversaries that read the table, and the reductions as quantum programs

In `Statement.Quantum` the adversary gets the digest's table and the set-up's salt whole, and the reductions draw them
whole. Here it reads both by calls. Each layer of its tree queries the hash, or reads entries and pieces of the salt in
superposition. With both fixed, a layer of reads is a permutation of the basis, so the reader is an adversary of
`Statement.Quantum` with the same counts on the hash (`Given`), and the premise `QExtracts` stays as it is.

Tester, forger and player are trees of `Quantum.Statement.Model` on the adversary's registers. They hold the hash as the database
of `Statement.QuantumSteps`, in the short register of `Statement.QuantumLists` and at a counted price (`Prices`), or as a
keyed function where no witness is read (`Cores`). They take the coins of entries and the salt from keyed functions that are independent on twice as many
points as the reads (`Reductions`). The claims hold for each such function, and have content at short keys. The tester
reads its challenger's entries in superposition, and `Statement.QuantumLattices` names what that asks of Module-LWE.
The player reads both tables from its challenger. `Statement.QuantumForms` closes the bounds for one form.

Limits. Lean counts slots, layers, classical calls and entries of the database, and no gates.
* A keyed function for `N` points (`Statement.QuantumKeys`) has `N` coefficients, each as long as the longer of a point and a
  value, and costs `N` products at each read. Its key is shorter than the digest's table only below about `2^62` reads for
  coins and `2^59` for a function of salts. At `2^64` reads or queries, the key has `2^85` bytes for salts, and `2^87` bytes for
  the hash, whose inputs reach `2^24` bits.
* So a keyed function costs about the square of its reads or queries: more than `2^153` steps on bits at `2^64` queries of the
  hash and `2^217` at `2^96`. `Statement.QuantumPseudo` has pseudorandom functions in its place, at one call for each query.
* The database costs about `(3 d + n) (3 q + 5 n)` comparisons of such inputs (`Prices`), with the verifier's calls in
  `n`, and the extractor's work comes on top. Where this passes the cost of an attack on ML-DSA-65, a forger's term is a heuristic reading of EUF-CMA.
* A slot adds any function of one entry to a register of the size of a hash value, so an entry of the built digests takes
  26 to 66 slots. The model of the papers, with one fixed code for each answer, takes two queries for a slot.
* The salt of a registration is drawn whole, so forms with registration need short salts. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Form
open _root_.Quantum.Extract (empty Ends)

/-! ## Programs with fixed tables -/
section Programs
variable {C V W : Type} [Fintype C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ} {Q Z α β : Type}
  {A : Q → Type} {E : Z → Type}
/-- Adds `v x` to each listed slot with the input `x`, as a matrix. -/
def adding {S : Regs} (l : Finset (Fin S.K)) (v : S.X → S.V) : Matrix S.Basis S.Basis ℂ :=
  fun z z' => shift l v (Pi.single z' 1) z
/-- The value of a routine of reads on the tables `X`. -/
def valueAt (X : (z : Z) → E z) : Prog ((Q ⊕ Z) ⊕ C) (Two (Two A E) fun _ => V) V → V
  | .ret v => v
  | .ask (.inl (.inr z)) k => valueAt X (k (X z))
  | _ => 0
/-- The program with its reads answered from `X`. A layer of reads becomes one operation. -/
def given (X : (z : Z) → E z) : Program C V W K (Q ⊕ Z) (Two A E) α → Program C V W K Q A α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => given X (k b)
  | .ask (.inl (.inl x)) k => .ask (.inl x) fun r => given X (k r)
  | .ask (.inl (.inr z)) k => given X (k (X z))
  | .ask (.inr c) k => .ask (.inr c) fun v => given X (k v)
  | .act m op k => .act m op fun i => given X (k i)
  | .layer l f k => if f = query then .layer l query (given X k)
      else .act 0 (fun _ => adding l fun c => valueAt X (f c)) fun _ => given X k
/-- The program with the function `g` for its hash. A layer of plain queries becomes one operation, as in `named`. -/
def hashed (g : C → V) (out : α → β) : Program C V W K Q A α → Tree (regs C V W K) Q A β
  | .ret a => .ret (out a)
  | .draw p k => .draw p fun b => hashed g out (k b)
  | .ask (.inl x) k => .ask x fun r => hashed g out (k r)
  | .ask (.inr c) k => hashed g out (k (g c))
  | .act m op k => .act m op fun i => hashed g out (k i)
  | .layer l f k => if f = query then .act 0 (fun _ => adding l g) fun _ => hashed g out k
      else .layer l (fun c => others (f c)) (hashed g out k)
/-- The program, and then classical code. -/
def closing (fin : α → Prog (Q ⊕ C) (Two A fun _ => V) β) : Program C V W K Q A α → Program C V W K Q A β
  | .ret a => after (fin a) .ret
  | .draw p k => .draw p fun b => closing fin (k b)
  | .ask x k => .ask x fun r => closing fin (k r)
  | .act m op k => .act m op fun i => closing fin (k i)
  | .layer l f k => .layer l f (closing fin k)
/-- Reads the listed places, into tables that are junk elsewhere. -/
def look [∀ z, Nonempty (E z)] (read : (z : Z) → Prog Q A (E z)) : List Z → Prog Q A ((z : Z) → E z)
  | [] => pure fun _ => choice inferInstance
  | z :: l => do let x ← read z; pure (update (← look read l) z x)
instance {E' : Q → Type} [∀ z, Nonempty (E z)] [∀ x, Nonempty (E' x)] : ∀ z, Nonempty (Two E E' z)
  | .inl _ => inferInstance | .inr _ => inferInstance
instance {E' : Q → Type} [∀ z, Fintype (E z)] [∀ x, Fintype (E' x)] : ∀ z, Fintype (Two E E' z)
  | .inl _ => inferInstance | .inr _ => inferInstance
/-- A keyed function, and the attacker that answers its private calls from it. -/
structure Keyed (E : Z → Type) where (Key : Type) (ω : PMF Key) (tab : Key → (z : Z) → E z)
@[inherit_doc Keyed] abbrev Keyed.serves {I : Type} (k : Keyed E) (B : Attacker I (Q ⊕ Z) (Two A E) α) := B.keyed k.ω k.tab
/-- Its values are uniform and independent on each set of `N` points. -/
abbrev Keyed.Wise [∀ z, Fintype (E z)] [∀ z, Nonempty (E z)] (k : Keyed E) (N : ℕ) := _root_.Quantum.Wise k.ω k.tab N
end Programs

/-! ## Readers -/
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
variable (F) in
/-- The set-up's salt as a function from `J` to pieces, and the places and pieces that a submission names. A short salt
has one piece. -/
structure Layout where
  (J Piece : Type) [finJ : Fintype J] [finite : Fintype Piece] [inhabited : Nonempty Piece]
  split : F.Salt ≃ (J → Piece)
  names : F.Sub → List (Place ⊕ J)
attribute [instance] Layout.finJ Layout.finite Layout.inhabited
namespace Layout
variable (Y : Layout F)
/-- The answers to reads, both tables as one, and the table and the salt in it. -/
abbrev Value : Place ⊕ Y.J → Type := Two (fun _ => D.Entry) fun _ => Y.Piece
@[inherit_doc Value] abbrev Both := (z : Place ⊕ Y.J) → Y.Value z
@[inherit_doc Value] def both (T : D.Table) (s : F.Salt) : Y.Both | .inl β => T β | .inr y => Y.split s y
variable {Y}
@[inherit_doc Value] def Both.table (X : Y.Both) : D.Table := fun β => X (.inl β)
@[inherit_doc Value] def Both.salt (X : Y.Both) : F.Salt := Y.split.symm fun y => X (.inr y)
variable (Y) in
/-- Statement, admission and decoding read both tables where the submission names them. -/
def Local : Prop := ∀ (X X' : Y.Both) o, (∀ z ∈ Y.names o, X z = X' z) →
  F.stmt X.table X.salt o = F.stmt X'.table X'.salt o ∧ (∀ l, F.admitted X.table l o ↔ F.admitted X'.table l o) ∧
    ∀ K w, ∀ e ∈ F.asserts o, decoded K X.table o w e = decoded K X'.table o w e
variable (F) in
/-- The layout for a short salt, which each submission names. -/
def short (names : F.Sub → List Place) : Layout F :=
  { J := Unit, Piece := F.Salt, split := (Equiv.funUnique _ _).symm, names := fun o => .inr () :: (names o).map .inl }
/-- For a short salt, `Lazy.Local` is enough. -/
def Short (F : Form Γ D) : Prop := ∀ names, Lazy.Local names → (short F names).Local
end Layout
/-- `q` queries of the hash in `d` layers and `n` classical calls of it, `t` reads in `e` layers and `m` classical reads, `L`
named places, and `c` calls of the verifier. -/
structure Budget where (q d n t e m L c : ℕ)
variable (Y : Layout F) (U)
/-- A program that calls the honest parties, reads both tables, and ends as a machine does. -/
abbrev Core := Attacker (Fin U → Γ.PK) (F.Call U ⊕ (Place ⊕ Y.J)) (Two Call.Answer Y.Value) (F.Sub × Prop × F.proof.Wit)
variable {Y U}
/-- On fixed tables it has the distribution of the machine. -/
def Core.Plays (R : Core U Y) (M : F.Machine U) : Prop := ∀ pk T s, Same (M pk T s) (fixSide (Y.both T s) (R.shadow pk))
/-- `t` reads in `e` layers, `m` classical reads, and at most `L` names. -/
def Core.Reads (R : Core U Y) (t e m L : ℕ) : Prop :=
  R.Caps Sum.isRight 1 t e m ∧ ∀ pk, Ends (fun r => (Y.names r.1).length ≤ L) (R.tree pk)
/-- At most `s` calls to honest parties that `o` marks. -/
def Core.Asks (R : Core U Y) (o : F.Call U → Bool) (s : ℕ) : Prop :=
  ∀ pk, Law.Calls (Sum.elim o fun _ => false) (R.tree pk).skel s

section Readers
variable [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
  {W : Type} [Fintype W] {K : ℕ}
variable (Y U W K) in
/-- An adversary that gets the honest keys alone. -/
structure Reader where
  start : (regs F.proof.In F.proof.Out W K).Basis → ℂ
  tree : (Fin U → Γ.PK) → Program F.proof.In F.proof.Out W K (F.Call U ⊕ (Place ⊕ Y.J)) (Two Call.Answer Y.Value)
    (F.Sub × F.proof.Pf)
namespace Reader
variable (B : Reader U Y W K) (b : Budget)
/-- The reader and the verifier keep the budget. Each slot of a layer of reads makes at most one read. -/
def Meets : Prop := mass B.start = 1 ∧ (∀ x π, (F.proof.verify x π).Calls (fun _ => true) b.c) ∧ ∀ pk,
  Spends (Law.Plain Sum.isRight · 1) (B.tree pk) b.q b.d b.n b.t b.e ∧
    Law.Calls (· matches .inl (.inr _)) (B.tree pk).skel b.m ∧ Ends (fun y => (Y.names y.1).length ≤ b.L) (B.tree pk)
/-- The same adversary, given table and salt whole. -/
def whole : Quantum.Adversary F U W K := ⟨B.start, fun pk T s => given (Y.both T s) (B.tree pk)⟩
/-- The reader, the reads that make the statement, and the verifier. -/
def checked (pk : Fin U → Γ.PK) := closing (fun y => do
  let X : Y.Both ← look (fun z => call (Sum.inl (Sum.inr z))) (Y.names y.1)
  let x := F.stmt X.table X.salt y.1
  pure (y, x, ← (F.proof.verify x y.2).via query)) (B.tree pk)
/-- With the compressed oracle step by step, in a register for `q + n + c` entries, and the extractor. -/
def recording (ext : Extractor F.proof) : Core U Y := let s := b.q + (b.n + b.c)
  ⟨shortRegs _ _ (regs _ _ W K) s, empty B.start ∘ widen s, fun pk =>
    shorten s (Steps.stepped (fun r R M => (r.1.1, r.2.2, ext R M r.2.1 r.1.2)) (B.checked pk) (fun _ => none) ∅)⟩
/-- With a keyed function for the hash, and a fixed value for the witness. -/
def hashing (k : Keyed fun _ : F.proof.In => F.proof.Out) (w₀ : F.proof.Wit) : Core U Y := ⟨regs _ _ W K, B.start, fun pk =>
  .draw k.ω fun κ => hashed (k.tab κ) (fun r => (r.1.1, r.2.2, w₀)) (B.checked pk)⟩

/-- **The game.** The whole form keeps the counts on the hash, and its shadow is that of the reader among the two tables. -/
def Given : Prop := B.Meets b → B.whole.Meets b.q b.d b.n ∧ ∀ pk T s, Same (B.whole.shadow pk T s)
  (((B.tree pk).shadow B.start).via fun
    | .inl (.inl c) => call (Sum.inl c) | .inl (.inr z) => pure (Y.both T s z) | .inr x => call (Sum.inr x))
/-- **The machines are quantum programs,** which query no hash and keep the reads. -/
def Cores : Prop := Y.Local → B.Meets b →
  (∀ ext, (B.recording b ext).Plays (B.whole.machine ext) ∧ (B.recording b ext).Reads b.t b.e (b.m + b.L) b.L) ∧
  ∀ k w₀, k.Wise (2 * b.q + (b.n + b.c)) → (B.hashing k w₀).Reads b.t b.e (b.m + b.L) b.L ∧
    (B.hashing k w₀).Plays fun pk T s => (fun r => (r.1, r.2.1, w₀)) <$> B.whole.shadow.machine pk T s
/-- They call the honest parties as the reader does. -/
def Ask : Prop := B.Meets b → ∀ o s, (∀ pk, Law.Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) (B.tree pk).skel s) →
  (∀ ext, (B.recording b ext).Asks o s) ∧ ∀ k w₀, (B.hashing k w₀).Asks o s
end Reader
end Readers

/-! ## The reductions -/
variable (P : Lazy.Pointwise D) (R : Core U Y) (aim : (Fin U → Γ.PK) → Place) (users : Fin U → Prop)
variable (Y) in
/-- Code around a core, with the input `I`, the calls `G` and the result `β`. -/
abbrev Around (U : ℕ) (I : Type) {G : Type} (RG : G → Type) (β : Type) :=
  Code (Fin U → Γ.PK) (Two (Call.Answer (F := F) (U := U)) Y.Value) (F.Sub × Prop × F.proof.Wit) I RG β
/-- It makes data `k` with the keys, plays the honest parties, answers reads by `read k`, reads the named places once more,
and judges the run by `out k`. -/
def code {I G κ β : Type} {RG : G → Type} (first : I → Prog G RG κ) (keys : κ → Fin U → Γ.PK × Γ.SK)
    (read : κ → (z : Place ⊕ Y.J) → Prog G RG (Y.Value z)) (out : κ → F.Run U → Y.Both → β)
    (sign : κ → Fin U → Bytes → Prog G RG (Option Γ.Sig) := fun k u m => inside (Γ.sign (keys k u).2 m))
    (salt : F.List' → Prog G RG F.Salt := fun _ => sample (unif F.Salt)) : Around Y U I RG β where
  σ := κ × F.View U
  first i := (fun k => (pub (keys k), k, ⟨[], [], []⟩)) <$> first i
  host
    | .inl c, (k, v) => (fun r => (r.1, k, r.2)) <$> host (fun u => (keys k u).2) (sign k) salt c v
    | .inr z, s => (·, s) <$> read s.1 z
  last r s := (fun X => out s.1 ⟨r.1, r.2.1 ∧ F.admitted (Layout.Both.table X) s.2.lists r.1, r.2.2, s.2⟩ X) <$>
    look (read s.1) (Y.names r.1)
@[inherit_doc code] abbrev around {I G κ β : Type} {RG : G → Type} (first : I → Prog G RG κ)
    (keys : κ → Fin U → Γ.PK × Γ.SK) (read : κ → (z : Place ⊕ Y.J) → Prog G RG (Y.Value z)) (out : κ → F.Run U → Y.Both → β)
    (sign : κ → Fin U → Bytes → Prog G RG (Option Γ.Sig) := fun k u m => inside (Γ.sign (keys k u).2 m))
    (salt : F.List' → Prog G RG F.Salt := fun _ => sample (unif F.Salt)) : Attacker I G RG β :=
  R.inside (code first keys read out sign salt)
/-- An entry from below, changed at the trapdoor's place `a`, or a piece of the salt. -/
def passes (a : Place) : (z : Place ⊕ Y.J) → Prog (Place ⊕ Y.J) Y.Value (Y.Value z)
  | .inl β => P.at a β <$> call (Sum.inl β) | .inr y => call (Sum.inr y)
/-- The same, with the entry made from the secret `x` and the coins of its place. -/
def makes {G : Type} {RG : G → Type} (a : Place) (x : P.Secret) : (z : Place ⊕ Y.J) →
    Prog (G ⊕ (Place ⊕ Y.J)) (Two RG (Two (fun _ => P.Coins) fun _ => Y.Piece)) (Y.Value z)
  | .inl β => (fun c => P.at a β (P.make x c)) <$> call (Sum.inr (Sum.inl β)) | .inr y => call (Sum.inr (Sum.inr y))
/-- The tester reads entries from its challenger, and the salt from a keyed function. -/
abbrev testing (good : F.Stmt → F.proof.Wit → Prop) : Around Y U Unit Y.Value Prop :=
  code (fun _ => inside (each U fun _ => Γ.keygen)) id (fun keys => passes P (aim (pub keys)))
    fun keys r X => (r.target aim users (pub keys)).isSome ∧ good (F.stmt X.table X.salt r.sub) r.wit
@[inherit_doc testing] def tester (good : F.Stmt → F.proof.Wit → Prop) (k : Keyed fun _ : Y.J => Y.Piece) :
    Attacker Unit Place (fun _ => D.Entry) Prop := k.serves (R.inside (testing P aim users good))
/-- The forger draws a secret, and takes the coins of entries and the salt from a keyed function. -/
abbrev forging [Inhabited Γ.Sig] (u : Fin U) : Around Y U Γ.PK (Two (Two (fun _ : Empty => Unit) fun _ : Bytes => Option Γ.Sig)
    (Two (fun _ : Place => P.Coins) fun _ : Y.J => Y.Piece)) (Bytes × Γ.Sig) := code
  (fun pk => do
    let made ← inside (each U fun _ => Γ.keygen)
    pure (update made u (pk, (made u).2), ← sample (unif P.Secret))) Prod.fst (fun x => makes P (aim (pub x.1)) x.2)
  (fun x r X => (r.target aim users (pub x.1)).elim default fun y => (y.2.2, decoded (P.trapdoor x.2) X.table r.sub r.wit y.2))
  (sign := fun x i m => if i = u then call (Sum.inl (Sum.inr m)) else inside (Γ.sign (x.1 i).2 m))
@[inherit_doc forging] def forger [Inhabited Γ.Sig] (u : Fin U) (k : Keyed (Two (fun _ : Place => P.Coins) fun _ : Y.J => Y.Piece)) :
    Attacker Γ.PK (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Γ.Sig) (Bytes × Γ.Sig) :=
  k.serves (R.inside (forging P aim users u))
/-- The player asks its challenger for salts of lists, and reads both tables from it. -/
def playing : Attacker (Fin U → Γ.PK × Γ.SK) (F.List' ⊕ (Place ⊕ Y.J)) (Two (fun _ => F.Salt) Y.Value) (Option F.Candidate) :=
  around R pure id (fun _ z => call (Sum.inr z)) (salt := fun l => call (Sum.inl l))
    fun keys r _ => (r.target aim users (pub keys)).map fun y => ⟨r.sub, r.wit, y.2⟩
@[inherit_doc playing] def player : F.Player (Option F.Candidate) :=
  ⟨_, do let keys ← each U fun _ => Γ.keygen; pure (aim (pub keys), keys), fun keys _ T s =>
    fixSide (Y.both T s) ((playing R aim users).shadow keys)⟩

variable [Inhabited Γ.Sig]
/-- **The reductions are quantum programs** with the advantages of `Statement.Quantum`. Tester and player make `t` reads in
`e` layers and `m + L` classical reads. The forger's layers call nothing, so it signs by classical calls alone. -/
def Reductions : Prop := ∀ M t e m L good u, P.Lawful → Y.Local → R.Plays M → R.Reads t e m L →
  (∀ k, k.Wise (2 * t + (m + L)) → (tester P R aim users good k).Caps (fun _ => true) 1 t e (m + L) ∧
    D.gap (Form.tester M aim users good) = Lazy.gap P.make ((tester P R aim users good k).shadow ())) ∧
  (∀ k, k.Wise (2 * t + (m + L)) → (forger P R aim users u k).Caps (fun _ => false) 0 t e 0 ∧
    Γ.euf .closed (Form.forger M aim users u) = Γ.euf .closed (forger P R aim users u k).shadow) ∧
  (playing R aim users).Caps Sum.isRight 1 t e (m + L) ∧ inner (Form.player M aim users) = inner (player R aim users)
/-- **Counts.** The forger asks for no more signatures than the core, and the player for no more salts. -/
def Requests : Prop := ∀ t e m L s, R.Reads t e m L →
  (R.Asks (· matches .sign ..) s → ∀ u k, (forger P R aim users u k).Caps (fun _ => true) 0 t e s) ∧
  (R.Asks (· matches .register _) s → ∀ keys, Law.Calls Sum.isLeft ((playing R aim users).tree keys).skel s)

/-! ## The bounds -/
variable [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
  {W : Type} [Fintype W] {K : ℕ} (B : Reader U Y W K) (b : Budget) (ext : Extractor F.proof) (ε : ℕ → ℕ → ℕ → ℝ)
  (ks : Keyed fun _ : Y.J => Y.Piece) (kc : Keyed (Two (fun _ : Place => P.Coins) fun _ : Y.J => Y.Piece))
/-- The premises of the bounds. Extraction at each table and salt follows from `QExtracts` for the proof system. -/
def Ready : Prop := P.Lawful ∧ Y.Local ∧ B.Meets b ∧ (∀ T s, QExtracts (F.at T s) ext ε) ∧
  ks.Wise (2 * b.t + (b.m + 2 * b.L)) ∧ kc.Wise (2 * b.t + (b.m + 2 * b.L))
section Terms
variable (hides : Attacker Unit Place (fun _ => D.Entry) Prop → ℝ) (err : ℝ) (R₁ R₂ : Core U Y)
  (good : F.Stmt → F.proof.Wit → Prop) (addr : Γ.PK → Place)
/-- `hides` bounds the advantage of each test with the counts of the testers. It is no number, since tests are not bounded
in time. It is a sum of advantages of programs built from the test, as in `Statement.QuantumLattices`. -/
def Covers : Prop :=
  ∀ A, A.Caps (fun _ => true) 1 b.t b.e (b.m + 2 * b.L) → Lazy.gap P.make (A.shadow ()) ≤ hides A
/-- A bound with one term for each honest key: the tester around `R₁`, the forger around `R₂`, and `last`. -/
def ByKey (last : ((Fin U → Γ.PK) → Place) → Fin U → ℝ) : Prop := let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  advantage B.whole.shadow.machine ≤ err + ∑ u, (hides (tester P R₁ (aim u) (· = u) good ks) +
    Γ.euf .closed (forger P R₂ (aim u) (· = u) u kc).shadow + last (aim u) u)
/-- Two layers on unregistered keys. -/
def ByPosition : Prop := let R := B.recording b ext
  advantage B.whole.shadow.machine ≤ ε b.q b.d b.n + ∑ a, (hides (tester P R (fun _ => a) ⊤ F.proof.rel ks) +
    ∑ u, Γ.euf .closed (forger P R (fun _ => a) ⊤ u kc).shadow + inner (player R (fun _ => a) ⊤))
/-- Two layers on registered keys. Each reduction holds the database. -/
def TwoLayer : Prop := let R := B.recording b ext
  ByKey P B ks kc hides (ε b.q b.d b.n) R R F.proof.rel addr fun aim u => inner (player R aim (· = u))
variable (kh : Keyed fun _ : F.proof.In => F.proof.Out) (w₀ : F.proof.Wit) (wide : ℝ)
/-- The same with the digest in the clear. The forger holds a keyed function in place of the database. -/
def ShownLayers : Prop := let R := B.recording b ext
  ByKey P B ks kc hides (ε b.q b.d b.n) R (B.hashing kh w₀) F.proof.rel addr fun aim u => inner (player R aim (· = u))
/-- One proof with the digest in the clear, and the error paid once. The tester holds the database. -/
def PaidOnce : Prop :=
  ByKey P B ks kc hides (ε b.q b.d b.n) (B.recording b ext) (B.hashing kh w₀) F.proof.rel addr fun _ _ => wide
/-- The same with the error paid for each key. No reduction holds the database or runs the extractor. -/
def ForEachKey : Prop :=
  ByKey P B ks kc hides (U * ε b.q b.d b.n) (B.hashing kh w₀) (B.hashing kh w₀) ⊤ addr fun _ _ => wide
end Terms
/-- **The bounds of `Quantum.ByPosition`, `TwoLayer` and `Shown`** for readers. -/
def Bounds : Prop := ∀ hides, Ready P B b ext ε ks kc → Covers P b hides → ByPosition P B b ext ε ks kc hides ∧
  ∀ addr : Γ.PK → Place, (∀ o e, F.place o e = addr e.1) → TwoLayer P B b ext ε ks kc hides addr ∧
    ∀ kh w₀, kh.Wise (2 * b.q + (b.n + b.c)) → (∀ o w w' e, F.digest o w e = F.digest o w' e) →
      ShownLayers P B b ext ε ks kc hides addr kh w₀ ∧ ∀ narrow, D.Binds narrow → F.Faithful →
        PaidOnce P B b ext ε ks kc hides addr kh w₀ (D.wide narrow) ∧
          ForEachKey P B b ε ks kc hides addr kh w₀ (D.wide narrow)
/-- **The price of the database** in the core and in these reductions: passes over the list, cells and comparisons, about
`(3 d + n) (3 q + 5 n)` of the last. `Steps.Keeps` carries it to other code around the core. -/
def Prices : Prop := B.Meets b → ∀ aim users, let R := B.recording b ext; let n := b.n + b.c; let s := b.q + n
  let w := Steps.price b.q b.d n
  (∀ pk, Steps.Priced s w (empty B.start) (R.tree pk)) ∧
  (∀ good, Steps.Priced s w (empty B.start) ((tester P R aim users good ks).tree ())) ∧
  (∀ u pk, Steps.Priced s w (empty B.start) ((forger P R aim users u kc).tree pk)) ∧
  ∀ keys, Steps.Priced s w (empty B.start) ((playing R aim users).tree keys)
section Flat
variable {F : Form Γ (noDigest Γ.Sig)} {Y : Layout F} [Fintype F.proof.In] [LinearOrder F.proof.In]
  [Inhabited F.proof.Out] [AddCommGroup F.proof.Out] (B : Reader U Y W K)
/-- With no digest the table holds nothing. -/
def nothing : Lazy.Pointwise (noDigest Γ.Sig) :=
  { Secret := Unit, Coins := Unit, trapdoor := id, make := fun _ _ => (), bump := id }
/-- One proof with no digest. -/
def NoDigest (b : Budget) (ext : Extractor F.proof) (ε : ℕ → ℕ → ℕ → ℝ)
    (kc : Keyed (Two (fun _ : Unit => Unit) fun _ : Y.J => Y.Piece)) : Prop :=
  advantage B.whole.shadow.machine ≤ ε b.q b.d b.n + ∑ u,
    Γ.euf .closed (forger nothing (B.recording b ext) (fun _ => ()) (· = u) u kc).shadow
/-- **The bound of `Quantum.Flat`** for readers. -/
def Flat : Prop := nothing.Lawful (D := noDigest Γ.Sig) ∧
  ∀ b ext ε ks kc, Ready nothing B b ext ε ks kc → F.Faithful → NoDigest B b ext ε kc
end Flat
end Aggregate.Quantum.Tables
