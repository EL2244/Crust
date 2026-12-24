import Aggregate.Statement.QuantumLattices
import Aggregate.Statement.QuantumKeys
import Quantum.Lift.Statement.Prf
/-! # Pseudorandom functions in place of independent ones

The keyed functions of `Statement.QuantumTables` are exact, and cost about the square of the queries. Here any family of
functions takes their place, such as a pseudorandom function with a short key, which costs one call at each query. The
price is the family's advantage against a named quantum program: the reduction itself, inside its game (`told`). This
serves each reduction that holds no database. `OnFamilies` gives whole bounds, and `Solving` carries their terms for hiding
to Module-LWE. `NoTable` says that the challenger of the inner game needs no table either.

Limits. Each term stands once for each honest key. A forger has one term, in the usual game. A test has two, one for each
world, and they ask for security beside the table that the test reads, which `Alone` writes as two terms with no
table. The first of these is a game on two independent keys, which one key gives only by simulating a random table again,
at the square of the reads. A term has content only at a named family with a short key, and `Quantum.Lift.Statement.Prf` says how to read it and
how values of other types come from blocks of bits. A slot of a program around `opened` queries the hash or reads a
table, so it has `q + t` slots in `d + e` layers. Only the bound that pays the error for each key is free of the database. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Form
variable {I J Q G Z α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}

/-- Tables that are drawn once from `μ`. -/
def drawn (μ : PMF ((x : G) → RG x)) : Env G RG := ⟨_, μ, fun x T => .pure (T x, T)⟩
/-- The signed advantage of `X` in telling random functions from the family `k`, beside tables from `μ`. -/
def told [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (k : Keyed V) (μ : PMF ((x : G) → RG x))
    (X : Attacker Unit (G ⊕ Z) (Two RG V) Prop) : ℝ :=
  Family.gap ⟨k.Key, k.ω, k.tab⟩ (drawn μ) (fun z => unif (V z)) (X.shadow ())
/-- The same code, which also passes on the calls `Z`. -/
def beside (V : Z → Type) (c : Code I R α J RG β) : Code I (Two R V) α J (Two RG V) β :=
  let up {γ : Type} (p : Prog G RG γ) := p.via fun x => call (R := Two RG V) (.inl x)
  ⟨c.σ, fun j => up (c.first j), fun | .inl x, s => up (c.host x s) | .inr z, s => (·, s) <$> call (R := Two RG V) (.inr z),
    fun a s => up (c.last a s)⟩
/-- Two families of private calls as one. -/
def joined {Z' : Type} {V' : Z' → Type} : Code I (Two (Two RG V) V') α I (Two RG (Two V V')) α :=
  ⟨Unit, fun i => pure (i, ()), fun
    | .inl (.inl x), s => (·, s) <$> call (R := Two RG (Two V V')) (.inl x)
    | .inl (.inr z), s => (·, s) <$> call (R := Two RG (Two V V')) (.inr (.inl z))
    | .inr z, s => (·, s) <$> call (R := Two RG (Two V V')) (.inr (.inr z)), fun a _ => pure a⟩
/-- The game of EUF-CMA as code around a forger. -/
def signing (Γ : Scheme) : Code Γ.PK (Two (fun _ : Empty => Unit) fun _ : Bytes => Option Γ.Sig) (Bytes × Γ.Sig) Unit
    (fun _ : Empty => Unit) Prop :=
  ⟨(Γ.PK × Γ.SK) × List (Bytes × Option Γ.Sig), fun _ => (fun k => (k.1, k, [])) <$> Γ.keygen,
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Γ.oracle s.1.2 x s.2,
    fun a s => (· ∧ a.1 ∉ s.2.map Prod.fst) <$> Γ.verify s.1.1 a.1 a.2⟩
/-- The table of `Lazy.gap`, with one secret and coins for each place. -/
def planted {S C E : Type} [Fintype S] [Nonempty S] [Fintype C] [Nonempty C] [Fintype I] (make : S → C → E) : PMF (I → E) :=
  (unif (S × (I → C))).map fun z i => make z.1 (z.2 i)
/-- **The exchange.** `k₀` is exact and `k` is any family. A game with tables beside, a test of a planted table and a forger
lose the advantages of themselves, inside their games. -/
def Exchange (V : Z → Type) [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] : Prop := ∀ (k₀ k : Keyed V) j q d n,
  k₀.Wise (2 * j * q + n) →
  (∀ G (RG : G → Type) (X : Attacker Unit (G ⊕ Z) (Two RG V) Prop) μ, X.Caps (fun _ => true) j q d n →
    (drawn μ).Pr ((k₀.serves X).shadow ()) = (drawn μ).Pr ((k.serves X).shadow ()) + told k μ X) ∧
  (∀ I S C E [Fintype I] [Fintype S] [Nonempty S] [Fintype C] [Nonempty C] [Fintype E] [Nonempty E] (make : S → C → E)
    (X : Attacker Unit (I ⊕ Z) (Two (fun _ => E) V) Prop), X.Caps (fun _ => true) j q d n →
    Lazy.gap make ((k₀.serves X).shadow ()) ≤ Lazy.gap make ((k.serves X).shadow ()) +
      (|told k (planted make) X| + |told k (unif (I → E)) X|)) ∧
  ∀ (Γ : Scheme) (X : Attacker Γ.PK ((Empty ⊕ Bytes) ⊕ Z) (Two (Two (fun _ => Unit) fun _ => Option Γ.Sig) V) (Bytes × Γ.Sig)),
    X.Caps Sum.isRight j q d n → let D := X.inside (beside V (signing Γ))
    D.Caps (fun _ => true) j q d n ∧
      Γ.euf .closed (k₀.serves X).shadow = Γ.euf .closed (k.serves X).shadow + told k (.pure (·.elim)) D
/-- Code that draws a secret and makes each entry from coins of its own. -/
abbrev making {S C E : Type} [Fintype S] [Nonempty S] (make : S → C → E) :
    Code Unit (fun _ : I => E) Prop Unit (Two (fun _ : Empty => Unit) fun _ : I => C) Prop :=
  relaying (unif S) fun x i => make x <$> call (R := Two _ _) (.inr i)
/-- **No table beside.** A term beside a planted table is the difference of two terms in the usual game, with a second family
`k'` for the coins of entries. A uniform table is the planted one with no secret. -/
def Alone (V : Z → Type) [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] : Prop :=
  ∀ I S C E [Fintype I] [Fintype S] [Nonempty S] [Fintype C] [Nonempty C] [Fintype E] [Nonempty E] (make : S → C → E)
    (X : Attacker Unit (I ⊕ Z) (Two (fun _ => E) V) Prop) (k : Keyed V) (k' : Keyed fun _ : I => C) j q d n,
    X.Caps (fun _ => true) j q d n → let X₁ := (X.inside (beside V (making make))).inside joined
    let X₂ := (k.serves X).inside (making make)
    X₁.Caps (fun _ => true) j q d n ∧ X₂.Caps (fun _ => true) j q d n ∧
      told k (planted make) X = told (k'.pair k) (.pure (·.elim)) X₁ - told k' (.pure (·.elim)) X₂ ∧
      planted (fun (_ : Unit) (x : E) => x) = unif (I → E)
/-- The exchange applies to the coins of `mixer` and the streams of `writer`, with these counts before and after. -/
def Applies (p : Digest.Family.Params) (Place : Type) : Prop := ∀ t e m,
  (∀ (A : Test Place (Digest.Family.KeyMatrix p)) r, A.Caps (fun _ => true) 1 t e m →
    (A.inside (mixing p r)).Caps (fun _ => true) (1 + p.width) t e ((1 + p.width) * m) ∧
      ∀ k, (mixer p r k A).Caps (fun _ => true) p.width t e (p.width * m)) ∧
  ∀ X E (write : X → E → X) (A : Test Place X), A.Caps (fun _ => true) 1 t e m →
    (A.inside (writing write)).Caps (fun _ => true) 2 t e (2 * m) ∧ ∀ k, (writer write k A).Caps (fun _ => true) 1 t e m
section
open Digest.Family
variable (p : Params) {Place : Type} [Fintype Place]
/-- The reductions to Module-LWE on a family `k` for the coins of entries, and with `k'` for streams, with their terms. -/
def familyTerm (k : Keyed fun _ : Place => Own p) (A : Test Place (KeyMatrix p)) : ℝ := ∑ r, let X := A.inside (mixing p r)
  qlwe p (mixer p r k A) + (|told k (planted fun (s : Secret p) (c : (Fin p.rank → RP p) × Coins p p.ηE) =>
    (c.1, Digest.Family.lwe p s c.1 c.2)) X| + |told k (unif (Place × Fin p.width → Sample p)) X|)
@[inherit_doc familyTerm] def streamTerm {X : Type} [Fintype X] [Nonempty X] (write : X → KeyMatrix p → X)
    (k : Keyed fun _ : Place => Own p) (k' : Keyed fun _ : Place => X) (A : Test Place X) : ℝ :=
  familyTerm p k (writer write k' A) +
  (|told k' (planted (Lazy.family p Place).make) (A.inside (writing write))| + |told k' (unif _) (A.inside (writing write))|)
variable (Place) in
/-- **Hiding on families,** for matrices, for each source of streams and for the module digest. -/
def Solving : Prop := ∀ t e m k,
  (∀ A : Test Place (KeyMatrix p), A.Caps (fun _ => true) 1 t e m →
    Lazy.gap (Lazy.family p Place).make (A.shadow ()) ≤ familyTerm p k A) ∧
  (∀ (S : Streams.Source (KeyMatrix p)) k' (A : Test Place S.X), A.Caps (fun _ => true) 1 t e m →
    Lazy.gap (Streams.pointwise S Place).make (A.shadow ()) ≤ streamTerm p S.write k k' A) ∧
  ∀ k k' (A : Test Place Digest.Stream), A.Caps (fun _ => true) 1 t e m →
    Lazy.gap (Lazy.streams Place).make (A.shadow ()) ≤ streamTerm module Digest.plant k k' A
end

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Y : Layout F}
  (P : Lazy.Pointwise D) (aim : (Fin U → Γ.PK) → Place) (users : Fin U → Prop)
/-- Coins of entries and pieces of the salt. -/
abbrev Layout.Coins (Y : Layout F) := Two (fun _ : Place => P.Coins) fun _ : Y.J => Y.Piece
/-- The inner game with its challenger, as one program that makes each entry at its read. -/
def refuting : Around Y U Unit (Two (fun _ : Empty => Unit) (Y.Coins P)) Prop :=
  code (fun _ => do pure (← inside (each U fun _ => Γ.keygen), ← sample (unif P.Secret))) Prod.fst
    (fun x => makes P (aim (pub x.1)) x.2) fun x r X => ∃ y ∈ r.target aim users (pub x.1),
      F.proof.rel (F.stmt X.table X.salt r.sub) r.wit ∧ ¬ Valid Γ y.2.1 y.2.2 (decoded (P.trapdoor x.2) X.table r.sub r.wit y.2)
/-- **The inner game needs no table.** This program and the tester meet the counts that `Exchange` asks for. -/
def NoTable (R : Core U Y) : Prop := ∀ M t e m L k, P.Lawful → Y.Local → R.Plays M → R.Reads t e m L →
  Keyed.Wise k (2 * t + (m + L)) → (∀ good, (R.inside (testing P aim users good)).Caps (fun _ => true) 1 t e (m + L)) ∧
    (R.inside (refuting P aim users)).Caps (fun _ => true) 1 t e (m + L) ∧
    inner (player R aim users) = chance ((k.serves (R.inside (refuting P aim users))).shadow ())

variable [Inhabited Γ.Sig] [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
  {W : Type} [Fintype W] {K : ℕ} (B : Reader U Y W K) (b : Budget) (w₀ : F.proof.Wit)
/-- The reader with the verifier, whose hash is still an oracle. -/
def Reader.opened : Attacker (Fin U → Γ.PK) ((F.Call U ⊕ (Place ⊕ Y.J)) ⊕ F.proof.In)
    (Two (Two Call.Answer Y.Value) fun _ => F.proof.Out) (F.Sub × Prop × F.proof.Wit) :=
  ⟨regs _ _ W K, B.start, fun pk => closing (fun r => pure (r.1.1, r.2.2, w₀)) (B.checked pk)⟩
/-- The forger, with coins, salt and hash as one family of private calls, and the same inside its game. -/
def openForger (u : Fin U) := ((B.opened w₀).inside (beside _ (forging P aim users u))).inside joined
@[inherit_doc openForger] def forgerGame (u : Fin U) := (openForger P aim users B w₀ u).inside (beside _ (signing Γ))
/-- The tester, with salt and hash as one family. -/
def openTester (good : F.Stmt → F.proof.Wit → Prop) := ((B.opened w₀).inside (beside _ (testing P aim users good))).inside joined
/-- A forger's term and a tester's, on the families `kf` and `kt`. -/
def forgerTerm (u : Fin U) (kf : Keyed (Two (Y.Coins P) fun _ : F.proof.In => F.proof.Out)) : ℝ :=
  Γ.euf .closed (kf.serves (openForger P aim users B w₀ u)).shadow + told kf (.pure (·.elim)) (forgerGame P aim users B w₀ u)
@[inherit_doc forgerTerm] def testerTerm (good : F.Stmt → F.proof.Wit → Prop)
    (kt : Keyed (Two (fun _ : Y.J => Y.Piece) fun _ : F.proof.In => F.proof.Out)) : ℝ :=
  let X := openTester P aim users B w₀ good
  Lazy.gap P.make ((kt.serves X).shadow ()) + (|told kt (planted P.make) X| + |told kt (unif _) X|)
/-- **Forger and tester on one family each.** Their terms take the place of those at exact functions. Each evaluates its
family once for each query or read, and the forger asks for no more signatures than the reader. -/
def Pseudo : Prop := B.Meets b → let N := b.n + b.c + (b.m + 2 * b.L); let q := b.q + b.t; let d := b.d + b.e
  (∀ u, (forgerGame P aim users B w₀ u).Caps (fun _ => true) 1 q d N ∧
    (∀ kf s, (∀ pk, Law.Calls (Sum.elim (Sum.elim (· matches .sign ..) fun _ => false) fun _ => false) (B.tree pk).skel s) →
      (Keyed.serves kf (openForger P aim users B w₀ u)).Caps (fun _ => true) 0 q d s) ∧
    ∀ kh kc kf, Keyed.Wise kh (2 * q + N) → Keyed.Wise kc (2 * q + N) →
      Γ.euf .closed (forger P (B.hashing kh w₀) aim users u kc).shadow = forgerTerm P aim users B w₀ u kf) ∧
  (∀ good, (openTester P aim users B w₀ good).Caps (fun _ => true) 1 q d N ∧
    (∀ kt, (Keyed.serves kt (openTester P aim users B w₀ good)).Caps (fun _ => true) 1 q d N) ∧
    ∀ kh ks kt, Keyed.Wise kh (2 * q + N) → Keyed.Wise ks (2 * q + N) →
      Lazy.gap P.make ((tester P (B.hashing kh w₀) aim users good ks).shadow ()) ≤ testerTerm P aim users B w₀ good kt) ∧
  ∀ kh, (B.hashing kh w₀).Reads b.t b.e (b.m + b.L) b.L
/-- **One proof with the digest in the clear, on families.** With the error paid once, the tester keeps the database. With
the error paid for each key, no program holds a database or an exact function. -/
def OnFamilies : Prop := ∀ ext ε (addr : Γ.PK → Place) narrow kf, P.Lawful → Y.Local → B.Meets b →
  (∀ T s, QExtracts (F.at T s) ext ε) → (∀ o e, F.place o e = addr e.1) → (∀ o w w' e, F.digest o w e = F.digest o w' e) →
  D.Binds narrow → F.Faithful → let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  (∀ ks, Keyed.Wise ks (2 * b.t + (b.m + 2 * b.L)) → advantage B.whole.shadow.machine ≤ ε b.q b.d b.n + ∑ u,
    (Lazy.gap P.make ((tester P (B.recording b ext) (aim u) (· = u) F.proof.rel ks).shadow ()) +
      forgerTerm P (aim u) (· = u) B w₀ u kf + D.wide narrow)) ∧
  ∀ kt, advantage B.whole.shadow.machine ≤ U * ε b.q b.d b.n + ∑ u,
    (testerTerm P (aim u) (· = u) B w₀ ⊤ kt + forgerTerm P (aim u) (· = u) B w₀ u kf + D.wide narrow)
end Aggregate.Quantum.Tables
