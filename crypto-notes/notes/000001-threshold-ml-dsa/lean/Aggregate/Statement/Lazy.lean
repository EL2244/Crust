import Aggregate.Statement.Family
/-! # Reductions that make only the entries that are read

The reductions of `Aggregate.Statement` draw the digest's table whole. Here a classical adversary reads the table by
calls, and each reduction draws an entry at its first read, or asks its challenger for it. The bounds stay the same, and
each term is the advantage of a program whose reads are counted. Module-LWE gives its samples on demand. The set-up's
salt and the salt of each registration are still drawn whole, at the cost of their length, so these forms suit short
salts. The challenger of the inner game is as before. `Statement.LazyShown` takes the premise at each table and counts
signatures and salts. -/
noncomputable section
namespace Aggregate.Lazy
open Classical Common Function Form
variable {Q I E α : Type} {R : Q → Type}

/-! ## Tables on demand -/
/-- A program that makes the calls `Q` and reads a table. -/
abbrev Reading (Q : Type) (R : Q → Type) (I E : Type) := Prog (Q ⊕ I) (Two R fun _ => E)
/-- The answers when the table is `T`. -/
def given (T : I → E) : (c : Q ⊕ I) → Prog Q R (Two R (fun _ => E) c) | .inl x => call x | .inr i => pure (T i)
/-- Reads the entries at the listed places, into a table that is junk elsewhere. -/
def look [Nonempty E] (read : I → Prog Q R E) : List I → Prog Q R (I → E)
  | [] => pure fun _ => choice inferInstance
  | i :: l => do let x ← read i; pure (update (← look read l) i x)
section
variable {S C : Type} [Fintype S] [Nonempty S] [Fintype C] [Nonempty C] (make : S → C → E)
/-- The probability that a test accepts, when a secret is drawn once and each entry from fresh coins at its first read. -/
def onDemand (test : Prog I (fun _ => E) Prop) : ℝ := chance do
  let k ← sample (unif S)
  aside (fun _ => unif C) (test.via fun i => make k <$> call (R := Two _ fun _ => C) (.inr i))
/-- The advantage of a test that tells such entries from uniform ones. -/
def gap [Fintype E] [Nonempty E] (test : Prog I (fun _ => E) Prop) : ℝ :=
  |onDemand make test - onDemand (fun (_ : Unit) (x : E) => x) test|
end

/-! ## The reductions -/
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
variable (D) in
/-- The planted table, entry by entry: one secret, coins for each place, and the change at the trapdoor's place. -/
structure Pointwise where
  (Secret Coins : Type) [finS : Fintype Secret] [someS : Nonempty Secret] [finC : Fintype Coins] [someC : Nonempty Coins]
  (trapdoor : Secret → D.Trapdoor) (make : Secret → Coins → D.Entry) (bump : D.Entry → D.Entry)
attribute [instance] Pointwise.finS Pointwise.someS Pointwise.finC Pointwise.someC
variable (P : Pointwise D) (names : F.Sub → List Place)
/-- The entry at `β` when the trapdoor points at `a`. -/
def Pointwise.at (a β : Place) (x : D.Entry) : D.Entry := if β = a then P.bump x else x
/-- It describes `world` and `shift`. -/
def Pointwise.Lawful : Prop := (D.world = (unif (P.Secret × (Place → P.Coins))).map fun z =>
  (P.trapdoor z.1, fun β => P.make z.1 (z.2 β))) ∧ ∀ a T, D.shift a T = fun β => P.at a β (T β)
/-- Statement, admission and decoding read the table at the places that the submission names. -/
def Local : Prop := ∀ T T' o, (∀ β ∈ names o, T β = T' β) → (∀ s, F.stmt T s o = F.stmt T' s o) ∧
  (∀ l, F.admitted T l o ↔ F.admitted T' l o) ∧ ∀ K w, ∀ e ∈ F.asserts o, decoded K T o w e = decoded K T' o w e
variable (F U) in
/-- An adversary that calls the honest parties, the table and the hash. -/
abbrev Reader := (Fin U → Γ.PK) → F.Salt →
  Prog ((F.Call U ⊕ Place) ⊕ F.proof.In) (Two (Two Call.Answer fun _ => D.Entry) fun _ => F.proof.Out) (F.Sub × F.proof.Pf)
variable (B : Reader F U) (aim : (Fin U → Γ.PK) → Place) (users : Fin U → Prop)
/-- The same adversary, given the whole table. -/
def fromTable (T : D.Table) : (c : (F.Call U ⊕ Place) ⊕ F.proof.In) → Prog (F.Call U ⊕ F.proof.In)
    (Two Call.Answer fun _ => F.proof.Out) (Two (Two Call.Answer fun _ => D.Entry) (fun _ => F.proof.Out) c)
  | .inl (.inl c) => call (Sum.inl c) | .inl (.inr β) => pure (T β) | .inr x => call (Sum.inr x)
@[inherit_doc fromTable] def Reader.whole : F.Adversary U := fun pk T s₀ => (B pk s₀).via (fromTable T)
/-- At most `t` reads, and submissions that name at most `L` places, those that the verifier refuses included. -/
def Reader.Reads (t L : ℕ) : Prop := ∀ pk s, (B pk s).Calls (· matches .inl (.inr _)) t ∧
  Leaves (fun y => (names y.1).length ≤ L) (B pk s)
/-- The honest parties, and entries from `read`. -/
def parties (sk : Fin U → Γ.SK) (sign : Fin U → Bytes → Prog Q R (Option Γ.Sig)) (salt : F.List' → Prog Q R F.Salt)
    (read : Place → Prog Q R D.Entry) :
    (c : F.Call U ⊕ Place) → F.View U → Prog Q R (Two Call.Answer (fun _ => D.Entry) c × F.View U)
  | .inl c, v => host sk sign salt c v | .inr β, v => (·, v) <$> read β
/-- One run, as `Form.play` of the machine, with entries from `read`. It returns the entries that the submission names. -/
def run (keys : Fin U → Γ.PK × Γ.SK) (s₀ : F.Salt) (read : Place → Prog Q R D.Entry)
    (sign : Fin U → Bytes → Prog Q R (Option Γ.Sig) := fun u m => inside (Γ.sign (keys u).2 m))
    (salt : F.List' → Prog Q R F.Salt := fun _ => sample (unif F.Salt)) : Prog Q R (F.Run U × D.Table) := do
  let (((o, π), log), v) ← ((B (pub keys) s₀).serve (keeps fun _ => unif F.proof.Out) fun _ => none).serve
    (parties (fun u => (keys u).2) sign salt read) ⟨[], [], []⟩
  let T ← look read (names o)
  let (ok, log) ← (F.proof.verify (F.stmt T s₀ o) π).serve F.proof.oracle log
  pure (⟨o, ok ∧ F.admitted T v.lists o, F.proof.extract log (F.stmt T s₀ o) π, v⟩, T)
/-- The tester asks its challenger for entries. -/
def tester (good : F.Stmt → F.proof.Wit → Prop) : Prog Place (fun _ => D.Entry) Prop := do
  let keys ← inside (each U fun _ => Γ.keygen)
  let s₀ ← sample (unif F.Salt)
  let (r, T) ← run names B keys s₀ fun β => P.at (aim (pub keys)) β <$> call β
  pure ((r.target aim users (pub keys)).isSome ∧ good (F.stmt T s₀ r.sub) r.wit)
/-- The forger holds the secret `k`, and makes an entry from the coins that it reads at that place. -/
def forging [Inhabited Γ.Sig] (u : Fin U) (pk : Γ.PK) (k : P.Secret) : Reading (Empty ⊕ Bytes)
    (Two (fun _ => Unit) fun _ => Option Γ.Sig) Place P.Coins (Bytes × Γ.Sig) := do
  let made ← inside (each U fun _ => Γ.keygen)
  let keys := update made u (pk, (made u).2)
  let (r, T) ← run names B keys (← sample (unif F.Salt))
    (fun β => (fun c => P.at (aim (pub keys)) β (P.make k c)) <$> call (Sum.inr β)) (sign := fun i m =>
      if i = u then call (Sum.inl (Sum.inr m)) else inside (Γ.sign (keys i).2 m))
  pure ((r.target aim users (pub keys)).elim default fun y => (y.2.2, decoded (P.trapdoor k) T r.sub r.wit y.2))
/-- It draws the secret first, and the coins of a place at the first read. -/
def forger [Inhabited Γ.Sig] (u : Fin U) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  aside (fun _ => unif P.Coins) (forging P names B aim users u pk (← sample (unif P.Secret)))
/-- The player asks its challenger for salts and entries. -/
def playing (keys : Fin U → Γ.PK × Γ.SK) (s₀ : F.Salt) :
    Reading F.List' (fun _ => F.Salt) Place D.Entry (Option F.Candidate) := do
  let (r, _) ← run names B keys s₀ (fun β => call (Sum.inr β)) (salt := fun l => call (Sum.inl l))
  pure ((r.target aim users (pub keys)).map fun y => ⟨r.sub, r.wit, y.2⟩)
@[inherit_doc playing] def player : F.Player (Option F.Candidate) :=
  ⟨_, do let keys ← each U fun _ => Γ.keygen; pure (aim (pub keys), keys), fun keys _ T s₀ =>
    (playing names B aim users keys s₀).via (given T)⟩

variable [Inhabited Γ.Sig]
/-- **The same advantages, with counted reads.** Tester, forger and player have the advantages of their whole-table forms,
and each reads at most `t + L` entries. -/
def Same : Prop := P.Lawful → Local names → ∀ aim users good u, let M := B.whole.machine
  (D.gap (Form.tester M aim users good) = gap P.make (tester P names B aim users good) ∧
    Γ.euf .closed (Form.forger M aim users u) = Γ.euf .closed (forger P names B aim users u) ∧
    inner (Form.player M aim users) = inner (player names B aim users)) ∧
  ∀ t L, B.Reads names t L → (tester P names B aim users good).Calls (fun _ => true) (t + L) ∧
    (∀ pk k, (forging P names B aim users u pk k).Calls (·.isRight) (t + L)) ∧
    ∀ keys s, (playing names B aim users keys s).Calls (·.isRight) (t + L)
/-- The three bounds with a digest, with `hides` in the place of each tester's advantage. They are claimed below, at the
advantages against Module-LWE. -/
def Bounds (hides : Prog Place (fun _ => D.Entry) Prop → ℝ) : Prop := ∀ n ε, Local names → Hashes B.whole n →
  let euf aim users u := Γ.euf .closed (forger P names B aim users u)
  (∀ addr : Γ.PK → Place, (∀ o e, F.place o e = addr e.1) → let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
    (F.proof.Extracts ε → advantage B.whole.machine ≤ ε n + ∑ u, (hides (tester P names B (aim u) (· = u) F.proof.rel) +
      euf (aim u) (· = u) u + inner (player names B (aim u) (· = u)))) ∧
    ∀ narrow, (∀ o w w' e, F.digest o w e = F.digest o w' e) → D.Binds narrow → F.Faithful → F.proof.Sound ε →
      advantage B.whole.machine ≤ ∑ u, (hides (tester P names B (aim u) (· = u) ⊤) + euf (aim u) (· = u) u +
        (ε n + D.wide narrow))) ∧
  (F.proof.Extracts ε → advantage B.whole.machine ≤ ε n + ∑ a, (hides (tester P names B (fun _ => a) ⊤ F.proof.rel) +
    ∑ u, euf (fun _ => a) ⊤ u + inner (player names B (fun _ => a) ⊤)))

/-! ## Module-LWE on demand -/
section Lattices
open Digest.Family
variable (p : Params)
/-- The advantage of a program that asks for samples `(a, ⟨k, a⟩ + e)` by their indices, with `a` uniform, and `k` and `e`
from centred binomial distributions, as in `mlweAdv`. -/
def lwe (test : Prog I (fun _ => (Fin p.rank → RP p) × RP p) Prop) : ℝ :=
  gap (fun (k : Secret p) (c : (Fin p.rank → RP p) × Coins p p.ηE) => (c.1, Digest.Family.lwe p k c.1 c.2)) test
/-- Hands out the values `z` in the order of first reads. -/
def hand {m : ℕ} [Nonempty E] (z : Fin m → E) (i : I) (s : (I → Option E) × ℕ) : Closed (E × (I → Option E) × ℕ) :=
  let x := if h : s.2 < m then z ⟨s.2, h⟩ else choice inferInstance
  pure ((s.1 i).elim (x, update s.1 i (some x), s.2 + 1) (·, s))
/-- **Few samples.** A program with `m` calls is a distinguisher on `m` samples. -/
def FewSamples (I : Type) [Fintype I] : Prop := ∀ (test : Prog I _ Prop) m, test.Calls (fun _ => true) m →
  lwe p test = mlweAdv p fun z : Samples p (Fin m) =>
    (fun b => decide b) <$> Env.closed.law (Prod.fst <$> test.serve (hand z) (fun _ => none, 0))
/-- Reduction `r` draws its own secrets first. For an entry it asks one sample for each column, and reads its own coins. -/
def mix (r : Fin p.width) (test : Prog Place (fun _ => KeyMatrix p) Prop) :
    Prog (Place × Fin p.width) (fun _ => (Fin p.rank → RP p) × RP p) Prop := do
  let k ← sample (unif (Fin p.width → Secret p))
  aside (fun _ : Place => unif (Fin p.width → Fin p.width → Coins p p.ηE × RP p)) (test.via fun β => do
    let z ← each _ fun c => call (R := Two _ _) (.inl (β, c))
    let y ← call (R := Two _ _) (.inr β)
    pure (stack p (fun c => (z c).1) fun r' c => if r' < r then Digest.Family.lwe p (k r') (z c).1 (y r' c).1
      else if r' = r then (z c).2 else (y r' c).2))
/-- A test on streams as a test on matrices: it writes each matrix over a stream of its own. -/
def overStreams (test : Prog Place (fun _ => Digest.Stream) Prop) : Prog Place (fun _ => KeyMatrix module) Prop :=
  aside (fun _ : Place => unif Digest.Stream) (test.via fun β => do
    let G ← call (R := Two _ _) (.inl β); pure (Digest.plant (← call (R := Two _ _) (.inr β)) G))
/-- The members of the family, and the module digest on streams, entry by entry. -/
def family (Place : Type) [Fintype Place] : Pointwise (familyDigest p Place) where
  Secret := Fin p.width → Secret p
  Coins := Fin p.width → (Fin p.rank → RP p) × (Fin p.width → Coins p p.ηE)
  trapdoor k := .of fun r t => small p (k r t)
  make k c := stack p (fun j => (c j).1) fun r j => Digest.Family.lwe p (k r) (c j).1 ((c j).2 r)
  bump (G : KeyMatrix p) := G + Matrix.fromRows 0 (p.Λ • 1)
@[inherit_doc family] def streams (Place : Type) [Fintype Place] : Pointwise (moduleDigest Place) where
  Secret := (family module Place).Secret
  Coins := (family module Place).Coins × Digest.Stream
  trapdoor := (family module Place).trapdoor
  make k c := Digest.plant c.2 ((family module Place).make k c.1)
  bump := addTo (Matrix.fromRows 0 (Digest.Λ • 1))
variable (X : Fips204.Xof) (b : Fips204.Bound) (Place U)
/-- **The family.** A test with `m` reads gives reductions that ask for `width · m` samples at most. -/
def FamilyBounds : Prop := (∀ (F : Form (mldsa65 X b) (familyDigest p Place)) names (B : Reader F U),
    Bounds (family p Place) names B fun test => ∑ r, lwe p (mix p r test)) ∧
  ∀ r (test : Prog Place _ Prop) m, test.Calls (fun _ => true) m → (mix p r test).Calls (fun _ => true) (p.width * m)
/-- **The module digest,** with at most `2 m` samples. The flat form that shows it is local. -/
def ModuleBounds : Prop := (∀ (F : Form (mldsa65 X b) (moduleDigest Place)) names (B : Reader F U),
    Bounds (streams Place) names B fun test => ∑ r, lwe module (mix module r (overStreams test))) ∧
  (∀ r (test : Prog Place _ Prop) m, test.Calls (fun _ => true) m →
    (mix module r (overStreams test)).Calls (fun _ => true) (2 * m)) ∧
  ∀ addr S, Local (F := shownForm X b addr S) fun o => o.1.map fun e => (addr e.1 : Place)
end Lattices
end Aggregate.Lazy
