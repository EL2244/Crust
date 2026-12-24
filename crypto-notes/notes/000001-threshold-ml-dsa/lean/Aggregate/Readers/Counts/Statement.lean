import Aggregate.Readers.Statement
import Aggregate.Statement.QuantumPseudo
/-! # The named quantum reductions: counts, bounds on families, and the sum at the tree game

`Aggregate.Readers.Statement` gives each form's quantum bound at named testers, forgers and players.
* `Counts` holds for every form. It counts reads of the table and of the salt, and requests. It counts no query of the hash,
  which a core answers from its database or its keyed function. `Prices` counts the database, 2^107.6 comparisons at
  `q = 2^64` and `d = n = 2^40` and 2^195 at `q = n = 2^96`, and a list decoding takes 2^86 to 2^106 gates. With no digest only
  the count of signatures has content, and a forger by extraction holds the fixed table whole, with its reads uncounted. Where
  the salt function is shown, no list is registered, and the player reads salts among its `t` slots.
* `FormsNear` says that the built forms read table and salt at named places alone. So `machines`, `areQuantum` and
  `noTable` apply to them. In the bounds as stated, the challenger of the inner game still draws table and salt function.
* The forms that show their digest get bounds in which any family of functions stands for the keyed ones: flat at 142 and 203
  bits, half, registered, the inner proof alone, and two layers near category 3, whose tester and player keep the database.
  The other two-layer forms and the tree keep exact keys. For coins on 2^64 places a key is as large as the table from about
  `t = 2^62` and costs above 2^132 steps (the search of `Readers.Statement`) from `t = 2^55`, and for a salt function from 2^59 and about 2^53. For unregistered
  keys it is larger than the table at once. `OnFamily` lets a family serve their forgers' coins and salts beside the database,
  at a term against a program that holds the database. No claim puts their testers on families.

Limits of the bounds on families. No family is named, and a term has content only at a named family with a short key. At
width 1 each honest key pays seven such terms, or five with the error paid once, and at width 2 (the inner proof alone) nine
or seven. The forger's is the usual game. In the
others the challenger draws 2^64 entries whole (2^79.4 bytes) and answers in superposition. With the error paid once, four of
them are against programs that hold the database, and a key of 256 bits leaves them void at `q = 2^96` with no cap on depth
(at a guess of 2^18 gates an evaluation).
The bound with no database pays the error for each key, and `U` has no cap: at 142 bits it is void from `U = 8192` at
`q = d = 2^64` and from `U = 32` at `q = 2^96`, `d = 2^40`, and at 203 bits from `U = 1024` at `q = d = 2^96`. These figures are values of the bound of Lemma 9
in proofs/aggregate.md, and no theorem states them. Honest signers are hedged, and no gates are counted. `Flat.Ring.source` stands in
`Aggregate.Flat.Proof.Stream`. -/

noncomputable section
namespace Aggregate
open Classical Common _root_.Quantum Form Aggregate.Quantum.Tables Digest.Family
open Aggregate.Iop.KeyLists (Addr addr)

namespace Quantum.Tables
variable {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D}
  (P : Lazy.Pointwise D) (Y : Layout F)
variable {Y} in
/-- Around the core `R`, tester and player make `t` reads in `e` layers and `m` classical reads. The forger's layers call
nothing, and it asks for `s` signatures at most. The player asks for `r` salts at most. -/
def Kept {U} (R : Core U Y) (t e m s r : ℕ) : Prop := ∀ aim users,
  (∀ good ks, Keyed.Wise ks (2 * t + m) → (tester P R aim users good ks).Caps (fun _ => true) 1 t e m) ∧
  (∀ u kc, (forger P R aim users u kc).Caps (fun _ => true) 0 t e s) ∧
  (playing R aim users).Caps Sum.isRight 1 t e m ∧ ∀ keys, Law.Calls Sum.isLeft ((playing R aim users).tree keys).skel r
variable {Y} in
/-- Around any core, the database included, a family may take the place of the forger's exact function for coins and salts,
at one term in the usual game, whose distinguisher holds what the core holds. -/
def OnFamily {U} (R : Core U Y) : Prop := ∀ t e m L aim users u (kc k : Keyed (Y.Coins P)), R.Reads t e m L →
  kc.Wise (2 * t + (m + L)) → let X := (R.inside (forging P aim users u)).inside (beside _ (signing Γ))
  X.Caps (fun _ => true) 1 t e (m + L) ∧ Γ.euf .closed (forger P R aim users u kc).shadow =
    Γ.euf .closed (forger P R aim users u k).shadow + told k (.pure (·.elim)) X
/-- Entries are made one by one, and the form reads table and salt at the named places alone. -/
def Near : Prop := P.Lawful ∧ Y.Local
variable [Fintype F.proof.In] [AddCommGroup F.proof.Out] (ext : Extractor F.proof)
/-- For a reader with `s` requests for signatures and `r` registrations, the reductions keep these counts, around
the core with the database and around each core with a keyed hash. -/
def CountsAt : Prop := ∀ U W K [Fintype W] [LinearOrder F.proof.In] [Inhabited F.proof.Out] (B : Reader U Y W K) b s r,
  let asks (o : F.Call U → Bool) (n : ℕ) :=
    ∀ pk, Law.Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) (B.tree pk).skel n
  B.Meets b → asks (· matches .sign ..) s → asks (· matches .register _) r →
    Kept P (B.recording b ext) b.t b.e (b.m + 2 * b.L) s r ∧
      ∀ kh w₀, Keyed.Wise kh (2 * b.q + (b.n + b.c)) → Kept P (B.hashing kh w₀) b.t b.e (b.m + 2 * b.L) s r
/-- **One proof with the digest in the clear, on families.** `hides` bounds each test of the table. With the error paid once,
the tester keeps the database. With the error paid for each key, no program holds one. `Pseudo` counts the forgers and the
testers with no database: `q + t` slots in `d + e` layers and `n + c + m + 2 L` classical calls. -/
def FamiliesAt (hides : Test Place D.Entry → ℝ) (ε : ℕ → ℕ → ℕ → ℝ) (addr : Γ.PK → Place) (wide : ℝ) : Prop :=
  ∀ U W K [Fintype W] [LinearOrder F.proof.In] [Inhabited F.proof.Out] (B : Reader U Y W K) b w₀ kf, B.Meets b →
  let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  (∀ u, Pseudo P (aim u) (· = u) B b w₀) ∧
  (∀ ks, Keyed.Wise ks (2 * b.t + (b.m + 2 * b.L)) → advantage B.whole.shadow.machine ≤ ε b.q b.d b.n + ∑ u,
    (hides (tester P (B.recording b ext) (aim u) (· = u) F.proof.rel ks) + forgerTerm P (aim u) (· = u) B w₀ u kf + wide)) ∧
  ∀ kt, let X u := openTester P (aim u) (· = u) B w₀ ⊤
    advantage B.whole.shadow.machine ≤ U * ε b.q b.d b.n + ∑ u, (hides (Keyed.serves kt (X u)) +
      (|told kt (planted P.make) (X u)| + |told kt (unif _) (X u)|) + forgerTerm P (aim u) (· = u) B w₀ u kf + wide)
/-- **Two layers with the digest in the clear, with forgers on a family.** Tester and player keep the database. -/
def ShownFamilyAt (hides : Test Place D.Entry → ℝ) (ε : ℕ → ℕ → ℕ → ℝ) (addr : Γ.PK → Place) : Prop :=
  ∀ U W K [Fintype W] [LinearOrder F.proof.In] [Inhabited F.proof.Out] (B : Reader U Y W K) b w₀ kf ks, B.Meets b →
  Keyed.Wise ks (2 * b.t + (b.m + 2 * b.L)) → let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u); let R := B.recording b ext
  (∀ u, Pseudo P (aim u) (· = u) B b w₀) ∧ advantage B.whole.shadow.machine ≤ ε b.q b.d b.n + ∑ u,
    (hides (tester P R (aim u) (· = u) F.proof.rel ks) + forgerTerm P (aim u) (· = u) B w₀ u kf + inner (player R (aim u) (· = u)))
/-- **Counts,** for every form, layout and extractor. -/
def Counts : Prop := ∀ (Γ : Scheme) [Inhabited Γ.Sig] (Place : Type) [Fintype Place] (D : DigestScheme Place) (F : Form Γ D)
  (P : Lazy.Pointwise D) (Y : Layout F),
  (∀ [Fintype F.proof.In] [AddCommGroup F.proof.Out] ext, CountsAt P Y ext) ∧ ∀ U (R : Core U Y), OnFamily P R
end Quantum.Tables

open Aggregate.Iop.Fidelity.Shown (System sorts) in
/-- **The built forms read at named places,** in the layouts of their bounds. -/
structure FormsNear : Prop where
  built : ∀ F b, Near (Lazy.streams Addr) (.short (Built.form F b Built.onRequest) Built.named) ∧
    Near (Lazy.streams Addr) (Built.saltReads F b)
  ring : ∀ F b, Near (Streams.pointwise RingForm.source Addr) (.short (RingForm.form F b Built.onRequest) RingForm.named) ∧
    Near (Streams.pointwise RingForm.source Addr) (RingForm.saltReads F b)
  high : ∀ F b, Near (Streams.pointwise High.source Addr) (.short (High.scheme F b) High.named)
  unregistered : ∀ F b, let P := Streams.pointwise (Streams.pairs 1008) Unregistered.Place
    Near P (.short (Unregistered.form F b Unregistered.onRequest) fun _ => List.finRange 1008) ∧ Near P (Unregistered.saltReads F b)
  tree : ∀ F J f b, Near Tree.pointwise (.short (Tree.scheme F J f b) Tree.named) ∧ Near Tree.pointwise (Tree.saltReads F J f b)
  alone : ∀ (β : Type) (ys : List (System β)) [Fintype (Iop.Oracle.Cell sorts)] [Fintype sorts.Val] b,
    Near (Lazy.streams Addr) (.short (Alone.shown ys b) Alone.Claim.places)
  flat : ∀ b S, Near (Streams.pointwise Flat.Ring.source Flat.Addr) (.short (Flat.byDigest b S) Flat.Shown.places)
  half : ∀ [Half.Shake] b, Near Half.planted (.short (Half.byDigest b) fun x : Half.Shown => x.places)
  registered : ∀ b, Near Registered.entries (.short (Registered.byDigest Registered.three b) Registered.Claim.places) ∧
    Near Registered.entries (.short (Registered.byDigest Registered.one b) Registered.Claim.places)

/-- The terms of ring-LWE for a table of streams, on the families `k` and `k'`. -/
abbrev Flat.onFamilies (k : Keyed fun _ : Flat.Addr => Own flatRing) (k' : Keyed fun _ : Flat.Addr => Flat.Ring.source.X) :
    Test Flat.Addr Flat.Ring.source.X → ℝ := streamTerm flatRing Flat.Ring.source.write k k'
/-- The bound on families for a flat proof that is read by its digest. -/
def Flat.DigestFamilies (b : Fips204.Bound) (S : ProofSystem (Table × Shown)) [Fintype S.In] [AddCommGroup S.Out]
    (ext : Quantum.Extractor S) (ε : ℕ → ℕ → ℕ → ℝ) : Prop :=
  let P := Streams.pointwise Ring.source Flat.Addr; let Y := Layout.short (byDigest b S) Shown.places
  ∀ k k', FamiliesAt P Y ext (onFamilies k k') ε Flat.addr (1 / 2 ^ 276)
/-- **One proof with a digest,** at 142 and at 203 bits a round. -/
def Flat.Families : Prop := ∀ b (a e : ℝ), 0 < a → 0 < e →
  (∀ [Fintype digestSystem.In] [AddCommGroup digestSystem.Out],
    DigestFamilies b digestSystem digestCompiled.extract (digestQuantumError a e)) ∧
  ∀ [Fintype Flat3.system.In] [AddCommGroup Flat3.system.Out],
    DigestFamilies b Flat3.system Flat3.compiled.extract (Flat3.quantumError a e)
/-- **The half form,** against relaxed unforgeability, for each hash of the signatures. -/
def Half.Families [Half.Shake] : Prop := ∀ b [Fintype system.In] [AddCommGroup system.Out] (a e : ℝ), 0 < a → 0 < e →
  let Y := Layout.short (byDigest b) fun x : Shown => x.places
  ∀ k k', FamiliesAt Half.planted Y compiled.extract (Flat.onFamilies k k')
    (Flat3.quantumError a e) Flat.addr (1 / 2 ^ 276)
/-- **The registered form.** -/
def Registered.Families {E : Type} [Field E] [Algebra Iop.Fields.K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)] : Prop :=
  ∀ b [Fintype (system c).In] [AddCommGroup (system c).Out] (a e : ℝ), 0 < a → 0 < e →
  let Y := Layout.short (byDigest c b) Claim.places
  ∀ k k', FamiliesAt entries Y (extract c) (Flat.onFamilies k k') (quantumError c a e)
    Flat.addr (3 / 2 ^ 276)
open Aggregate.Iop.Fidelity.Shown (System sorts) in
/-- **The inner proof alone,** for an ideal function on cells. -/
def Alone.Families : Prop := ∀ (β : Type) (ys : List (System β)) [Fintype (Iop.Oracle.Cell sorts)] [Fintype sorts.Val]
  [AddCommGroup sorts.Val], Reads ys → ∀ b (a e : ℝ), 0 < a → 0 < e → ∀ k k',
  FamiliesAt (Lazy.streams Addr) (.short (shown ys b) Claim.places) (compiled ys).extract (streamTerm module Digest.plant k k')
    (quantumError a e) addr 0
/-- **Two layers near category 3.** -/
def High.Families : Prop := ∀ F b [Fintype (scheme F b).proof.In] [AddCommGroup (scheme F b).proof.Out] (a e : ℝ), 0 < a → 0 < e →
  ∀ k k', ShownFamilyAt (Streams.pointwise source Addr) (.short (scheme F b) named) ((core F).keyed Flat3.cv).extract
    (streamTerm _ source.write k k') (quantumError a e) addr

namespace Tree
open Aggregate.Descent Aggregate.Tree.Rec
/-- The bound of `LayersAt` with 2^-276 and the player's chance in the tree game in place of the inner game. -/
def SumAt (F J f b) [Fintype (scheme F J f b).proof.In] [AddCommGroup (scheme F J f b).proof.Out] (Y : Layout (scheme F J f b))
    (a e : ℝ) : Prop := ∀ lose, Each pointwise Y (.streams _ source.write) 1703 fun B x ks kc hides _ =>
  let R := B.recording x ((check (fixed F f) J).keyed Aggregate.Reader.cv).extract
  ByKey pointwise B ks kc hides (quantumError a e x.q x.d x.n) R R (scheme F J f b).proof.rel addr fun aim u => 1 / 2 ^ 276 +
    (player R aim (· = u)).wins fun h y => Win (shape f) J (out (run F J f b) h (moveOf F J f b lose y))
/-- **The quantum bound at the tree game,** with the salt read as one value, or the salt function read in superposition. The
limits of `AtTreeGame` hold here too, and each reduction holds the database. -/
def QuantumAtTreeGame : Prop := ∀ (F₀ : Fixed) J f b (a e : ℝ), 0 < a → 0 < e → f.Tested →
  (∀ [Fintype (scheme F₀ J f b).proof.In] [AddCommGroup (scheme F₀ J f b).proof.Out],
    SumAt F₀ J f b (.short (scheme F₀ J f b) named) a e) ∧
  let F : Fixed := { F₀ with salting := shown }
  ∀ [Fintype (scheme F J f b).proof.In] [AddCommGroup (scheme F J f b).proof.Out], SumAt F J f b (saltReads F₀ J f b) a e
end Tree
end Aggregate
