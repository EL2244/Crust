import Aggregate.Proof.Bounds
import Aggregate.Proof.Faithful
import Aggregate.Proof.Concrete
import Aggregate.Proof.Tree
import Aggregate.Proof.LazyLattice
import Aggregate.Proof.ThresholdQuantum
import Aggregate.Proof.Family
import Aggregate.Proof.TailFigures
import Digest.Main
import Aggregate.Proof.Quantum
import Aggregate.Proof.Threshold
import Aggregate.Proof.Relaxed
import Aggregate.Proof.RelaxedMore
import Aggregate.Proof.Tabled
import Aggregate.Proof.QuantumBuilt
import Aggregate.Proof.QuantumLists
import Aggregate.Proof.QuantumSteps
import Aggregate.Proof.Shown
import Aggregate.Proof.QuantumTables
import Aggregate.Proof.QuantumLattices
import Aggregate.Proof.QuantumKeys
import Aggregate.Proof.QuantumForms
import Aggregate.Proof.QuantumSolving
import Aggregate.Proof.QuantumFields
import Aggregate.Proof.QuantumThreshold
import Aggregate.Proof.QuantumWhole
import Aggregate.Proof.QuantumPseudo
import Aggregate.Proof.Streams
import Aggregate.Proof.OnStreams
import Aggregate.Proof.LazyShown
import Aggregate.Proof.LazyThreshold
/-! The theorems on aggregates. The claims stand in `Aggregate.Statement`. -/
namespace Aggregate
variable (Γ : Scheme) [Inhabited Γ.Sig] (Place : Type) [Fintype Place] (D : DigestScheme Place) (F : Form Γ D) (U : ℕ)
  (M : F.Machine U)
theorem twoLayer : TwoLayer Γ Place D F U M := Proof.twoLayer M
theorem byPosition : ByPosition Γ Place D F U M := Proof.byPosition M
theorem flatDigest : FlatDigest Γ Place D F U M := Proof.flatDigest M
theorem counts : Counts Γ Place D F U M := Proof.counts M
omit [Inhabited Γ.Sig] in
theorem extraction : Extraction Γ Place D F U := Proof.extraction
omit [Inhabited Γ.Sig] in
theorem soundness : Soundness Γ Place D F U := Proof.soundness
omit [Inhabited Γ.Sig] in
theorem atEachTable : Tabled F U := tabled
omit [Inhabited Γ.Sig] [Fintype Place] in
theorem meaning : Meaning Γ Place D F := Proof.meaning
omit [Inhabited Γ.Sig] [Fintype Place] in
theorem splits : Splits Γ Place D F := Proof.splits
omit [Inhabited Γ.Sig] [Fintype Place] in
theorem innerEmpty : InnerEmpty Γ Place D F := Proof.innerEmpty
theorem paidOnce : PaidOnce Γ Place D F U M := Proof.paidOnce M
theorem flat (F : Form Γ (noDigest Γ.Sig)) (M : F.Machine U) : Flat Γ F U M := Proof.flat M
end Aggregate

/-! The claims for ML-DSA-65 and the digest over a module, which stand in `Aggregate.Statement.Module`. -/
namespace Aggregate
variable (Addr : Type) [Fintype Addr] (X : Fips204.Xof) (b : Fips204.Bound) (U n : ℕ) (ε : ℕ → ℝ)
theorem moduleBinds : ModuleBinds Addr := moduleBinds_proof
theorem moduleHides : ModuleHides Addr := moduleHides_proof
omit [Fintype Addr] in
theorem flatBound : FlatBound X b U n ε := flatBound_proof X b U n ε
theorem flatDigestBound : FlatDigestBound Addr X b U n ε := flatDigestBound_proof X b U n ε Addr
theorem twoLayerBound : TwoLayerBound Addr X b U n ε := twoLayerBound_proof X b U n ε Addr
theorem byPositionBound : ByPositionBound Addr X b U n ε := byPositionBound_proof X b U n ε Addr
end Aggregate

/-! The claims on trees, which stand in `Aggregate.Statement.Tree`. -/
namespace Aggregate.Tree
theorem decodes {ι κ : Type} {P : ℕ} (T : Descent.Trapdoor ι κ) (t : Descent.Tuple ι κ P) : Decodes T t :=
  Proof.decodes T t
theorem top {ι κ : Type} {P : ℕ} {Γ : Scheme} {Place : Type} {D : DigestScheme Place} (F : Form Γ D)
    (S : Descent.Shape) (J : ℕ) : Top (ι := ι) (κ := κ) (P := P) F S J := Proof.top F S J
theorem layersAlone {S Pf X Y M : Type} [Fintype X] [Nonempty X] (true' : S → Prop) (V : S → Pf → Prop) (φ : X → Y)
    (out : S → M) : LayersAlone true' V φ out := Proof.layersAlone true' V φ out
end Aggregate.Tree

/-! The claims on quantum adversaries, which stand in `Aggregate.Statement.Quantum`. -/
namespace Aggregate.Quantum
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)
  [Fintype F.proof.In] [AddCommGroup F.proof.Out] (W : Type) [Fintype W] (K : ℕ)
theorem unchanged : Recorded F U W K := recorded_claim
theorem extraction : Extraction F U W K := extraction_claim
theorem soundness : Soundness F U W K := soundness_claim
theorem atEachTable : Quantum.Tabled F U W K := Quantum.tabled
variable [Inhabited Γ.Sig]
theorem twoLayer : TwoLayer F U W K := twoLayer_claim
theorem byPosition : ByPosition F U W K := byPosition_claim
theorem flatDigest : FlatDigest F U W K := flatDigest_claim
theorem flat (F : Form Γ (noDigest Γ.Sig)) [Fintype F.proof.In] [AddCommGroup F.proof.Out] : Flat F U W K := flat_claim
end Aggregate.Quantum

/-! The aggregate as a threshold signature, in `Aggregate.Statement.Threshold`. -/
namespace Aggregate.Silent
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)
theorem weighted : Weighted F U := Proof.weighted
theorem tallied : Tallied F U := Proof.tallied
theorem unforgeable : Unforgeable F U := Proof.unforgeable
theorem unforgeableQuantum [Fintype F.proof.In] [AddCommGroup F.proof.Out] {W : Type} [Fintype W] {K : ℕ} {encode whole}
    (M : Common.Threshold.Model (scheme F U encode whole)) (C ψ t) : UnforgeableQuantum (W := W) (K := K) M C ψ t :=
  Proof.unforgeableQuantum M C ψ t
end Aggregate.Silent

/-! The claims for each digest of the family, which stand in `Aggregate.Statement.Family`. -/
namespace Aggregate
open Digest.Main
variable (p : Digest.Family.Params) (Place : Type) [Fintype Place]
theorem familyBinds : FamilyBinds p Place :=
  Proof.familyBinds (familyDecoding p) (familyDecodingNarrow p) (familyWorldTrapdoor p)
theorem familyHides : FamilyHides p Place := Proof.familyHides (Digest.Main.familyHides p)
variable (X : Fips204.Xof) (b : Fips204.Bound) (U n : ℕ) (ε : ℕ → ℝ) (F : Form (mldsa65 X b) (familyDigest p Place))
  (A : F.Adversary U)
theorem familyTwoLayer : FamilyTwoLayer p Place X b U n ε F A := Proof.familyTwoLayer (Digest.Main.familyHides p)
theorem familyByPosition : FamilyByPosition p Place X b U n ε F A := Proof.familyByPosition (Digest.Main.familyHides p)
end Aggregate

/-! The claims on wide trapdoors, which stand in `Aggregate.Statement.Tail`. -/
namespace Aggregate
theorem tailBound (p : Digest.Family.Params) (Place : Type) [Fintype Place] : TailBound p Place := Tail.tailBound p Place
theorem ringFigures : RingFigures := Tail.ringFigures
theorem ringTails : RingTails := Tail.ringTails
end Aggregate

/-! The claims on tables that are read by calls, which stand in `Aggregate.Statement.Lazy`. -/
namespace Aggregate.Lazy
variable (Place : Type) [Fintype Place] (U : ℕ)
theorem same {Γ : Scheme} [Inhabited Γ.Sig] {D : DigestScheme Place} {F : Form Γ D} (P : Pointwise D) (names)
    (B : Reader F U) : Same P names B := Proof.same B
theorem familyBounds (p X b) : FamilyBounds Place U p X b := Proof.familyBounds (Digest.Main.familyHides p) U X b
theorem moduleBounds (X b) : ModuleBounds Place U X b :=
  Proof.moduleBounds (Digest.Main.familyHides _) Digest.Main.moduleAgrees U X b
theorem fewSamples (p : Digest.Family.Params) (I : Type) [Fintype I] : FewSamples p I := Proof.fewSamples
end Aggregate.Lazy

/-! The claims on relaxed forgery, which stand in `Aggregate.Statement.Relaxed`. -/
theorem Aggregate.relaxedByRules : Aggregate.Relaxed.ByRules := Aggregate.Relaxed.byRules
theorem Aggregate.relaxedOnIdealDraws : Aggregate.Relaxed.OnIdealDraws := Aggregate.Relaxed.onIdealDraws
theorem Aggregate.relaxedAtUniform : Aggregate.Relaxed.AtUniform := Aggregate.Relaxed.atUniform
theorem Aggregate.relaxedPublished : Aggregate.Relaxed.Published := Aggregate.Relaxed.published
theorem Aggregate.relaxedLifting : Aggregate.Relaxed.Lifting := Aggregate.Relaxed.lifting

/-! The claims on digests in the clear, which stand in `Aggregate.Statement.Shown`. -/
namespace Aggregate
variable (Addr : Type) [Fintype Addr] (X : Fips204.Xof) (b : Fips204.Bound) (U n : ℕ) (ε : ℕ → ℝ)
theorem shownAtTables : ShownAtTables Addr X b U n ε := shownAtTables_proof Addr X b U n ε
theorem familyPaidOnce (p : Digest.Family.Params) : FamilyPaidOnce Addr X b U n ε p :=
  familyPaidOnce_proof Addr X b U n ε p
theorem unread {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) :
    Unread U F := unread_proof U F
theorem Quantum.shown {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)
    [Fintype F.proof.In] [AddCommGroup F.proof.Out] (W : Type) [Fintype W] (K : ℕ) [Inhabited Γ.Sig] :
    Quantum.Shown F U W K := Quantum.shown_claim F U W K
end Aggregate

/-! The claim on tables of streams, which stands in `Aggregate.Statement.Streams`. -/
theorem Aggregate.Streams.carries {p : Digest.Family.Params} (S : Aggregate.Streams.Source (Digest.Family.KeyMatrix p))
    (Place : Type) [Fintype Place] : Aggregate.Streams.Carries S Place := Aggregate.Streams.Proof.carries S

/-! A form of the family on tables of streams, in `Aggregate.Statement.OnStreams`. -/
namespace Aggregate.Streams
variable {Γ : Scheme} {p : Digest.Family.Params} {Place : Type} [Fintype Place] (S : Source (Digest.Family.KeyMatrix p))
  (F : Form Γ (familyDigest p Place)) (names : F.Sub → Finset Place)
theorem exact : Exact S Place := Proof.exact S
theorem forgers : Forgers S Place := Proof.forgers S
theorem seldom : Seldom := Proof.seldom
theorem carried : Carried S F names := Proof.carried S F names
theorem bounds [Inhabited Γ.Sig] : Bounds S F names := Proof.bounds S F names
theorem quantumBounds [Inhabited Γ.Sig] : QuantumBounds S F names := Proof.quantumBounds S F names
end Aggregate.Streams

/-! The compressed oracle as a quantum program, in `Aggregate.Statement.QuantumBuilt` and `QuantumLists`. -/
theorem Aggregate.Quantum.isNamed (C V W : Type) [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V]
    [Fintype W] (K : ℕ) {Q : Type} (α β : Type) (A : Q → Type) : Aggregate.Quantum.Named C V W K α β A :=
  Aggregate.Quantum.named_claim C V W K α β A
theorem Aggregate.Quantum.shortens (C V W : Type) [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V]
    [Fintype W] (K : ℕ) {Q : Type} (α β : Type) (A : Q → Type) : Aggregate.Quantum.Shortens C V W K α β A :=
  Aggregate.Quantum.shortens_claim C V W K α β A

/-! The database as a sorted list, in `Aggregate.Statement.QuantumSteps`. -/
namespace Aggregate.Quantum.Steps
variable (C V W : Type) [LinearOrder C] [Fintype C]
theorem onLists : Lists C V := lists
variable [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {Q : Type} (α β : Type) (A : Q → Type) (K : ℕ)
theorem onCells : Cells C V W A K := cells
theorem stepByStep : Runs C V W α β A K := runs
theorem priceKept : Keeps C V W K := keeps
end Aggregate.Quantum.Steps

/-! Quantum adversaries that read the table, in `Aggregate.Statement.QuantumTables`, `QuantumLattices`, `QuantumKeys` and
`QuantumFields`. -/
namespace Aggregate.Quantum.Tables
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Y : Layout F}
theorem shortSalt : Layout.Short F := short F
theorem areQuantum [Inhabited Γ.Sig] (P : Lazy.Pointwise D) (R : Core U Y) (aim users) : Reductions P R aim users := reductions
variable [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out] {W : Type}
  [Fintype W] {K : ℕ} (B : Reader U Y W K) (b : Budget)
theorem sameGame : B.Given b := given_claim B b
theorem noneLost (A : Quantum.Adversary F U W K) : Whole Y A := whole Y A
theorem machines : B.Cores b := cores_claim B b
theorem requestsKept [Inhabited Γ.Sig] (P : Lazy.Pointwise D) (R : Core U Y) (aim users) :
    B.Ask b ∧ Requests P R aim users := ⟨ask, requests⟩
theorem priced [Inhabited Γ.Sig] (P ext ks kc) : Prices P B b ext ks kc := prices
theorem readerBounds [Inhabited Γ.Sig] (P ext ε ks kc) : Bounds P B b ext ε ks kc := bounds
theorem readerFlat [Inhabited Γ.Sig] {F : Form Γ (noDigest Γ.Sig)} {Y : Layout F} [Fintype F.proof.In] [LinearOrder F.proof.In]
    [Inhabited F.proof.Out] [AddCommGroup F.proof.Out] (B : Reader U Y W K) : Flat B := flat
theorem classicalReads (p) (I : Type) [Fintype I] : Listed p I ∧ OnFew p I := ⟨listed, classical⟩
theorem familyReads (p t e m) : FamilyHides Place p t e m := familyHides
theorem streamReads (p t e m) : StreamsHide Place p t e m := streamsHide
theorem keysExist : Keys := keys
theorem keysWritten : Written ∧ Fitted := ⟨written, fitted⟩
theorem exchanged {Z : Type} (V : Z → Type) [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (p) :
    Exchange V ∧ Tables.Alone V ∧ Applies p Place := ⟨exchange, alone, applies p Place⟩
theorem hidingOnFamilies (p) : Solving p Place := solving
theorem noTable (P : Lazy.Pointwise D) (aim users) (R : Core U Y) : NoTable P aim users R := innerGame R
theorem pseudorandom [Inhabited Γ.Sig] (P : Lazy.Pointwise D) (aim users w₀) : Pseudo P aim users B b w₀ := pseudo
theorem familyBounds [Inhabited Γ.Sig] (P : Lazy.Pointwise D) (w₀) : OnFamilies P B b w₀ := onFamilies
end Aggregate.Quantum.Tables

/-! Entries on demand, in `Aggregate.Statement.LazyShown` and `LazyThreshold`. -/
namespace Aggregate.Lazy
variable (Γ : Scheme) [Inhabited Γ.Sig] (Place : Type) [Fintype Place] (U : ℕ)
theorem counts {D : DigestScheme Place} {F : Form Γ D} (P : Pointwise D) (names) (B : Reader F U) : Counts P names B :=
  Proof.counts B
theorem paidOnce {D : DigestScheme Place} {F : Form Γ D} (P : Pointwise D) (names) (B : Reader F U) :
    PaidOnce P names B := Proof.paidOnce B
theorem familyPaidOnce (p) : FamilyPaidOnce Γ Place U p := Proof.familyPaidOnce p
theorem modulePaidOnce : ModulePaidOnce Γ Place U := Proof.modulePaidOnce
theorem shownAtTables (X b) : ShownAtTables Place U X b := Proof.shownAtTables X b
end Aggregate.Lazy
theorem Aggregate.Silent.onDemand {Γ : Aggregate.Scheme} {Place : Type} [Fintype Place] {D : Aggregate.DigestScheme Place}
    (F : Aggregate.Form Γ D) (U : ℕ) : Aggregate.Silent.OnDemand F U := Aggregate.Silent.Proof.onDemand
theorem Aggregate.Silent.hashedRequests {Γ : Aggregate.Scheme} {Place : Type} [Fintype Place] {D : Aggregate.DigestScheme Place}
    (F : Aggregate.Form Γ D) (U : ℕ) : Aggregate.Silent.Prefixed F U := Aggregate.Silent.Proof.prefixed

/-! The threshold reading for quantum adversaries that read the table, in `Aggregate.Statement.QuantumThreshold`. -/
namespace Aggregate.Silent
theorem unforgeableReaders {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
    {Y : Quantum.Tables.Layout F} [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out]
    [AddCommGroup F.proof.Out] {W : Type} [Fintype W] {K : ℕ} {list encode whole}
    (M : Common.Threshold.Model (Readers.Game U Y list encode whole)) (C) (A : Readers.Mover U Y W K list encode whole) (b) :
    Readers.Unforgeable M C A b := Readers.unforgeable M C A
theorem finderReaders {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
    {Y : Quantum.Tables.Layout F} [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out]
    [AddCommGroup F.proof.Out] {W : Type} [Fintype W] {K : ℕ} {list encode whole}
    (M : Common.Threshold.Model (Readers.Game U Y list encode whole)) (C) (A : Readers.Mover U Y W K list encode whole) (b) :
    Readers.Finds M C A b := Readers.finder_claim M C A
end Aggregate.Silent

/-! The bounds for readers at one form, in `Aggregate.Statement.QuantumForms`. -/
namespace Aggregate.Quantum.Tables
variable {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place]
theorem latticesSolve : Solved Place := ⟨fun p => ⟨solves_family p, solves_streams⟩, solves_module⟩
theorem formCloses {D : DigestScheme Place} {F : Form Γ D} (P Y Λ) [Fintype F.proof.In] [AddCommGroup F.proof.Out]
    (ext ε c addr) : Closes (F := F) P Y Λ ext ε c addr := closes
theorem plainCloses (F : Form Γ (noDigest Γ.Sig)) [Fintype F.proof.In] [AddCommGroup F.proof.Out] (ext ε c) :
    ClosesPlain ε c F ext := plainAt
end Aggregate.Quantum.Tables
