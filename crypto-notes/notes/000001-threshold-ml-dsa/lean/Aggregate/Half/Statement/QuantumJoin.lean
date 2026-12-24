import Aggregate.Half.Statement.Joined
import Aggregate.Statement.QuantumPseudo
open Aggregate.Quantum.Tables Fips204

/-!
# The half aggregate with SHAKE256 as a random oracle, for quantum adversaries

The adversary queries the proof's hash in superposition, and in its other layers it queries SHAKE256 or reads streams.
With SHAKE256 fixed it is a reader of `Aggregate.Statement.QuantumTables`. Each forger of the bounds for readers is then one
quantum program that queries the oracle (`QuantumJoined`), and `FromLatticesQuantum` bounds its mean. `QuantumAveraged` gives
whole bounds in this model, and `AveragedByDigest` the classical bounds by the digest. There the term on ring-LWE is the advantage of one solver for each honest key, which holds
SHAKE256, streams and coins as random oracles of its own.

Limits. Addresses and the list's name keep the fixed SHAKE256. Lean counts slots, layers and calls, and no gates. A forger by extraction holds
the database of the compressed oracle and decodes one list, a forger by the digest holds keyed functions, and ring-LWE is
read with samples in superposition, at the costs that `Statement.QuantumTables` names. A pseudorandom function in place of a
private oracle adds a term. By the digest, the key of the function for coins is as large as the table from about 2^61 queries of SHAKE256 or
reads of the table. The costs pass the price of the lattice problems at category 3 from about 2^83 queries under a keyed
hash or `d q = 2^165` under the database, and from there the terms are a heuristic reading.
The limits of `FromLatticesQuantum` hold.
-/

noncomputable section
namespace Aggregate.Quantum
open Classical Common _root_.Quantum
variable {C V W Q Q' α : Type} [Fintype C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ}
  {A : Q → Type} {A' : Q' → Type}
/-- A routine on the other calls, beside the hash. -/
abbrev lower (p : Prog Q A α) : Prog (Q ⊕ C) (Two A fun _ => V) α := p.via fun x => call (Sum.inl x)
/-- The program with each of its other calls answered by the routine `ρ`, in layers too. -/
def reroute (ρ : (x : Q) → Prog Q' A' (A x)) : Program C V W K Q A α → Program C V W K Q' A' α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => reroute ρ (k b)
  | .ask (.inl x) k => after (lower (ρ x)) fun r => reroute ρ (k r)
  | .ask (.inr c) k => .ask (.inr c) fun v => reroute ρ (k v)
  | .act m op k => .act m op fun i => reroute ρ (k i)
  | .layer l f k => .layer l (if f = query then query else fun c => lower ((others (f c)).via ρ)) (reroute ρ k)
end Aggregate.Quantum

namespace Aggregate.Half
open Classical Common Common.Ladder MeasureTheory Aggregate.Form Function Finset Digest.Family _root_.Quantum Aggregate.Quantum
open Aggregate.Quantum.Tables hiding forger
open Quantum.Extract (empty Ends)
open Fips204 (real Bound Long xofOf world tables irregular loss outer)
open Aggregate.Flat (addr Addr)
open Aggregate.Flat.Ring (source)
variable {U : ℕ} {Place W : Type} [Fintype Place] [Fintype W] {K : ℕ} {D : DigestScheme Place} (P : Shape D)
  (names : Shown → List Place) (b : Bound)

/-! ## Adversaries -/
/-- Entries of the table and the empty salt, and all answers but those of the proof's hash. -/
abbrev Entries (D : DigestScheme Place) : Place ⊕ Unit → Type := Two (fun _ => D.Entry) fun _ => Unit
@[inherit_doc Entries] abbrev Open (U : ℕ) (D : DigestScheme Place) : Ask U ⊕ (Place ⊕ Unit) → Type := Two (Answer U) (Entries D)
/-- Calls of SHAKE256, requests to sign, reads, and the calls that layers may make. -/
def isHash : Ask U ⊕ (Place ⊕ Unit) → Bool := (· matches .inl (.inl _))
@[inherit_doc isHash] def isSign : Ask U ⊕ (Place ⊕ Unit) → Bool := (· matches .inl (.inr (.inl _)))
@[inherit_doc isHash] def isOracle (c : Ask U ⊕ (Place ⊕ Unit)) : Bool := isHash c || c.isRight
/-- What a run gives: the statement, the verdict and the digits. -/
abbrev Result := Shown × Prop × (ℕ → Digits flatRing)
/-- A program with SHAKE256 left open, which ends as a machine does. -/
abbrev OpenCore (U : ℕ) (D : DigestScheme Place) := Attacker (Fin U → Bytes) (Ask U ⊕ (Place ⊕ Unit)) (Open U D) Result
/-- The form and its layout when the table is `T`, and the answers to calls. -/
abbrev formAt (T : Bytes → Long) := P.form (shakeAt T) b
@[inherit_doc formAt] abbrev layoutAt (T : Bytes → Long) : Layout (formAt P b T) := .short _ names
@[inherit_doc formAt]
def answer (T : Bytes → Long) : (c : Ask U ⊕ (Place ⊕ Unit)) →
    Prog ((formAt P b T).Call U ⊕ (Place ⊕ Unit)) (Two Call.Answer (Entries D)) (Open U D c)
  | .inl (.inl y) => pure (T y)
  | .inl (.inr (.inl r)) => call (Sum.inl (Call.sign r.1 r.2))
  | .inl (.inr (.inr u)) => call (Sum.inl (Call.corrupt u))
  | .inr z => call (Sum.inr z)
/-- The places that a submission names, with the empty salt. -/
abbrev named (x : Shown) : List (Place ⊕ Unit) := .inr () :: (names x).map .inl
/-- The four values of SHAKE256 for each signer, as a hash. -/
def seen {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Long) (x : Shown) : Prog Q R Shake :=
  (fun L => shakeAt (tableOf L)) <$> (points x (x.signers.sort (· ≤ ·))).via hash

section Seekers
variable [i₁ : Fintype system.In] [i₂ : LinearOrder system.In] [i₃ : Inhabited system.Out] [i₄ : AddCommGroup system.Out]
instance (S : Shake) : Fintype (P.form S b).proof.In := i₁
instance (S : Shake) : LinearOrder (P.form S b).proof.In := i₂
instance (S : Shake) : Inhabited (P.form S b).proof.Out := i₃
instance (S : Shake) : AddCommGroup (P.form S b).proof.Out := i₄
variable (U D W K) in
/-- A quantum adversary that gets the honest keys alone. -/
structure Seeker where
  start : (regs system.In system.Out W K).Basis → ℂ
  tree : (Fin U → Bytes) → Program system.In system.Out W K (Ask U ⊕ (Place ⊕ Unit)) (Open U D) (Shown × system.Pf)
namespace Seeker
variable (B : Seeker U W K D) (g : Budget)
/-- The budget of a reader, where the `t` slots in `e` layers query SHAKE256 or read a stream, beside `h` classical calls of
SHAKE256 and `s` requests. Submissions have at most 1,024 signers. -/
def Meets (h s : ℕ) : Prop := mass B.start = 1 ∧ 1025 ≤ g.L ∧ 4096 ≤ g.c ∧ ∀ pk,
  Quantum.Spends (Law.Plain isOracle · 1) (B.tree pk) g.q g.d g.n g.t g.e ∧ Extract.Ends (fun y => #y.1.signers ≤ 1024) (B.tree pk) ∧
  let Few (o : Ask U ⊕ (Place ⊕ Unit) → Bool) := Law.Calls (Sum.elim o fun _ => false) (B.tree pk).skel
  Few Sum.isRight g.m ∧ Few isHash h ∧ Few isSign s
/-- The reader that it is when the table is `T`. -/
def «at» (T : Bytes → Long) : Reader U (layoutAt P names b T) W K := ⟨B.start, fun pk => reroute (answer P b T) (B.tree pk)⟩
/-- The adversary, the reads that make the statement, the values of SHAKE256 that the check takes, and the verifier. -/
def checked (pk : Fin U → Bytes) : Program system.In system.Out W K (Ask U ⊕ (Place ⊕ Unit)) (Open U D)
    (((Shown × system.Pf) × (Flat.Table × Shown) × Prop) × Shake) := Tables.closing (fun y : Shown × system.Pf => do
  let X ← look (E := Entries D) (fun z => lower (call (Sum.inr z))) (named names y.1)
  let x := (P.matrices (fun β => X (.inl β)) y.1, y.1)
  let S ← seen (fun c => lower (call (Sum.inl (Sum.inl c)))) y.1
  let v : Prog system.In (fun _ => system.Out) Prop := (@system S).verify x y.2
  pure ((y, x, ← v.via query), S)) (B.tree pk)
/-- `Reader.recording` and `Reader.hashing`, with SHAKE256 left open. -/
def recording : OpenCore U D := let s := g.q + (g.n + g.c)
  ⟨shortRegs _ _ (regs _ _ W K) s, empty B.start ∘ widen s, fun pk => shorten s (Steps.stepped (fun r R M =>
    (r.1.1.1, r.1.2.2, (@compiled r.2).extract R M r.1.2.1 r.1.1.2)) (B.checked P names pk) (fun _ => none) ∅)⟩
@[inherit_doc recording]
def hashing (k : Tables.Keyed fun _ : system.In => system.Out) : OpenCore U D := ⟨regs _ _ W K, B.start, fun pk =>
  .draw k.ω fun κ => Tables.hashed (k.tab κ) (fun r => (r.1.1.1, r.1.2.2, 0)) (B.checked P names pk)⟩
end Seeker
end Seekers

/-! ## Forgers, testers and solvers -/
/-- `Tables.code`, with the calls of SHAKE256 passed on to `hash`. -/
def openCode {I G κ β : Type} {RG : G → Type} (first : I → Prog G RG κ) (keys : κ → Fin U → Bytes × Bytes)
    (hash : Bytes → Prog G RG Long) (sign : κ → Fin U → Bytes → Prog G RG (Option Loose))
    (read : κ → (z : Place ⊕ Unit) → Prog G RG (Entries D z)) (last : κ → Result × Kept U → D.Table → Prog G RG β) :
    Code (Fin U → Bytes) (Open U D) Result I RG β where
  σ := κ × Kept U
  first i := (fun k => (fun j => (keys k j).1, k, [], [])) <$> first i
  host
    | .inl (.inl y), s => (·, s) <$> hash y
    | .inl (.inr (.inl r)), s => (·, s.1, r :: s.2.1, s.2.2) <$> sign s.1 r.1 r.2
    | .inl (.inr (.inr i)), s => pure ((keys s.1 i).2, s.1, s.2.1, i :: s.2.2)
    | .inr z, s => (·, s) <$> read s.1 z
  last r s := look (read s.1) (named names r.1) >>= fun X => last s.1 (r, s.2) fun β => X (.inl β)
variable (Wp : Lazy.Pointwise D) (aim : (Fin U → Bytes) → Place) (u : Fin U)
/-- Coins of entries, and the empty salt. -/
abbrev Private : Place ⊕ Unit → Type := Two (fun _ => Wp.Coins) fun _ => Unit
/-- `Tables.forging` on the oracle. It makes keys and signs under the other keys by calls of SHAKE256. -/
def openForging : Code (Fin U → Bytes) (Open U D) Result Bytes
    (Two (Two (fun _ : Bytes => Long) fun _ : Bytes => Option Loose) (Private Wp)) (Bytes × Loose) :=
  let lift {α : Type} (p : Asked α) := p.via fun c => call (R := Two _ (Private Wp)) (Sum.inl c)
  openCode names (fun pk => do
      let made ← lift (each U fun _ => up (keyH b))
      pure (update made u (pk, (made u).2), ← sample (unif Wp.Secret))) Prod.fst (fun y => lift (call (Sum.inl y)))
    (fun x i m => lift (if i = u then call (Sum.inr m) else up (signH b (x.1 i).2 m)))
    (fun x => fun
      | .inl β => (fun c => Wp.at (aim fun i => (x.1 i).1) β (Wp.make x.2 c)) <$> call (Sum.inr (Sum.inl β))
      | .inr y => call (Sum.inr (Sum.inr y)))
    fun x r t => pure (out P aim u inferInstance b (fun i => (x.1 i).1) (Wp.trapdoor x.2) t r)
/-- With no digest the table holds nothing. -/
def bare : Lazy.Pointwise (noDigest Loose) := { Secret := Unit, Coins := Unit, trapdoor := id, make := fun _ _ => (), bump := id }
/-- The forger around a core, with its coins from the keyed function `k`. -/
def querier (R : OpenCore U D) (k : Tables.Keyed (Private Wp)) : Querier := k.serves (R.inside (openForging P names b Wp aim u))
/-- `Tables.testing` on the oracle. If `strict` holds it tests the relation too, on the values of SHAKE256 that it reads. -/
def openTesting (strict : Prop) : Code (Fin U → Bytes) (Open U D) Result Unit
    (Two (fun _ : Place => D.Entry) fun _ : Bytes => Long) Prop :=
  let hash (y : Bytes) := call (R := Two (fun _ : Place => D.Entry) fun _ : Bytes => Long) (Sum.inr y)
  openCode names (fun _ => (each U fun _ => keyH b).via hash) id hash (fun x i m => (signH b (x i).2 m).via hash)
    (fun x => fun | .inl β => Wp.at (aim fun i => (x i).1) β <$> call (Sum.inl β) | .inr y => pure y)
    fun x r t => (fun S => (Run.target (F := P.form inferInstance b) aim (· = u) ⟨r.1.1, r.1.2.1 ∧ P.admitted t r.1.1, r.1.2.2,
      ⟨r.2.1, r.2.2, []⟩⟩ fun i => (x i).1).isSome ∧ (strict → @Shown.Holds S r.1.1 (P.matrices t r.1.1) r.1.2.2)) <$> seen hash r.1.1
/-- The solver of ring-LWE around a test of streams that calls SHAKE256. It writes matrices over streams and mixes in the
samples, and its private calls are coins, streams and SHAKE256. -/
def ringSolver (X : Attacker Unit (Addr ⊕ Bytes) (Two (fun _ => source.X) fun _ => Long) Prop) (r : Fin flatRing.width) :=
  (((X.inside (Tables.beside _ (writing source.write))).inside Tables.joined).inside
    (Tables.beside _ (mixing flatRing r))).inside Tables.joined
/-- Its advantage, with random oracles for its private calls. -/
def ringTerm (X : Attacker Unit (Addr ⊕ Bytes) (Two (fun _ => source.X) fun _ => Long) Prop) : ℝ :=
  ∑ r, Lazy.lwe flatRing (aside (fun | .inl _ => unif _ | .inr (.inl _) => unif _ | .inr (.inr _) => unif _)
    ((ringSolver X r).shadow ()))

/-! ## The claims -/
/-- The bound of `FromLatticesQuantum` at SHAKE128. -/
def priced (q d h N : ℕ) (𝒜 : Querier) : ℝ := let Wd := Fips204.world real.G b; let F := simulated real.G b 𝒜.shadow
  (√(stockBound ((_root_.Quantum.sharp q d h).under (2 * ·) 0) b.tries N (Wd.mlwe65 (Relaxed.toMlwe Wd F) +
    Wd.stmsis65 (Relaxed.toStmsis Wd F)) + irregular real.G b + Fips204.inner real.G b q d (h + 4) N) + outer q d N) ^ 2
/-- The forgers `f T` are the program `𝒜` on the oracle, with these counts, so that `Runs` names its solvers. The mean of their
chance is at most that bound. -/
def ReducesQuantum (q d h N : ℕ) (𝒜 : Querier) (f : ∀ T, (relaxedAt (xofOf T real.G) b).Forger (Bytes × Loose)) : Prop :=
  (∀ T pk, Same (f T pk) ((𝒜.shadow pk).via fun | .inl y => pure (T y) | .inr m => call (Sum.inr m))) ∧
  Fips204.Counts 𝒜 1 q d h N ∧
  let uf T := ENNReal.ofReal ((relaxedAt (xofOf T real.G) b).euf .closed (f T))
  Measurable uf ∧ (∫⁻ T, uf T ∂tables).toReal ≤ priced b q d h N 𝒜
/-- The values lie under a measurable function of the oracle whose mean is at most `x`. -/
def MeanUnder (adv : (Bytes → Long) → ℝ) (x : ℝ) : Prop :=
  ∃ g, Measurable g ∧ (∀ T, ENNReal.ofReal (adv T) ≤ g T) ∧ ∫⁻ T, g T ∂tables ≤ ENNReal.ofReal x
/-- The bounds on loops under which the lattice step holds, and the calls of SHAKE256 that a forger makes. -/
def Bounded : Prop := b.ball ≤ 256 ∧ b.bounded ≤ 1024 ∧ b.tries ≤ 13107
@[inherit_doc Bounded] def hashCalls (U h s : ℕ) : ℕ := h + 13 * U + (7 * b.tries + 2) * s + 4096

/-- A classical adversary with the verifier and the extractor, and with SHAKE256 left open. -/
def opened (A : Looker U D) (pk : Fin U → Bytes) : Prog (Ask U ⊕ (Place ⊕ Unit)) (Open U D) Result := do
  let r ← ((A pk).serve (keeps fun _ => unif system.Out) fun _ => none).via fun
    | .inl c => call (R := Open U D) (Sum.inl c) | .inr β => call (R := Open U D) (Sum.inr (Sum.inl β))
  let X ← look (E := Entries D) (fun z => call (Sum.inr z)) (named names r.1.1)
  let S ← seen (fun c => call (Sum.inl (Sum.inl c))) r.1.1
  (r.1.1, ·) <$> finish S (P.matrices (fun β => X (.inl β)) r.1.1, r.1.1) r.1.2 r.2
/-- **The classical bounds by the digest,** on the mean over SHAKE256, for an adversary with `n` calls of the proof's hash and
`t` reads. Each solver of ring-LWE asks for at most `t + 2050` samples. -/
def AveragedByDigest : Prop := ∀ (b : Bound) (U qH qS n t : ℕ) (A : Looker U tagged), Bounded b → A.Counts qH qS →
  (∀ pk, (A pk).Calls (·.isRight) n ∧ (A pk).Calls (Sum.elim Sum.isRight fun _ => false) t) →
  let P := digestShape b; let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u); let q := hashCalls b U qH qS
  let adv T := let F := @byDigest (shakeAt T) b
    advantage (Lazy.Reader.whole (F := F) fun pk _ => (A pk).via (routeOn T F)).machine
  let solver strict u r := Lazy.mix flatRing r (Streams.written source (aside (fun _ => unif Long)
    ((openTesting P (·.places) b planted (aim u) u strict).run (opened P (·.places) A) ())))
  let Wd := Fips204.world real.G b; let F u := simulated real.G b (callerOn P (aim u) u planted (·.places) b A)
  let rest u := Wd.mlwe65 (Relaxed.toMlwe Wd (F u)) + Wd.stmsis65 (Relaxed.toStmsis Wd (F u)) +
    (stockLoss b.tries q qS - 1 / 2 ^ 395 + irregular real.G b) + loss real.G b (q + 4) qS b.tries + 1 / 2 ^ 276
  MeanUnder adv (Flat3.error n + ∑ u, (∑ r, Lazy.lwe flatRing (solver True u r) + rest u)) ∧
  MeanUnder adv (U * Flat3.error n + ∑ u, (∑ r, Lazy.lwe flatRing (solver False u r) + rest u)) ∧
  ∀ strict u r, (solver strict u r).Calls (fun _ => true) (t + 2050)

section Claims
variable [Fintype system.In] [LinearOrder system.In] [Inhabited system.Out] [AddCommGroup system.Out]
variable (U W K)
/-- **The join for quantum adversaries.** The two shapes are the two forms. With the table fixed the adversary is a reader
within its budget, and the forgers of `DigestAt` and `PlainAt` are one quantum program each. -/
def QuantumJoined : Prop := ∀ (b : Bound) (g : Budget) (h s : ℕ) (u : Fin U), Bounded b →
  (∀ S M, @byDigest S b = (digestShape b).form S b ∧ @byExtraction S b M = (plainShape b M).form S b ∧
    nothing (Γ := relaxedAt S.X b) = bare) ∧
  (∀ (B : Seeker U W K tagged) kh kc, B.Meets g h s → let aim (pk : Fin U → Bytes) := addr (pk u)
    let at' := B.at (digestShape b) (·.places) b
    (∀ T, (at' T).Meets g) ∧ ReducesQuantum b g.t g.e (hashCalls b U h s) s
      (querier (digestShape b) (·.places) b planted aim u (B.hashing (digestShape b) (·.places) kh) kc) fun T =>
        (Tables.forger planted ((at' T).hashing kh (0 : ℕ → Digits flatRing)) aim (· = u) u kc).shadow) ∧
  ∀ M (B : Seeker U W K (noDigest Loose)) kc, B.Meets g h s → let at' := B.at (plainShape b M) (fun _ => [()]) b
    (∀ T, (at' T).Meets g) ∧ ReducesQuantum b g.t g.e (hashCalls b U h s) s
      (querier (plainShape b M) (fun _ => [()]) b bare (fun _ => ()) u
        (B.recording (plainShape b M) (fun _ => [()]) g) kc) fun T =>
        (Tables.forger (F := formAt (plainShape b M) b T) bare
          ((at' T).recording g (@compiled (shakeAt T)).extract) (fun _ => ()) (· = u) u kc).shadow
/-- **Whole bounds for quantum adversaries,** on the mean over SHAKE256: by extraction, and by the digest with the error paid
once or for each key. Each solver of ring-LWE has `t` slots in `e` layers, with routines of at most four calls. -/
def QuantumAveraged : Prop := ∀ (b : Bound) (g : Budget) (h s : ℕ) (a e : ℝ), Bounded b → 0 < a → 0 < e →
  let ε := Flat3.quantumError a e g.q g.d g.n; let H := hashCalls b U h s; let N := 2 * g.t + (g.m + 2 * g.L)
  (∀ M (B : Seeker U W K (noDigest Loose)) kc, B.Meets g h s → Keyed.Wise kc N → let P := plainShape b M
    MeanUnder (fun T => advantage (B.at P (fun _ => [()]) b T).whole.shadow.machine) (ε + ∑ u, priced b g.t g.e H s
      (querier P (fun _ => [()]) b bare (fun _ => ()) u (B.recording P (fun _ => [()]) g) kc))) ∧
  ∀ (B : Seeker U W K tagged) kh kc, B.Meets g h s → Keyed.Wise kc N → Keyed.Wise kh (2 * g.q + (g.n + g.c)) →
    let P := digestShape b; let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    let adv T := advantage (B.at P (·.places) b T).whole.shadow.machine
    let test (R : OpenCore U tagged) strict u := R.inside (openTesting P (·.places) b planted (aim u) u strict)
    let rest u := priced b g.t g.e H s (querier P (·.places) b planted (aim u) u (B.hashing P (·.places) kh) kc) + 1 / 2 ^ 276
    MeanUnder adv (ε + ∑ u, (ringTerm (test (B.recording P (·.places) g) True u) + rest u)) ∧
    MeanUnder adv (U * ε + ∑ u, (ringTerm (test (B.hashing P (·.places) kh) False u) + rest u)) ∧
    ∀ R ∈ [B.recording P (·.places) g, B.hashing P (·.places) kh], ∀ strict u r,
      (ringSolver (test R strict u) r).Caps (fun _ => true) 4 g.t g.e (4 * (H + 4096 + g.m + 2 * g.L))
/-- A control on counts alone: some adversary meets the budget with one slot for SHAKE256, and misses it with none. -/
def Seeks : Prop := ∃ B : Seeker U Unit 1 tagged, B.Meets ⟨0, 0, 0, 1, 1, 0, 1025, 4096⟩ 0 0 ∧ ¬ B.Meets ⟨0, 0, 0, 0, 1, 0, 1025, 4096⟩ 0 0
end Claims
end Aggregate.Half
