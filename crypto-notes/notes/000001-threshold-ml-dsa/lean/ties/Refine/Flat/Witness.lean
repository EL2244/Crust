import Refine.Flat.Main
import Refine.Flat.Proof.Witness.One
import Refine.Flat.Proof.Game.Prefix
import Refine.Flat.Proof.Game.Missed
import Refine.Aggregate.Witness
import Refine.Flat.Proof.Witness.Small
/-! # The premises are met, and the code accepts

Completes shows that true statements have accepted objects under a random function with fixed streams. Complete and Live
are controls: some function in place of SHA-512 makes the code accept, which says nothing on a random function. A
published key and signature meet the premises, for each kind. The games can be won against a code that accepts or fails. -/
noncomputable section
namespace Refine.Flat.Witness
open Aeneas Aeneas.Std Result Common Finset _root_.Aggregate Refine.Aggregate aggregate_flat_verify
open Aggregate.Reader (Val)
open Aggregate.Flat (Addr)
open Aggregate.Quantum.Tables (Layout Reader Budget)
open Aggregate.Flat.Ring (Stream)
open Fips204.Witness (verify65)

/-- **True statements have an accepted object.** Take keys that can be held, messages, and signers s with valid signatures, whose SampleInBall
ends within 264 bytes. With a digest, the signers must be placed under the streams T. Some prover with 14 · 2^32 calls of
SHA-512 makes an object on which the code returns the signers' pairs, but with a chance of 2^-35. No signer and no
named prover enters, so this holds too where valid signatures exist and nobody gives them. -/
def Completes : Prop := ∀ [Fintype (Slice U8)] [Fintype Block] (dig small : Bool) (list : Slice (Array U8 1952#usize)) messages
    (s : Finset ℕ) sig, let keys := list.val.map fun k => bytes k.val
  Holdable keys → (∀ n ∈ countOf messages, n = keys.length) → s.Nonempty → s ⊆ range keys.length →
  Aggregate.Flat.Claim.Signs ⟨keys, s, textOf messages, small⟩ sig → ∀ T : Addr → Stream, (dig → Placed T keys s) →
  SomeProver T (14 * 2 ^ 32) (1 / 2 ^ 35) fun h o => code dig h ⟨list, small, messages, o⟩ =
    ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf messages i)))
/-- A control. Take keys that can be held, messages, and signers s with valid signatures, whose
SampleInBall ends within 264 bytes. For each
table T of streams and each r there are a hash G and an object on which the code returns the signers' pairs. With a digest,
the signers must be placed. -/
def Complete : Prop := ∀ (dig small : Bool) (list : Slice (Array U8 1952#usize)) messages (s : Finset ℕ) sig,
  let keys := list.val.map fun k => bytes k.val
  Holdable keys → (∀ n ∈ countOf messages, n = keys.length) → s.Nonempty → s ⊆ range keys.length →
  Aggregate.Flat.Claim.Signs ⟨keys, s, textOf messages, small⟩ sig → ∀ (T : Addr → Stream) r, (dig → Placed T keys s) →
  ∃ (G : In → Val) (o : Slice U8), code dig (cells.withStreams.patch (both G T) r) ⟨list, small, messages, o⟩ =
    ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf messages i)))
/-- For each kind, the code accepts an object for the published key and a string that the published signature signs. -/
def Live : Prop := ∀ dig small, ∃ h list m o, code dig h ⟨list, small, .One m, o⟩ = ok (some [(verify65.pk, bytes m.val)]) ∧
  Fips204.verifyInternal Fips204.ml65 Fips204.real .least verify65.pk (bytes m.val) verify65.sig = some true
/-- A control: against a code that accepts the key that it is given, an adversary with no call wins surely. -/
def Winnable : Prop := ∀ b [Fintype (Slice U8)] [Fintype Block],
  onBytes (F := Aggregate.Flat.form b) (U := 1) (fun _ pk => ok (some [(pk, [])])) id (fun pk => pure (pk 0)) = 1

theorem completes : Completes := @fun _ _ dig small list m s _ hk hn h0 hs hsig T hp =>
  completes_of refined list small m s rfl hk hn h0 hs T hsig dig hp
theorem complete : Complete := fun dig small list m s _ hk hn h0 hs hsig T r hp =>
  complete_of refined list small m s rfl hk hn h0 hs T hsig dig r hp
theorem live : Live := fun dig small => by
  obtain ⟨list, m, e, hk, hv⟩ := published
  obtain ⟨G, o, h⟩ := complete dig small list (.One m) {0} (fun _ => verify65.sig) (e ▸ hk) nofun (singleton_nonempty 0)
    (by simp [e]) (fun i hi => by obtain rfl := mem_singleton.1 hi; rw [e]; exact ⟨.least, by decide, hv⟩) (fun _ _ => 0)
    (fun _ => default) fun _ => e ▸ placed_zero _
  exact ⟨_, list, m, o, by rw [h, e, sort_singleton]; rfl, hv⟩
theorem winnable : Winnable := fun _ => won _

/-- The inputs of the model's hash, and the inputs and outputs of SHA-512, are finite types. -/
theorem finite : Nonempty (Fintype In) ∧ Nonempty (Fintype (Slice U8)) ∧ Nonempty (Fintype Block) :=
  ⟨⟨inferInstance⟩, Refine.Aggregate.Witness.finite.2⟩
/-- Each function in the place of SHA-512 meets the premise on files and frames. -/
theorem under (h : Sha) : ∃ G T, Under ⟨h, slice Tables.terms, slice Tables.constants⟩ G T :=
  let ⟨G, T, e⟩ := framed h; ⟨G, T, terms_slice, constants_slice, e⟩
/-- No frame is a proper prefix of another. -/
theorem prefixFree {z z' j j'} (h : 8 * j < cells.withStreams.width z) (h' : 8 * j' < cells.withStreams.width z')
    (e : cells.withStreams.frame z j <+: cells.withStreams.frame z' j') :
    cells.withStreams.frame z j = cells.withStreams.frame z' j' := by
  obtain ⟨s, e⟩ := e
  rw [← e, List.length_eq_zero_iff.1 (prefix_free z z' j j' s h h' e), List.append_nil]
/-- Each quantum program that ends with the inputs of a check gives a reader and its shadow, in each form with one salt. The
reader keeps the counts of the program. -/
theorem shadows {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} [Subsingleton F.Salt]
    {U : ℕ} {Y : Layout F} [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
    {W P : Type} [Fintype W] {K : ℕ} (read : P → F.Sub × F.proof.Pf) (start) (s₀ : F.Salt) (tree : (Fin U → Γ.PK) →
      Quantum.Program F.proof.In F.proof.Out W K (F.Call U ⊕ (Place ⊕ Y.J)) (Two Form.Call.Answer Y.Value) P) :
    let B : Reader U Y W K := ⟨start, fun pk => (tree pk).mapOut read⟩
    OnCells.model read (fun pk T => (Quantum.Tables.given (Y.both T s₀) (tree pk)).shadow start) = B.whole.shadow ∧
      ∀ b : Budget, _root_.Quantum.mass start = 1 → (∀ x π, (F.proof.verify x π).Calls (fun _ => true) b.c) →
        (∀ pk, Quantum.Spends (Law.Plain Sum.isRight · 1) (tree pk) b.q b.d b.n b.t b.e ∧
          Law.Calls (· matches .inl (.inr _)) (tree pk).skel b.m) → (∀ y, (Y.names (read y).1).length ≤ b.L) → B.Meets b :=
  ⟨shadow_met read start s₀ tree, fun _ h1 hc h hL => ⟨h1, hc, fun pk =>
    ⟨sp_mapOut _ _ _ _ _ _ _ _ (h pk).1, calls_mapOut _ _ _ _ (h pk).2, ends_mapOut _ _ hL _⟩⟩⟩
/-- The values of the model's hashes form groups. -/
theorem groups : Nonempty (AddCommGroup Val) ∧ Nonempty (AddCommGroup (Fin 216 → Iop.Word)) :=
  ⟨⟨inferInstanceAs (AddCommGroup (Fin 110 → Fin (2 ^ 64)))⟩, ⟨inferInstanceAs (AddCommGroup (Fin 216 → Fin (2 ^ 64)))⟩⟩
/-- With no call, the quantum errors of all forms are under 1. -/
theorem smallErrors : Aggregate.Flat.quantumError 1 1 0 0 0 < 1 ∧ Aggregate.Flat.digestQuantumError 1 1 0 0 0 < 1 ∧
    Aggregate.Flat3.quantumError 1 1 0 0 0 < 1 ∧ Aggregate.Registered.quantumError Aggregate.Registered.three 1 1 0 0 0 < 1 ∧
    Aggregate.Registered.quantumError Aggregate.Registered.one 1 1 0 0 0 < 1 := quantum_small
/-- A control, with no honest key and no query: both kinds of quantum bounds are false of a code that fails, the first where the error
with no call is under 1. So some reader meets their premises in each form whose verifier keeps its count of calls. By the digest it
breaks only the bound that pays the error for each key. -/
theorem failingShadow {Γ : Scheme} [Inhabited Γ.Sig] {P : Type} (y : P) (ε : ℕ → ℕ → ℕ → ℝ) (c : ℕ) :
    (∀ (F : Form Γ (noDigest Γ.Sig)) [Fintype F.proof.In] [AddCommGroup F.proof.Out] ext (read : P → F.Sub × F.proof.Pf) sha,
      ε 0 0 0 < 1 → ¬ PlainOnCode (fun _ _ => fail .panic) ε c ext read sha) ∧
    ∀ (D : DigestScheme Addr) (F : Form Γ D) [Fintype F.proof.In] [AddCommGroup F.proof.Out] [Fintype D.Entry] [Nonempty D.Entry]
      [Nonempty F.proof.Wit] (L : Lazy.Pointwise D) names p write ext addr wide (read : P → F.Sub × F.proof.Pf) sha,
      ¬ DigestOnCode (fun _ _ => fail .panic) ε c L names (.streams p write) ext addr wide read sha :=
  ⟨fun _ _ _ _ _ _ h => not_onCode h _ _ _ _ y, fun _ _ _ _ _ _ ⟨w⟩ _ _ _ _ _ _ _ _ _ =>
    not_digest _ _ _ _ _ (streams_serve _ _) w _ _ _ _ _ y⟩
/-- A control: a code that fails loses, even with no honest key. -/
theorem failing {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) [Fintype (Slice U8)]
    [Fintype Block] : onBytes (F := F) (U := 0) (fun _ _ => fail .panic) id (fun _ => pure ()) = 1 := failed F
/-- A control on extraction: in each form a code that fails on y is caught surely. So is one that accepts y while the
extractor finds nothing in any log, which only the registered form's witnesses meet, by the test on sizes. No control
shows the extractor itself finding nothing. -/
theorem caught {C Y : Type} {w : ℕ} [Fintype C] [Fintype (Slice U8)] [Fintype Block] (Φ : Framing C) (T)
    (check : Y → Prog C (fun _ => Fin w → Iop.Word) Prop) (found) (y : Y) :
    missed Φ T (fun _ _ => (fail .panic : Result (Option Unit))) check found (pure y) = 1 ∧
      ((∀ log, ¬ found y log) → missed Φ T (fun _ _ => ok (some ())) check found (pure y) = 1) :=
  ⟨missed_one _ _ _ _ _ _ (fun h r e => by simp at e) fun ⟨_, _, e⟩ => by simp at e,
    fun h => missed_one _ _ _ _ _ _ (fun _ r e => by obtain rfl := Result.ok.injEq.mp e; rfl) fun _ => h⟩

end Refine.Flat.Witness
