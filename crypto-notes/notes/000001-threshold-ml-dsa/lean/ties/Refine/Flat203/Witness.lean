import Refine.Flat203.Main
import Refine.Flat203.Proof.Witness
import Refine.Flat203.Proof.Game.Prefix
import Refine.Aggregate.Witness
/-! # The premises are met, and the code accepts, on held keys

Completes shows that true statements have accepted objects under a random function with fixed streams. Complete and Live
are controls: some function in place of SHA-512 makes the code accept, which says nothing on a random function. A
published key and signature meet the premises. -/
noncomputable section
namespace Refine.Flat203.Witness
open Aeneas Aeneas.Std Result Common Finset _root_.Aggregate Refine.Flat Refine.Flat.Witness aggregate_flat_verify_203
open Refine.Aggregate (Sha Block bytes slice)
open Aggregate.Flat3 (Val)
open Aggregate.Flat (Addr)
open Aggregate.Flat.Ring (Stream)
open Fips204.Witness (verify65)

/-- **True statements have an accepted object.** Take keys that can be held, messages, and signers s that are placed under
the streams T. Some prover with 27 · 2^30 calls of SHA-512 makes an object on which the code returns the signers' pairs, but with a chance of
2^-43: in the whole form for valid signatures whose SampleInBall ends within 264 bytes, and in the half form for triples
that the relaxed verifier accepts. No signer and no named prover enters. -/
def Completes : Prop := ∀ [Fintype (Slice U8)] [Fintype Block] (list : Slice (Array U8 1952#usize)) messages (s : Finset ℕ)
    (T : Addr → Stream), let keys := list.val.map fun k => bytes k.val
  let Passes (form : pins.Form) := SomeProver T (27 * 2 ^ 30) (1 / 2 ^ 43) fun h o => code form h ⟨list, messages, o⟩ =
    ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf messages i)))
  Holdable keys → (∀ n ∈ countOf messages, n = keys.length) → s.Nonempty → s ⊆ range keys.length → Placed T keys s →
  (∀ sig, Aggregate.Flat.Claim.Signs ⟨keys, s, textOf messages, false⟩ sig → Passes .Whole) ∧
  ∀ (w₁ : ℕ → Bytes) (z : ℕ → Fin 5 → Fin 256 → ℤ),
    (∀ i ∈ s, Half.Relaxed (keys.getD i []) (textOf messages i) (w₁ i) (z i)) → Passes .Half
/-- A control. Take keys that can be held, messages, and signers s that are placed under the streams T.
There are a hash G and an object on which the code returns the signers' pairs: in the whole form for valid signatures whose
SampleInBall ends within 264 bytes, and in the half form for triples that the relaxed verifier accepts. -/
def Complete : Prop := ∀ (list : Slice (Array U8 1952#usize)) messages (s : Finset ℕ) (T : Addr → Stream) r,
  let keys := list.val.map fun k => bytes k.val
  let Passes (form : pins.Form) := ∃ (G : In → Val) (o : Slice U8),
    code form (cells.withStreams.patch (both G T) r) ⟨list, messages, o⟩ =
      ok (some ((s.sort (· ≤ ·)).map fun i => (keys.getD i [], textOf messages i)))
  Holdable keys → (∀ n ∈ countOf messages, n = keys.length) → s.Nonempty → s ⊆ range keys.length → Placed T keys s →
  (∀ sig, Aggregate.Flat.Claim.Signs ⟨keys, s, textOf messages, false⟩ sig → Passes .Whole) ∧
  ∀ (w₁ : ℕ → Bytes) (z : ℕ → Fin 5 → Fin 256 → ℤ),
    (∀ i ∈ s, Half.Relaxed (keys.getD i []) (textOf messages i) (w₁ i) (z i)) → Passes .Half
/-- In each form, the code accepts an object for the published key and a string that the published signature signs. -/
def Live : Prop := ∀ form, ∃ h list m o, code form h ⟨list, .One m, o⟩ = ok (some [(verify65.pk, bytes m.val)]) ∧
  Fips204.verifyInternal Fips204.ml65 Fips204.real .least verify65.pk (bytes m.val) verify65.sig = some true

theorem completes : Completes := @fun _ _ list m s T hk hn h0 hs hp =>
  ⟨fun _ h => whole_completes refined list m s rfl hk hn h0 hs T hp h,
    fun _ _ h => half_completes refined list m s rfl hk hn h0 hs T hp h⟩
theorem complete : Complete := fun list m s T r hk hn h0 hs hp =>
  ⟨fun _ h => whole_complete refined list m s rfl hk hn h0 hs T hp r h,
    fun _ _ h => half_complete refined list m s rfl hk hn h0 hs T hp h r⟩
theorem live : Live := fun form => by
  obtain ⟨list, m, e, hk, hv⟩ := published
  obtain ⟨whole, half⟩ := complete list (.One m) {0} (fun _ _ => 0) (fun _ => default) (e ▸ hk) nofun
    (singleton_nonempty 0) (by simp [e]) (e ▸ placed_zero _)
  obtain ⟨_, -, _, -, _, -, r⟩ := Half.relaxes .least _ _ _ (by decide) hv
  cases form
  · obtain ⟨G, o, h⟩ := whole (fun _ => verify65.sig) fun i hi => by
      obtain rfl := mem_singleton.1 hi; rw [e]; exact ⟨.least, by decide, hv⟩
    exact ⟨_, list, m, o, by rw [h, e, sort_singleton]; rfl, hv⟩
  · obtain ⟨G, o, h⟩ := half (fun _ => _) (fun _ => _) fun i hi => by obtain rfl := mem_singleton.1 hi; rw [e]; exact r
    exact ⟨_, list, m, o, by rw [h, e, sort_singleton]; rfl, hv⟩

/-- The inputs of the model's hash, and the inputs and outputs of SHA-512, are finite types. -/
theorem finite : Nonempty (Fintype In) ∧ Nonempty (Fintype (Slice U8)) ∧ Nonempty (Fintype Block) :=
  ⟨⟨inferInstance⟩, Refine.Aggregate.Witness.finite.2⟩
/-- Each function in the place of SHA-512 meets the premise on files and frames. -/
theorem under (h : Sha) : ∃ G T, Under ⟨h, slice Tables.terms, slice Tables.constants⟩ G T :=
  let ⟨G, T, e⟩ := framed h; ⟨G, T, terms_slice, constants_slice, e⟩
/-- No frame is a proper prefix of another. -/
theorem prefixFree {z z' j j'} (h : 0 < cells.withStreams.width z) (h' : 0 < cells.withStreams.width z')
    (e : cells.withStreams.frame z j <+: cells.withStreams.frame z' j') :
    cells.withStreams.frame z j = cells.withStreams.frame z' j' := held_prefix_free h h' e
/-- A control: against a code that accepts the key that it is given, an adversary with no call wins surely, in both forms. -/
theorem winnable (b) [Fintype (Slice U8)] [Fintype Block] :
    onBytes (F := wholeD b) (U := 1) (fun _ pk => ok (some [(pk, [])])) id (fun pk => pure (pk 0)) = 1 ∧
      onBytes (F := halfD b) (U := 1) (fun _ pk => ok (some [(pk, [])])) id (fun pk => pure (pk 0)) = 1 := ⟨won _, won _⟩

end Refine.Flat203.Witness
