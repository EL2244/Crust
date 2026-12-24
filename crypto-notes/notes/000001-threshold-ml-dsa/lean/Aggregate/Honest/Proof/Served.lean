import Aggregate.Honest.Proof.Registration
import Aggregate.Honest.Proof.Sample
import Aggregate.Honest.Proof.ServedSig0
import Aggregate.Honest.Proof.ServedSig2
import Aggregate.Honest.Statement.Served

/-! # The two tests give an accepted aggregate -/

noncomputable section
namespace Aggregate.Honest.Sample
open Finset Aggregate.Iop Aggregate.Reader Aggregate.Built Fips204 Fips204.Witness Aggregate.Iop.Mod.Scheme

theorem valid {b pk sig} (h : verifies ml65 pk [98, 108, 111, 99, 107, 32, 55] sig [100, 101, 109, 111] true = true) :
    Valid (mldsa65 real b) pk message sig := by
  have := verifies_spec (.inr (.inl rfl)) h
  rw [verify, if_neg (by decide)] at this
  obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 this
  exact ⟨.least, hv.trans e⟩

theorem pairs : sub.pairs = [(0, message), (2, message)] := by
  have e : sub.indices 0 = {0, 2} := by
    rw [Sub.indices, show sub.entry 0 = claim.entries 0 from rfl, entry]
    decide
  have : ((range (innerCount sub.cls)).biUnion sub.indices).sort (· ≤ ·) = [0, 2] := by
    rw [show innerCount sub.cls = 1 from rfl, range_one, singleton_biUnion, e,
      show ({0, 2} : Finset ℕ) = [0, 2].toFinset from rfl]
    exact (List.toFinset_sort _ (by decide)).2 (by decide)
  show List.map _ _ = _
  rw [this]
  rfl

theorem three {T : KeyLists.Addr → Digest.Stream} {a b c x y z} (h : T (KeyLists.addr a) = x ∧ T (KeyLists.addr b) = y ∧
    T (KeyLists.addr c) = z) : ∀ k ∈ [(a, x), (b, y), (c, z)], T (KeyLists.addr k.1) = k.2 := by simpa using h

set_option maxRecDepth 100000 in
theorem whole_pairs (π) : (whole π).pairs = sub.pairs := by
  have c : (whole π).cls = sub.cls := rfl
  have e : (whole π).entry 0 = sub.entry 0 := by
    unfold Sub.entry
    show entryOf (((sub.bytes ++ Outer.bytesOf π).drop (1 + 0 * Mod.entryLen (KeyLists.listSize claim.shown))).take
      (Mod.entryLen (KeyLists.listSize claim.shown))) = entryOf ((sub.bytes.drop
      (1 + 0 * Mod.entryLen (KeyLists.listSize claim.shown))).take (Mod.entryLen (KeyLists.listSize claim.shown)))
    have h : Mod.entryLen (KeyLists.listSize claim.shown) = 2 := by
      rw [show KeyLists.listSize claim.shown = KeyLists.listSize claim.com from rfl, listSize_claim]; decide +kernel
    rw [h]; rfl
  show List.map _ (Finset.sort (Finset.biUnion (range 1) (whole π).indices) _) =
    List.map _ (Finset.sort (Finset.biUnion (range 1) sub.indices) _)
  rw [range_one, singleton_biUnion, singleton_biUnion, Sub.indices, Sub.indices, e, c]

attribute [local irreducible] key0 key1 key2 absent in
theorem served : Served := by
  refine ⟨fun _ => ⟨valid signed0, valid signed2⟩, ?_⟩
  intro F₀ file P sol b w x F he ha rel hr G Given
  obtain ⟨⟨T, hT⟩, reg⟩ := Reg.sound F₀ file P sol _ _ _ he (ha ▸ hr)
  have acc := Outer.Proof.complete _ sol claim _ ⟨opens, by rw [listSize_claim]; decide +kernel⟩ rel
  have g : Given T := ⟨hT (key0, x 0) (.head _), hT (key1, x 1) (.tail _ (.head _)),
    hT (key2, x 2) (.tail _ (.tail _ (.head _)))⟩
  refine ⟨⟨T, g⟩, acc, fun T s₀ π h => ?_⟩
  obtain ⟨taken, built⟩ := reg T (three h)
  exact ⟨⟨.inl (.head _), taken⟩,
    congrArg (List.map fun p : ℕ × Common.Bytes => (key sub.list p.1, p.2)) ((whole_pairs π).trans pairs),
    (if_pos trivial).trans (congrArg (Outer.Claim.mk · claim.shown claim.call (claim.bytes ++ Outer.bytesOf π)) built)⟩

end Aggregate.Honest.Sample
