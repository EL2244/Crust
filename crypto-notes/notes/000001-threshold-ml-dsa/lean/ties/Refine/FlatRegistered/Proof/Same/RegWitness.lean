-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Game.RegWitness
import Refine.FlatRegistered.Proof.Same.RegGame
import Refine.Flat.Proof.Game.Mean
import Refine.Aggregate.Witness
import Aggregate.Flat.Proof.Hashed.PlayReg
/-! # The code of the registered form accepts -/
noncomputable section
namespace Refine.FlatRegistered.Listed
open Aeneas Aeneas.Std Result Classical Common Finset _root_.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.Aggregate (Sha Block bytes slice bytesOf bytesOf_length)
open Aggregate.Iop (Word)
open Aggregate.Registered (In system)
open Aggregate.Flat3 (Val)
open Aggregate.Flat (Addr)
open Aggregate.Flat.Ring (Stream)

theorem noDraw_of_plain {C V α : Type} : ∀ {p : Prog C (fun _ => V) α}, Refine.Flat203.Plain p → NoDraw p
  | .ret _, _ => trivial
  | .draw _ _, n => n
  | .ask _ _, n => fun v => noDraw_of_plain (n v)
theorem short : Short suite := by first | exact short_three | exact short_one
theorem control : Aggregate.Registered.Accepts suite := by
  first | exact Aggregate.Registered.accepts.1 | exact Aggregate.Registered.accepts.2
theorem honest (T) (x : Aggregate.Registered.Claim) (sig z) (a : x.Signed sig) (b : x.Filled T sig z) (e : x.Sums T z) :
    ∃ n ≤ 2 ^ 34, Hashed.Completes (system suite) (T, x) n (1 / 2 ^ 43) := by
  first
    | exact ⟨2 ^ 33, Nat.pow_le_pow_right two_pos (Nat.le_succ 33), Aggregate.Registered.onHash.1 T x sig z a b e⟩
    | exact ⟨_, le_rfl, Aggregate.Registered.onHash.2 T x sig z a b e⟩

/-- The inputs and outputs of both hashes are finite types. -/
theorem finite : Nonempty (Fintype (In suite)) ∧ Nonempty (Fintype (Slice U8)) ∧ Nonempty (Fintype Block) :=
  ⟨⟨inferInstance⟩, Refine.Aggregate.Witness.finite.2⟩

/-- A test vector of the standard meets the premises on valid signatures. -/
theorem signed : ∃ (T : Addr → Stream) (x : Aggregate.Registered.Claim) (sig z : _),
    Listable x.keys ∧ x.Signed sig ∧ x.Filled (pairsOf T) sig z ∧ x.Sums (pairsOf T) z := by
  first | exact signed_met Aggregate.Registered.complete.1 | exact signed_met Aggregate.Registered.complete.2.1

/-- A claim and a proof of the model as inputs of the code. -/
def playOf (x : Aggregate.Registered.Claim) (π : List Word × List Word) : Play :=
  ⟨keysOf x.keys, slice (bytesOf π.1), slice x.message, slice (objectOf x π)⟩

variable (refined : Refined) {h : Sha} {G : In suite → Val} {T : Addr → Stream} {x : Aggregate.Registered.Claim}
include refined

/-- What the model accepts on a list that can be registered, the code accepts. -/
theorem code_playOf (hf : frames.Frames h (both G T)) (hl : Listable x.keys) {π}
    (ha : Accepts G (Aggregate.Registered.verify suite (pairsOf T, x) π)) : code h (playOf x π) = ok (some x.pairs) := by
  obtain ⟨l1, l2, l3, laid, back, -⟩ := encoded short ha
  have keys : (playOf x π).keys = x.keys := (if_pos (keysOf_val hl).1).trans (keysOf_val hl).2
  have head : bytes (playOf x π).header.val = bytesOf π.1 := bytes_slice l1
  have object : bytes (playOf x π).object.val = objectOf x π := bytes_slice l3
  have read : (playOf x π).read = (x, π) := by
    rw [Play.read, keys, head, object, show bytes (playOf x π).message.val = x.message from bytes_slice l2, wordsOf_bytesOf, back]
  have eight : 8 ∣ (playOf x π).header.length :=
    ⟨π.1.length, by rw [← bytesOf_length, ← head, Refine.Aggregate.bytes_length]⟩
  rw [refined h G T hf, read, keys, object, if_pos ⟨hl, eight, laid, ha⟩]

/-- Under some function in place of SHA-512, the code accepts. -/
theorem plays_of : ∃ h y pairs, code h y = ok (some pairs) ∧ pairs ≠ [] := by
  obtain ⟨x, G, π, hl, ha⟩ := lone_accepted control (pairsOf fun _ _ => 0)
  exact ⟨_, _, _, code_playOf refined (apart.2 (both G fun _ _ => 0) fun _ => default) hl ha,
    pairs_ne (encoded short ha).2.2.2.2.2⟩

/-- For valid signatures, any slots for them and their digest, on a list that can be registered, a prover on bytes passes. -/
theorem completes_of [Fintype (Slice U8)] [Fintype Block] (hl : Listable x.keys) {sig z} (a : x.Signed sig)
    (b : x.Filled (pairsOf T) sig z) (e : x.Sums (pairsOf T) z) :
    ∃ n ≤ 27 * 2 ^ 34, SomeProver T n (1 / 2 ^ 43) fun h π => code h (playOf x π) = ok (some x.pairs) := by
  obtain ⟨n, hn, hc⟩ := honest _ x sig z a b e
  exact ⟨27 * n, Nat.mul_le_mul_left _ hn, serves_of (w := 216) (Φ := cells suite tag) frames_inj cells_width (by decide)
    (system suite).finite (system suite).inhabited (system suite).rel (system suite).verify (system suite).extract hc
    (fun _ => noDraw_of_plain plain_verify) T id _ fun G r π ha => code_playOf refined (apart.2 (both G T) r) hl ha⟩

end Refine.FlatRegistered.Listed
