import Refine.Yedoma.Statement.BatchForms
import Refine.Yedoma.Proof.Batch.Arith
import Refine.Yedoma.Proof.Deal.Steps
/-! # The sums of gates -/
namespace Refine.Yedoma.Proof.Forms
open Aeneas Aeneas.Std Rust yedoma Points Play
open Common (q Fq)
open Refine.SeedEngine (bit)
open _root_.ExactSeeds.Lines (num Bit)

theorem plus_cast {a b x : List ℕ} {c : ℕ} (h : plus a c b = some x) :
    x.length = a.length ∧ ∀ l < a.length, (x[l]! : Fq) = a[l]! + c * b[l]! := by
  unfold plus given at h
  split at h
  swap
  · cases h
  next g =>
  cases h
  refine ⟨by simp; omega, fun l hl => ?_⟩
  simp [hl, show l < b.length by omega, mul_comm]

theorem gate_numbers [X : Engine] {g : GateRun} {i r x r'} (h : Mind.gateNumbers g i r = some (x, r')) (bits : ℕ → List U64)
    (hb : ∀ k < 10, knownBits (g.bits[i]!)[k]! r = some (bits k, r)) : ∀ l < x.length, x[l]! = num 10 fun k => (bit (bits k) l).toNat := by
  simp only [Mind.gateNumbers, run_bind] at h
  obtain ⟨n, s, h0, h⟩ := h
  obtain ⟨-, -, -, e⟩ := Deal.reads_iff.1 h0
  obtain rfl : s = r := e
  have := foldlM_keeps (fun k (out : List ℕ) t => t = s ∧ ∀ l < out.length, out[l]! = num k fun k => (bit (bits k) l).toNat) h
    ⟨rfl, fun l hl => by simp at hl; simp [hl, num]⟩ ?_
  · simpa using this.2
  rintro k hk out _ out' t ⟨rfl, ih⟩ e
  simp only [List.length_range] at hk
  simp only [List.getElem_range, run_bind, run_entry, run_need, run_pure] at e
  obtain ⟨l, _, ⟨h1, e1⟩, w, _, ⟨h2, e2⟩, y, _, e3, _, _, ⟨-, e4⟩, e5⟩ := e
  cases e1; cases e2
  have := hb k hk
  rw [getElem!_pos g.bits i h1, getElem!_pos _ k h2, e3] at this
  cases this; cases e4; cases e5
  refine ⟨rfl, fun l hl => ?_⟩
  have hl : l < out.length := by simpa [Deal.addPlane] using hl
  have lt : ∀ j (f : ℕ → Bit), num j f < 2 ^ j := fun j f => by
    induction j with
    | zero => simp [num]
    | succ j ih =>
      have := Nat.mul_le_mul_right (2 ^ j) (Nat.le_of_lt_succ (ZMod.val_lt (f j)))
      rw [num, Finset.sum_range_succ, pow_succ]; unfold num at ih; omega
  have small := (lt (k + 1) fun k => (bit (bits k) l).toNat).trans_le (Nat.pow_le_pow_right (by omega) (show k + 1 ≤ 32 by omega))
  have step : num (k + 1) (fun k => ((bit (bits k) l).toNat : Bit)) =
      num k (fun k => ((bit (bits k) l).toNat : Bit)) + if bit (bits k) l then 2 ^ k else 0 := by
    rw [num, Finset.sum_range_succ]; cases bit (bits k) l <;> simp [num, ZMod.val_one]
  rw [← Nat.mod_eq_of_lt small, step, ← ih l hl]
  simp [Deal.addPlane, hl]

theorem _root_.Refine.Yedoma.Proof.gateForms : GateForms := by
  refine ⟨fun g i r x r' h => gate_numbers h, fun mu L leads own x h => ?_, fun a c b x h => by simpa using plus_cast h⟩
  obtain ⟨h1, h2⟩ := plus_cast h
  simp only [List.length_map] at h1 h2
  refine ⟨h1, fun l hl => ?_⟩
  rw [h2 l hl]
  cases leads <;> simp [hl] <;> ring

end Refine.Yedoma.Proof.Forms
