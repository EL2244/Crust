-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Boolean
/-! # The zerocheck of the registered form -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Iop.Fields (K)
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

theorem verify_registered_spec {B : Bool8 K L} (hX : Files X) (hB : Fixed B)
    (hc : B.c = Aggregate.Circuit.Rounds.Circ.Slot.Each.eachCirc) (n cnt : Usize) (hn : n.val ≤ 14) (hs : cnt.val = B.s)
    (hs' : B.s ≤ 2 ^ n.val) (words : Array U64 27#usize) {w : ℕ → BitVec 64} (hw : ∀ i < 27, words.val[i]!.bv = w i)
    {l : link.BitClaim} {l₀ : Inner.Link L} (hl : PlanesIs l n.val l₀) {x : claims.Sample} {p₁ : ℕ → L} {v₁ : L}
    (hx : SampleIs x n.val 13 p₁ (drop n.val p₁) v₁) (h : Rep c (a + room n.val) k tr s m) :
    boolean.verify_registered tr n cnt words l x ⦃ r tr' => Agrees (Rep c a (cap - wE)) m (fun y o => ClaimIs y n.val o) r tr'
      ((tape c).half B n.val (oneCarry B n.val l₀ p₁ v₁ w (linksWords n.val (l₀.val, l₀.pl) none)) gz gk s) ⦄ := by
  obtain ⟨wp, bp, ⟨h1, h2, h3, h4⟩, hwt⟩ := hl
  refine half_spec hX hB n cnt hn hs hs' ⟨rfl, rfl, ⟨h1, h4⟩, fun _ e => (nomatch e), fun _ e => ?_,
    fun al p lw column a5 h5 h6 h7 => ?_, fun q row hq => value_some words hw row hq, hc, rfl⟩ h
  · cases e; exact ⟨hx.1, hx.2.2⟩
  · refine WP.spec_mono (known_spec hB (cw := 0) l none _ lw column a5 h2 h3 (fun _ e => nomatch e)
      (fun _ e => by cases e; exact hx.2.1) h5 Nat.one_pos h7) fun r hr => ?_
    have h6' : toL a5 = al 5 := h6
    rw [hr, oneCarry]
    simp only [Forms.linkWeight_planes l₀ hwt, h6', Bool8.sampleWeight, drop]
    simp
    ring

end Refine.FlatRegistered.Code
