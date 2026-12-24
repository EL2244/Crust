import MoulinMajority.Witness.Spec.NonzeroKey
/-! # A run that signs with a key, a matrix and a nonce other than 0, beside a corrupt party -/
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Correct
open Finset Shared.Games Moulin.Proof Common

/-- As NonzeroKey, with a corrupt party among the signers, and two honest signers hold different shares of the part of
the nonce mod q that z reads. So the premises of Opens and Rounds are met beside a corrupt party. In the witness the
committee has four parties at threshold 3, and all four make the key, run the batch and sign. The corrupt party is the
last one, so it neither deals nor rounds. It sends the values of the program, and its streams are 0, so its point of
each dealt sharing is 0. The table, the key and the nonce are those of NonzeroKey, with its limits, except that the
shares of the nonce lie on a line that is not constant. Each party still holds s1 mod q whole. -/
def NonzeroKeyBeside : Prop := ∃ (G : Setup) (g : Tables) (z : Play G) (v : Phase G), G.Ok ∧ Reached g z ∧
  (v.d.task.parties ∩ G.corrupt).Nonempty ∧ fixed g (fails v v.Completed (fun z A a o p σ ok => ¬ (v.Tested g z A a o p σ ok ∧
    ∃ i ∈ v.d.task.parties \ G.corrupt, ∃ j ∈ v.d.task.parties \ G.corrupt, ∃ k < 1280, (o i (.nonce v.τ) k).2 ≠ (o j (.nonce v.τ) k).2))
    (z.1, z.2.1)) = .pure true
/-- What party j holds in a plain batch t if all parties deal as the protocol says, on the streams T and with the dithers δ. -/
def holds {G : Setup} (t : Task G) (T : Table G) (δ : Party G → ℕ → Pair) (j : Party G) : PartyState G :=
  ⟨fun i => (T j i, T i j), fun d i => t.plan.entry t i ⟨fun l => (T i l, T l i), 0, 0⟩ d j, δ j⟩
/-- The true public part of the nonce in a plain batch a: the sum of the messages of all rounding parties, plus the
rounding of the values that the batch opened. The honest parties hold what the protocol gives on some streams, and a
corrupt rounding party sends what the protocol gives on the same streams, with the dither 0. -/
def Phase.TruePartBeside {G : Setup} (v : Phase G) (z : GameState G) (a : PrepRun G) : Prop :=
  let d := a.transcript; let t := d.task; let r := rounded v.d.task ((v.told v.τ).getD 0) 0
  t.slots = 0 ∧ ∃ T δ, (∀ j, ∀ e ∈ z.1.peerRun d j, z.1.own e = holds t T δ j) ∧ (∀ i ∈ G.corrupt, δ i = 0) ∧
    v.pub = both (fun k => roundedSum z.1 d v.τ k + ∑ i ∈ t.rounders ∩ G.corrupt,
      (t.plan.roundingMessage t i (holds t T δ i) (2816 * roundingPair d v.τ + k)).2) + (modq r.1, modq r.2)
/-- Tested, but for the honesty of the rounding parties: the public part counts the value of a corrupt one. -/
def Phase.TestedBeside {G : Setup} (v : Phase G) (g : Tables) (z : GameState G) (A : Mat) (a : PrepRun G) (o : Party G → OutputShares) (p : Pick) (σ : Sig)
    (ok : Prop) : Prop := let pk := v.key.pk A; let y := (v.y o).1
  ok ∧ 523776 < size (centred (scale p.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))) ∧
    #{k | p.c k ≠ 0} = 49 ∧ v.TruePartBeside z a ∧ (∀ m ≠ v.msg, Refused g pk m σ.ct σ.z) ∧
    ∃ s, z.2.Consistent A v.key s ∧ s.2 ≠ 0 ∧ σ.z = y + offset p.k + scale p.c (modq s.1) ∧
      ∀ l ≠ [], l.Sublist [y - v.pub.1, v.pub.1, offset p.k, scale p.c (modq s.1)] → Refused g pk v.msg σ.ct (σ.z - l.sum)
/-- As NonzeroKeyBeside, with a corrupt party that deals and rounds. So the premises of Opens are met there, and those
of Rounds are not. In the witness the committee has three parties at threshold 3 and the last is corrupt. Its streams
and all dithers are 0, so its dealings, its part of the mask and its rounded values are 0. The mask mod P is 30 at one
place, the public part is 0 there, and the message has 65 bytes. -/
def NonzeroKeyBesideDealer : Prop := ∃ (G : Setup) (g : Tables) (z : Play G) (v : Phase G), G.Ok ∧ Reached g z ∧
  (v.d.task.rounders ∩ G.corrupt).Nonempty ∧ fixed g (fails v v.Completed (fun z A a o p σ ok => ¬ (v.TestedBeside g z A a o p σ ok ∧
    ∃ i ∈ v.d.task.parties \ G.corrupt, ∃ j ∈ v.d.task.parties \ G.corrupt, ∃ k < 1280, (o i (.nonce v.τ) k).2 ≠ (o j (.nonce v.τ) k).2))
    (z.1, z.2.1)) = .pure true
end MoulinMajority.Correct
