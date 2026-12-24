import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.FindRunRead
import MoulinMajority.Proof.Packed.FlowHands
import MoulinMajority.Proof.Packed.ProgPlan
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.PackedControls.GameCoverRead
import MoulinMajority.Witness.Runs.Pass
open Moulin
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Polynomial Moulin.Proof

theorem curve_fst (F : ℕ) (c : ℕ → Twin) (e : ℕ) : (curve F c e).1 = ∑ m ∈ range (F + 1), ((e : ℕ) : Fp) ^ m * (c m).1 := by
  simp only [curve, Prod.fst_sum, smul_eq_mul, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast]

theorem through_fst' {G : Setup} (s : Finset (Party G)) (g : Party G → Twin) (e : ℕ) :
    (through G.point s g e).1 = ∑ a ∈ s, (weight G.point s a e).1 * (g a).1 := by
  simp only [through, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]

theorem tcPack : Ok tc := setupOk.2.2
theorem tc_d : degree tc false = 2 := rfl

theorem read_a {γ : ℕ → Broadcast Gc} {o : Party Gc → PartyState Gc} {N : ℕ} (T : TrueUpTo tc γ o N) (hN : 2 ≤ N) {e s : ℕ}
    (he : e < Packed.roots tc) (hs : s < tc.slots) (h0 : (pointsOf tc o false bad (rest tc false + e)).1 ≠ 0) :
    (rootOf (fun j => (pointsOf tc o false j (rest tc false + e)).1 ^ 2) (pointsOf tc o false bad (rest tc false + e)).1).eval
      ((slotAt s : ℕ) : Fp) = aAt tc (values tc (pointsOf tc o)) e s := by
  have ht := tcPack
  have hx : rest tc false + e < place tc false (N + 1) := by
    have lt : rest tc false + e < top tc false := by
      rw [top_false, start_11]; unfold Packed.roots at he; omega
    have h3 : rest tc false + e < place tc false 3 := by rw [place_three]; unfold top at lt; simp at lt; omega
    exact h3.trans_le (place_mono tc false (by omega))
  obtain ⟨φ, ⟨c, hc⟩, hφ⟩ := Tru.place_deg ht T hN false hx
  set p := poly2 (fun m => (c m).1) with hpdef
  have hall : ∀ j : Party Gc, j ∈ holders tc false := fun j => Tru.mem_seats.2 (by simp [tc, Task.parties, Gc_on_zero])
  have hp : ∀ j : Party Gc, (pointsOf tc o false j (rest tc false + e)).1 = p.eval (xs j) := fun j => by
    rw [hφ j (hall j), hc, curve_fst, tc_d, poly2_eval]; rfl
  have h0' : p.eval (xs bad) ≠ 0 := by rw [← hp bad]; exact h0
  rw [show (fun j => (pointsOf tc o false j (rest tc false + e)).1 ^ 2) = fun j => p.eval (xs j) ^ 2 from funext fun j => by
    rw [hp j], hp bad, rootOf_eq p (poly2_natDegree _) h0', poly2_eval]
  have hv := (curves_values ht (pointsOf tc o)).2.2 s hs (rest tc false + e)
  have ht3 : through Gc.point (core tc false) (fun a => φ (Gc.point a)) (slotAt s) = φ (slotAt s) :=
    through_deg (core_injOn ht false) (fun a _ => (point_le ht.setup a).2) (by rw [(core_facts ht false).2]) ⟨c, hc⟩ (slotAt s)
  have e1 : along tc (pointsOf tc o) (slotAt s) false (rest tc false + e) = (φ (slotAt s)).1 := by
    unfold along
    rw [← ht3, Tru.through_fst, through_fst']
    exact sum_congr rfl fun j _ => by rw [hφ j (hall j)]
  show _ = values tc (pointsOf tc o) false (tc.slots * (rest tc false + e) + s)
  rw [← hv, e1, hc, curve_fst, tc_d]
end MoulinMajority.Packed.Ablation.Game.Cover
