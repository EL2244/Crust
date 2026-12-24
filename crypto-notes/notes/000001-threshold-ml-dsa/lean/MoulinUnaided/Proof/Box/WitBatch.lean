import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Box.AlgCurve
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {s : State G} {r : ℕ} {j h : Party G} {u : Run G} {P : Finset (Party G)} {L : Seen G}
  {key : StoredShare}

theorem sum_pad {V : Type} [AddCommGroup V] (π : Streams G V) (P : Finset (Party G)) : ∑ j ∈ P \ G.C, pad π P j = 0 := by
  have e (j i : Party G) : (if j < i then π j i else if i < j then -π i j else 0) =
      (if j < i then π j i else 0) - if i < j then π i j else 0 := by
    rcases lt_trichotomy j i with l | rfl | l
    · rw [if_pos l, if_pos l, if_neg l.not_gt, sub_zero]
    · simp
    · rw [if_neg l.not_gt, if_neg l.not_gt, if_pos l, if_pos l, zero_sub]
  simp only [pad, e, sum_sub_distrib]
  rw [sum_comm, sub_self]
theorem wideP : Wide Moulin.Fp := wide_zmod _ (by norm_num)
theorem wideQ : @Wide Fq (@ZMod.instField q ⟨prime_q⟩) := @wide_zmod q ⟨prime_q⟩ (by norm_num)

theorem step_entered {x pool d dw a} (e : s.place r j = ⟨L, .entered x pool⟩) : s.step r j u (.sums d dw a) =
    pure (some (.quiet, s.echo r j ⟨.sums d dw a :: L, .coms 0 (x.sigma d) (.serve d dw pool)⟩)) := by
  simp only [State.step, e]
theorem batch_member {A π π' own three S} (_ : s.addBatch P key A π π' own three ∈ (S : Set _)) (hj : j ∈ P \ G.C) :
    (s.addBatch P key A π π' own three).2.place s.runs.length j = ⟨[], .entered (own j).entry.key
      ⟨A, weight Fq P j • s.sq key j + pad π' P j, fun i => ((own j).attempts i).map fun y => ⟨y, (three j i y).y1⟩⟩⟩ := by
  simp only [State.addBatch, State.start, update_self, if_neg (mem_sdiff.1 hj).2, if_pos (mem_sdiff.1 hj).1]
end MoulinUnaided.Box.Wit
