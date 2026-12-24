import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Decoder.Proof.Search
import Aggregate.Outer.Statement.Indices
open Aggregate.Iop.Entries Aggregate.Iop.Mod.Indices

open Classical Finset
open Aggregate.Iop.Oracle Aggregate.Iop.Events Aggregate.Iop.Fidelity Aggregate.Iop.Placement
open Aggregate.Iop.Fidelity.Shown (System sorts Doms)

namespace Aggregate.Iop.Mod.Fidelity.End

open Aggregate.Iop.Fields (K E4)

theorem step4_facts {e : Entry} {s : Indices.Class} {n : ℕ} (hs : s.Holds n) (h : s.Step4 n e) :
    e.t < 2 ^ (s.lc - s.ln) ∧ ∀ o ∈ e.bm, o < 2 ^ s.ln := by
  obtain ⟨h1, h2, -, -⟩ := h
  have hH : s.H ≤ 2 ^ s.ln := by
    unfold Class.H; split_ifs; exacts [Nat.sub_le _ _, le_rfl]
  refine ⟨?_, fun o ho => lt_of_lt_of_le (h2 o ho) ((min_le_left _ _).trans hH)⟩
  have a : s.H * e.t < n := by
    have := (lt_min_iff.1 h1).2; omega
  exact lt_of_mul_lt_mul_left (a.trans_le hs.2.2) (Nat.zero_le _)

theorem gives_short (ρ : List sorts.Txt) (bm : Finset ℕ) (o : ℕ) :
    (gives (ρ.map Subtype.val) bm o).length ≤ 207 := by
  rw [gives, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ρ[#{o' ∈ bm | o' < o}]? with
  | none => simp
  | some a => exact a.2

end Aggregate.Iop.Mod.Fidelity.End
