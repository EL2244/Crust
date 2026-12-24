import RobustTables.Witness.Names.OpensFacts
import RobustTables.Witness.Names.Dispute

/-! # The bodies open beside a false term toward the seeds -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Release Bodies Disputes
open MoulinCores (Chal Valid)

/-- A false term toward the seeds meets neither tag of the cheater. So a dispute starts at the first position that opens, and it ends with an event. -/
theorem opensFalse_of (sh : StaysHeld) (sd : SaysDispute) (sj : SaysJudged) (ts : TrueSeeds) : OpensFalse := by
  intro p X C C' Q ε key g t fine ht j l e hC hj toss D m n w u r u' el set walk st hn sm tw bv h
  subst hC el
  rcases n with _ | n
  · obtain ⟨rfl, rfl⟩ : r = .ok (.inl w) ∧ u' = u := h
    exact ⟨st, rfl⟩
  have ch : Chained {j} C' g w u.2.2.1.desk := fun i hi => st.chained i (by rw [sdiff_empty]; exact (mem_sdiff.1 hi).1)
  have a : Near {j} C' key g t u toss D m w := ⟨⟨set, walk, ch, by omega, sm, bv⟩, st, tw⟩
  have once : (∑ i ∈ w.view.list.signers, if i ∈ ({j} : Finset p.Party) then t.seed else 0) = t.seed := by simp [hj]
  have zero := ts p X _ C' Q ε key g t fine u.2 set.sane st.zero j (fine.sub (mem_singleton_self j)) w.view (.ofNat 16 w.height)
  have tot : total g m w j = t.seed := by rw [a.total_eq fine hj, once, zero, zero_add]
  rw [List.range'_succ, release'] at h
  replace h := bind_does.1 h; obtain ⟨b, u₁, h₁, h⟩ := h
  obtain ⟨rfl, rfl⟩ := runs_streams (y := fun j => g.stream (.body w.view (.ofNat 16 w.height) j (w.chain j)))
    (fun j a t h => runs_hash (z := .body w.view (.ofNat 16 w.height) j (w.chain j)) h) h₁
  dsimp only at h
  replace h := bind_does.1 h; obtain ⟨no, u₂, h₂, h⟩ := h
  obtain ⟨rfl, hno, gno⟩ := runs_met h₂
  replace h := bind_does.1 h; obtain ⟨yes, u₃, h₃, h⟩ := h
  obtain ⟨rfl, hyes, gyes⟩ := runs_met h₃
  have miss (c : Bool) (good : Good {j} C' key g _ (.inl (.inr (.late (.tag w.view (.ofNat 16 w.height) j (.seed c (total g m w j)))))) u₃
      (g.tag w.view (.ofNat 16 w.height) j (.seed c (total g m w j)))) :
      g.tag w.view (.ofNat 16 w.height) j (.seed c (total g m w j)) ≠ (m j).2.2 (.ofNat 16 w.height) c := fun e => by
    have := (good walk.laid walk.within a.toAt.released).1 (e.trans ((a.sends hj).2.2 c))
    rw [right_seed, zero, tot] at this
    exact ht (Keyed.seed.inj this).2
  replace h := path_run_ite.1 h; rcases h with ⟨c, -⟩ | ⟨-, h⟩
  · exact (miss false (gno j) (mem_filter.1 (hno ▸ c ▸ hj : j ∈ filter _ _)).2).elim
  replace h := path_run_ite.1 h; rcases h with ⟨c, -⟩ | ⟨-, h⟩
  · exact (miss true (gyes j) (mem_filter.1 (hyes ▸ c ▸ hj : j ∈ filter _ _)).2).elim
  have s : Starts C' g u₃ (opened g m w) := ⟨a.toAt.ready paddedStep, walk.fixed, st.recalls, hj⟩
  have out {x v} (h₄ : Runs {j} C' Q key g _ (dispute (opened g m w)).run u₃ x v) : x = .error ⟨{j}, ∅⟩ ∧ EndsFalse t j w.view.list u₃.2 v.2 := by
    by_cases z : t.sketch = 0
    · obtain ⟨e₁, e₂, -, e₃⟩ := dispute_row_of sh sd sj fine z s (fun err => ht (tot.symm.trans ((a.toAt.total_eq fine termSums err hj).trans (zero _)))) h₄
      exact ⟨e₁, e₃, fun _ => e₂, fun n => (n z).elim⟩
    · obtain ⟨e₁, e₂, e₃⟩ := dispute_pair_of sh sd fine z s h₄
      exact ⟨e₁, e₃, fun n => (z n).elim, fun _ => e₂⟩
  replace h := bind_works.1 h; rcases h with ⟨x, h₄, rfl⟩ | ⟨_, u₄, h₄, -⟩
  · exact ⟨⟨_, rfl⟩, (out h₄).2⟩
  · cases (out h₄).1

end RobustTables.Witness.Names
