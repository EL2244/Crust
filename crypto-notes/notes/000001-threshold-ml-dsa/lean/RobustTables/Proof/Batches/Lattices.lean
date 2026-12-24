import RobustTables.Proof.Batches.Leaves

/-! # The joined bound, down to the lattice problems -/
namespace RobustTables.Batch

/-- The three steps from batches on messages add their terms, and the bound in the lattice problems holds for the translated adversary at its counts. -/
theorem onLattices_of (s : Served) (o : OverRuns) (t : RobustTables.ToLattices) : OnLattices := by
  intro p F Y d C C' E X N P h h' h'' m b a ε x J fit dev cap calls
  have a₁ := lateLeaves p F Y C C' E X N (MoulinTables.drawn 17 d) P h h' h'' m b a ε J calls
  have a₂ := toRuns p F Y C C' E X N (MoulinTables.drawn 17 d) P h h' h'' m b a ε J (s p F Y C C' E X ε J) calls
  have a₃ := o p F Y C C' E X N (MoulinTables.drawn 17 d) P ε J
  refine (t p Y.firm d C C'.1 N ε x (fun w => translate X (P w)) h _ _ J.fine fit dev cap
    fun w => translatorCalls p F Y C C' E X _ (P w) h h' h'' m b a (calls w)).imp (fun a₄ => ?_) id
  exact a₁.trans ((add_le_add_left (a₂.trans (add_le_add_left (a₃.trans a₄) _)) _).trans_eq (by ring))

end RobustTables.Batch
