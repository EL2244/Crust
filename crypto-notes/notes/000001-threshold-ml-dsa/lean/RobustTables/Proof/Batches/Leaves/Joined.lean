import RobustTables.Statement.Batches.Translator

/-! # Robust Frazil on the engine: the joined bound

The three steps from batches on messages to the game with ideal batches add their terms. The bound in numbers then holds for the translated adversary at its counts. -/
noncomputable section
namespace RobustTables.Batch
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire

/-- The joined bound follows from the three steps, the counts of the translator and the bound in numbers. -/
theorem onBatches_of (h1 : LateLeaves) (h2 : ToRuns) (h3 : OverRuns) (h4 : TranslatorCalls) (h5 : RobustTables.InNumbers) : OnBatches := by
  intro p F Y d C C' E X N P h h' h'' m b a ε x hJ hB hfit hdev hN hP n' n
  have e1 := h1 p F Y C C' E X N (drawn 17 d) P h h' h'' m b a ε hJ hP
  have e2 := h2 p F Y C C' E X N (drawn 17 d) P h h' h'' m b a ε hJ hB hP
  have e3 := h3 p F Y C C' E X N (drawn 17 d) P ε hJ
  have e4 := h5.1 p Y.firm d C C'.1 N ε x (fun w => translate X (P w)) h n' n hJ.fine hfit hdev hN
    fun w => h4 p F Y C C' E X _ (P w) h h' h'' m b a (hP w)
  linarith

end RobustTables.Batch
