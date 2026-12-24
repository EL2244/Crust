import RobustTables.Statement.Chain.Translator

/-! # Batches and the run for `u` on messages: the joined bound

The four steps to the game with ideal batches and an ideal run add their terms. The bounds of that game then hold for the translated adversary at its counts. -/
noncomputable section
namespace RobustTables.Chain
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open Firm Firm.Course
attribute [local irreducible] Pr Firm.game Firm.reduce Law.Calls forger latticeTerm endTerm floor factors Firm.Player.Calls Course.Player.Calls
  onMessages lately translate unshown shownGame price Batch.error

/-- The joined bound follows from the four steps, the counts of the translator and the two bounds of the game with ideal tools. -/
theorem onChain_of (h1 : LateLeaves) (h2 : ToRuns) (h3 : OverRuns) (h4 : TranslatorCalls) (h5 : ShownStep) (h6 : InNumbers) (h7 : ToLattices) : OnChain := by
  intro p F Y C C' E R _ _ X code N ε hT d P h h' h'' m b a x fit dev cap hP n' n A bound
  have e1 := h1 p F Y C C' E R X code N ε hT (drawn 17 d) P h h' h'' m b a hP
  have e2 := h2 p F Y C C' E R X code N ε hT (drawn 17 d) P h h' h'' m b a hP
  have e3 := h3 p F Y C C' E R X code N ε hT (drawn 17 d) P
  obtain ⟨e4, c⟩ := h5 p Y.firm R C C' N ε (drawn 17 d) (fun w => translate X code (P w)) h n' n hT.joined.fine hT.course hT.least
    fun w => h4 p F Y C C' E R X code N ε hT _ (P w) h h' h'' m b a (hP w)
  have e5 := h6.1 p Y.firm d C C'.1 N ε x _ h n' n hT.joined.fine fit dev cap c
  obtain ⟨e6, k⟩ := h7 p Y.firm d C C'.1 N ε x _ h n' n hT.joined.fine fit dev cap c
  have e := e1.trans (add_le_add (e2.trans (add_le_add (e3.trans e4) le_rfl)) le_rfl)
  refine ⟨e.trans ?_, e.trans ?_, k⟩
  · simp only [bound]; linarith
  · simp only [bound]; linarith

end RobustTables.Chain
