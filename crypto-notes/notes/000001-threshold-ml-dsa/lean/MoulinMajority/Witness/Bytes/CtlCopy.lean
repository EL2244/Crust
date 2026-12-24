import MoulinMajority.Witness.Bytes.Spec
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals

theorem cc_upTo_true {G : Setup} (k : Kit G) {α β : Type} (f : CoordinatorProg G β → Log G → Prog (Call G) Reply α)
    (h : CoordinatorProg G β) : ∀ s : Log G, upToC k true f h s = upTo k f h s := by
  induction h with
  | ret y => intro s; simp [upToC, upTo]
  | draw p g ih => intro s; simp only [upToC, upTo]; congr 1; funext b; exact ih b s
  | ask x g ih =>
    intro s
    rcases x with x | (_ | q)
    · simp only [upToC, upTo, if_true]; congr 1; funext y; exact ih y _
    · simp only [upToC, upTo]; exact ih _ s
    · simp only [upToC, upTo]

theorem copies : Copies := by
  intro G k α β
  funext p
  induction p with
  | ret a => funext h s; cases h <;> simp [meetC, meet]
  | draw p g ih => funext h s; simp only [meetC, meet]; congr 1; funext b; rw [ih b]
  | ask x g ih =>
    funext h s
    rcases x with x | a
    · rcases x with w | z
      · simp only [meetC, meet]; congr 1; funext y; rw [ih y]
      · cases z <;> simp only [meetC, meet, true_and] <;> (try split_ifs) <;> (try rw [ih]) <;> (try (congr 1; funext y; rw [ih y]))
    · cases h with
      | ret y => simp only [meetC, meet]; rw [ih]
      | draw p f => simp only [meetC, meet]; rw [ih]
      | ask y f =>
        rcases y with y | (_ | q)
        · simp only [meetC, meet]; rw [ih]
        · simp only [meetC, meet]; rw [ih]
        · simp only [meetC, meet]; rw [cc_upTo_true]; congr 1; funext h s; rw [ih]
end MoulinMajority.OnBytes.Witness
