import Refine.MoulinMajorityFull.Proof.LevelSplitSeg
open MoulinMajority MoulinMajority.Approvals MoulinMajority.ByteBlame MoulinMajority.OnBytes
open MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
open scoped ENNReal
variable {G : Setup} {α β γ σ : Type}
variable {k : Kit G} {X : Tables} {h : (x : Call G) → σ → PMF (Approvals.Reply x × σ)}
  {last : α × Option β × Bool → σ → PMF Bool} {root : Prog (OnBytes.Play G) Play.Reply α} {ρ : γ → β × List ℕ}

abbrev CoordinatorP (G : Setup) (γ : Type) := Prog (ByteMove G ⊕ Option (Question G)) (Two ByteMove.Reply (Asks G)) γ
def envOf (k : Kit G) (X : Tables) (h : (x : Call G) → σ → PMF (Approvals.Reply x × σ)) (last : α × Option β × Bool → σ → PMF Bool)
    (root : Prog (OnBytes.Play G) Play.Reply α) (ρ : γ → β × List ℕ) (H : CoordinatorP G γ) (s : Wait G α root × OnBytes.Log G × σ) :
    PMF Bool :=
  (distOn (answersG k X h root) H s).bind fun e => restG k h last root (ρ e.1) e.2
def meetOf (h : (x : Call G) → σ → PMF (Approvals.Reply x × σ)) (last : α × Option β × Bool → σ → PMF Bool)
    (P : Prog (Call G) Approvals.Reply (α × Option β × Bool)) (t : σ) : PMF Bool :=
  (distOn h P t).bind fun r => last r.1 r.2
def cont (k : Kit G) (g : Option (Question G) → Prog (OnBytes.Play G) Play.Reply α) :
    CoordinatorProg G (β × List ℕ) → OnBytes.Log G → Prog (Call G) Approvals.Reply (α × Option β × Bool) :=
  fun h' s => meet k (g (OnBytes.asked h')) h' s

variable (hodd : ∀ a y b t, last (a, y, b) t = last (a, y, false) t)
include hodd

theorem seg_env (q : Question G) (fq : Asks G (some q) → CoordinatorP G γ)
    (hIH : ∀ r (a : ByteBlame.CorruptReply G) (g : Option (Question G) → Prog (OnBytes.Play G) Play.Reply α)
      (hp : Sub (.ask (.inr a) g) root) (lm le : OnBytes.Log G) (t : σ), Same lm le →
      meetOf h last (OnBytes.upTo k (cont k g) (ρ <$> fq r) lm) t =
        envOf k X h last root ρ (fq r) (.on (equivShrink _ ⟨.ask (.inr a) g, hp⟩), le, t)) :
    ∀ (P : Prog (OnBytes.Play G) Play.Reply α) (hP : Sub P root) (lm le : OnBytes.Log G) (t : σ), Same lm le →
      meetOf h last (meet k P (.ask (.inr (some q)) fun r => ρ <$> fq r) lm) t =
        (distOn h (seg k root q.1.1 P hP le) t).bind fun r => match r.1.1 with
          | .acts a e => envOf k X h last root ρ (fq { a with mute := a.mute ∪ r.1.2.cut }) (.on e, { r.1.2 with cut := ∅ }, r.2)
          | .ends a => envOf k X h last root ρ (fq idle) (.done a, r.1.2, r.2) := by
  intro P
  induction P with
  | ret a =>
    intro _ lm le t _
    simp only [meetOf, envOf, meet, seg, distOn, PMF.pure_bind]
    rw [hodd a none lm.odd t, distOn_done k X h last root a le t ρ]
  | draw p g ih =>
    intro hP lm le t s
    simp only [meetOf, meet, seg, distOn, PMF.bind_bind] at ih ⊢
    exact congrArg _ (funext fun b => ih b _ lm le t s)
  | ask x g ih =>
    intro hP lm le t s
    rcases x with x | a
    · rcases x with w | x
      · simp only [meetOf, meet, seg, distOn, PMF.bind_bind] at ih ⊢
        exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
      · rcases x with z | f | ⟨ρ', d⟩ | ⟨h', ct, y, i, j, lo, hi⟩ | ⟨j, d⟩ | ⟨c, cm, pr⟩ | c | ⟨c, o⟩ | ⟨y, n⟩ | ⟨c, o⟩
        · simp only [meetOf, meet, seg, distOn, PMF.bind_bind] at ih ⊢
          exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        · simp only [meetOf, meet, seg, distOn, PMF.bind_bind] at ih ⊢
          exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        · simp only [meetOf, meet, seg, distOn, PMF.bind_bind] at ih ⊢
          exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        · simp only [meetOf, meet, seg, distOn, PMF.bind_bind] at ih ⊢
          exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        · simp only [meetOf, meet, seg, distOn, PMF.bind_bind] at ih ⊢
          exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        · simp only [meetOf, meet, seg, links, OnBytes.asked, Option.elim] at ih ⊢
          by_cases hc : Holds q.1.1 (.reply c cm pr : ByteMove G)
          · simp only [hc, if_true]; exact ih none _ lm le t s
          · simp only [hc, if_false, distOn, PMF.bind_bind]
            exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        · simp only [meetOf, meet, seg, links, OnBytes.asked, Option.elim] at ih ⊢
          by_cases hc : Holds q.1.1 (.abort c : ByteMove G)
          · simp only [hc, if_true]; exact ih none _ lm le t s
          · simp only [hc, if_false, distOn, PMF.bind_bind]
            exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        · simp only [meetOf, meet, seg, links, OnBytes.asked, Option.elim] at ih ⊢
          by_cases hc : Holds q.1.1 (.sign c o : ByteMove G)
          · simp only [hc, if_true]; exact ih none _ lm le t s
          · simp only [hc, if_false, distOn, PMF.bind_bind]
            exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        · simp only [meetOf, meet, seg, distOn, PMF.bind_bind] at ih ⊢
          exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
        · simp only [meetOf, meet, seg, distOn, PMF.bind_bind] at ih ⊢
          exact congrArg _ (funext fun r => ih r.1 _ _ _ r.2 (s.after k _ r.1))
    · simp only [seg, distOn, PMF.pure_bind]
      rw [← s.2.2]
      exact hIH _ a g hP _ _ t s.cut0
end Refine.MoulinMajorityFull.Level
