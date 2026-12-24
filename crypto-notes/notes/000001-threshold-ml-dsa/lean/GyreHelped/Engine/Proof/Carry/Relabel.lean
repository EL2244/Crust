import GyreHelped.Engine.Proof.Steps
import Common.Tools.Prog
/-! # The game's host is the same program under any outer world

The game's host (`answerWith`) calls only its private oracles, never the outer world. So it is one program whatever type of calls
of the outer world it is written over: answering its calls of the outer world in any way, and passing its private oracles on,
gives the host written over the other type (`answerWith_relabel`). The simulator writes it over the bare layer's calls, and the
game over none. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField} {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L)
/-- The calls of the outer world answered by `f`, the private oracles passed on. -/
def relabel (f : (q : Q) → Prog (Q' ⊕ Oracle p L) (Two R' Oracle.Reply) (R q)) :
    (x : Q ⊕ Oracle p L) → Prog (Q' ⊕ Oracle p L) (Two R' Oracle.Reply) (Two R Oracle.Reply x)
  | .inl q => f q
  | .inr z => call (R := Two R' Oracle.Reply) (.inr z)
theorem ask_relabel (f : (q : Q) → Prog (Q' ⊕ Oracle p L) (Two R' Oracle.Reply) (R q)) (z : Oracle p L) :
    (ask (Q := Q) (R := R) z).via (relabel f) = ask z := by
  simp only [ask, via_call, relabel]
theorem shareOf_relabel (f : (q : Q) → Prog (Q' ⊕ Oracle p L) (Two R' Oracle.Reply) (R q)) (a : Name p) (j : Fin p.N)
    (named : ℕ → Fin p.M → Layer.Share L p.N) :
    (shareOf (Q := Q) (R := R) a j named).via (relabel f) = shareOf a j named := by
  simp only [shareOf, via_bind, via_each, via_pure]
  congr 1
  · congr 1; funext b; split
    · split
      · rfl
      · exact ask_relabel f _
    · rfl
theorem digest_relabel (f : (q : Q) → Prog (Q' ⊕ Oracle p L) (Two R' Oracle.Reply) (R q)) (k : PK) (m : Bytes) :
    (digest (fun x => (pure (H x) : Act p L Q R Out)) k m).via (relabel f) =
      digest (fun x => (pure (H x) : Act p L Q' R' Out)) k m := by
  rw [via_digest']; rfl

theorem stepPlan_relabel (f : (q : Q) → Prog (Q' ⊕ Oracle p L) (Two R' Oracle.Reply) (R q)) {κ : ℕ} {α : Type}
    (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq) (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq))
    (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ) (said : Log p) :
    (stepPlan (Q := Q) (R := R) mk j cv sent c mv x said).via (relabel f) = stepPlan (Q := Q') (R := R') mk j cv sent c mv x said := by
  unfold stepPlan
  split
  · rfl
  · split <;> simp only [via_pure, via_map, ask, via_call, relabel]

theorem procStep_relabel (f : (q : Q) → Prog (Q' ⊕ Oracle p L) (Two R' Oracle.Reply) (R q)) (ω : Table p L)
    (mv : Move p L) (n : PId) (s : State p L) :
    (procStep (Q := Q) (R := R) expandA sl plant ω mv n s).via (relabel f) = procStep (Q := Q') (R := R') expandA sl plant ω mv n s := by
  unfold procStep
  split
  · split
    · split
      · simp only [via_map, stepPlan_relabel]
      · rfl
    · rfl
  · split
    · split
      · simp only [via_map, stepPlan_relabel]
      · split <;> rfl
    · rfl
theorem via_mapM {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (h : (x : Z) → Prog Z' V' (V x)) (l : List α)
    (g : α → Prog Z V β) : (l.mapM g).via h = l.mapM fun a => (g a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]

/-- **The host is the same program under any outer world.** -/
theorem answerWith_relabel (f : (q : Q) → Prog (Q' ⊕ Oracle p L) (Two R' Oracle.Reply) (R q)) (ω : Table p L)
    (mv : Move p L) (s : State p L) :
    (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s).via (relabel f) =
      answerWith (Q := Q') (R := R') H expandA sl plant ω mv s := by
  cases mv with
  | coin x => simp only [answerWith, via_map, ask, via_call, relabel]
  | oracle x => simp only [answerWith, via_map, ask, via_call, relabel]
  | start j r t => rfl
  | keygen x r => rfl
  | join n ns => rfl
  | deal n nm => exact procStep_relabel expandA sl plant f ω _ n s
  | take n nm got => exact procStep_relabel expandA sl plant f ω _ n s
  | send n => exact procStep_relabel expandA sl plant f ω _ n s
  | shown n o => exact procStep_relabel expandA sl plant f ω _ n s
  | echo n => exact procStep_relabel expandA sl plant f ω _ n s
  | pass n => exact procStep_relabel expandA sl plant f ω _ n s
  | lists n Ls => exact procStep_relabel expandA sl plant f ω _ n s
  | sealed n Ls => exact procStep_relabel expandA sl plant f ω _ n s
  | toss n => exact procStep_relabel expandA sl plant f ω _ n s
  | nonce i => rfl
  | receive i r rc => rfl
  | accept i lab named =>
    simp only [answerWith]
    split <;> rfl
  | handoff n rq named =>
    simp only [answerWith]
    split
    · split
      · split
        · split
          · simp only [via_bind, via_pure, via_mapM]
            congr 1
            congr 1; funext g
            simp only [via_bind, via_pure, via_each]
            congr 1; congr 1; funext j
            split
            · split
              · rfl
              · simp only [ask, via_call, relabel]
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  | round1 a j msg =>
    simp only [answerWith]
    split
    · split
      · simp only [via_bind, shareOf_relabel, ask, via_call, relabel, via_pure]
      · rfl
    · rfl
  | round2 a j e =>
    simp only [answerWith]
    split
    · split
      · simp only [via_bind, shareOf_relabel, ask, via_call, relabel, via_pure, digest_relabel]
      · rfl
    · rfl
  | round3 a j psi psi' =>
    simp only [answerWith]
    split
    · split
      · simp only [via_bind, digest_relabel]
        congr 1; funext mu
        split
        · simp only [via_bind, via_sample, shareOf_relabel, ask, via_call, relabel, via_pure]
        · rfl
      · rfl
    · rfl
end GyreHelped.Engine
