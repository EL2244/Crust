import SeedEngine.Setup.Proof.OneName
/-! A function that drops the name and the pair. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Function Classical Common Setting
open GyreHelped.Links (Nil)
namespace Drop
variable {G : Setting}

theorem tables (D : Prog (Empty ⊕ G.Label) (Two Nil (Label.Ans G)) Prop) (a) (h : OneKey D a)
    (T : (z : G.Label) → Option (Label.Ans G z)) (T' : (w : G.Rest) → Option w.Ans)
    (i : ∀ z : G.Label, (∀ p ∈ a, p = (z.1, z.2.1)) → T z = T' z.2.2) :
    (Prod.fst <$> D.serve (keeps (V := Nil) fun z => unif (Label.Ans G z)) T) =
      (Prod.fst <$> (D.via strip).serve (keeps (V := Nil) fun w : G.Rest => unif w.Ans) T') := by
  induction D generalizing a T T' with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b a (h b) T T' i)
  | ask c k ih =>
    rcases c with c | z
    · exact c.elim
    · have e := i z h.1
      have i' : ∀ z' : G.Label, (∀ p ∈ some (z.1, z.2.1), p = (z'.1, z'.2.1)) → T z' = T' z'.2.2 :=
        fun z' k => i z' fun p hp => (h.1 p hp).trans (k _ rfl)
      show Prod.fst <$> ((keeps (V := Nil) (fun z => unif (Label.Ans G z)) (.inr z) T).bind fun r => (k r.1).serve _ r.2) =
        Prod.fst <$> ((keeps (V := Nil) (fun w : G.Rest => unif w.Ans) (.inr z.2.2) T').bind fun r => ((k r.1).via strip).serve _ r.2)
      simp only [keeps]
      rw [← e]
      cases T z with
      | some v => exact ih v _ (h.2 v) T T' i'
      | none =>
        show Prog.draw _ _ = Prog.draw _ _
        refine congrArg₂ Prog.draw (by congr 1; exact Subsingleton.elim _ _) (funext fun v => ?_)
        show Prod.fst <$> (k v).serve _ _ = Prod.fst <$> ((k v).via strip).serve _ _
        refine ih v _ (h.2 v) _ _ fun z' k => ?_
        obtain ⟨n, p, w⟩ := z; obtain ⟨n', p', w'⟩ := z'
        cases k _ rfl
        by_cases c : w' = w
        · subst c; simp
        · have d : ((n, p, w') : G.Label) ≠ (n, p, w) := by simpa using c
          simpa [c, d] using i' _ k

theorem real_side (F' : G.K → (w : G.Rest) → w.Ans) (k) (D : Prog (Empty ⊕ G.Label) (Two Nil (Label.Ans G)) Prop) :
    D.via (Keyed.answering (RO := Nil) fun z : G.Label => F' k z.2.2) = (D.via strip).via (Keyed.answering (RO := Nil) (F' k)) := by
  induction D with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask c k ih =>
    rcases c with c | z
    · exact c.elim
    · exact ih _

theorem forget (F' : G.K → (w : G.Rest) → w.Ans) (D : Prog (Empty ⊕ G.Label) (Two Nil (Label.Ans G)) Prop) (h : OneKey D none) :
    Keyed.prf Env.closed (fun k (z : G.Label) => F' k z.2.2) D = Keyed.prf Env.closed F' (D.via strip) := by
  unfold Keyed.prf aside
  rw [tables D none h _ (fun _ => none) fun _ _ => rfl]
  simp only [real_side]

end Drop

theorem dropName : DropName := fun G ok W F e A n out => by
  rw [← Drop.forget F _ (oneName G ok W A n out), ← e]

end SeedEngine.Setup.Proof
