import ExactSeeds.Robust.Proof.StepPlainGood
/-! Accounts and answers run the same code in both middle games, and call the oracle on no name and no chain. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Outer
open Classical Finset Function Common Engine Setup
open RobustTools (Checks Accounting)
variable {X : Setup} {μ : X.G.Streams} {L : X.BoxLog} {T : X.Tb} {s : X.St × VaultLog X.G} {β γ : Type}
  {Rel : β × X.BoxLog × X.Tb → γ × (X.St × VaultLog X.G) × X.Tb → Prop}

/-- One call serves both games. -/
theorem twin_call (z : X.G.Hash) (n : ∀ y, gives z y = none) {f : z.Ans → Prog X.Left (Left.Ans X) β}
    {g : z.Ans → Prog X.Right (Right.Ans X) γ}
    (h : ∀ y T', Aside T T' → Coupled Rel 1 0 (lawWith X.leftHost (f y) (L, T')) (lawWith (X.rightHost μ) (g y) (s, T'))) :
    Coupled Rel 1 0 (lawWith X.leftHost (X.leftCall z >>= f) (L, T)) (lawWith (X.rightHost μ) (X.rightCall z >>= g) (s, T)) := by
  rw [lawWith_seq, lawWith_seq, law_hashL, law_hashR, PMF.bind_map, PMF.bind_map]
  refine coupled_same _ fun r hr => h r.1 r.2 ?_
  rw [(mem_ro _ hr).1]
  exact .call (n _) (mem_ro _ hr).2
/-- One simulated message of an account serves both games. -/
theorem twin_talk (S : X.G.accounts.Statement) {f : Option X.G.accounts.Talk → Prog X.Left (Left.Ans X) β}
    {g : Option X.G.accounts.Talk → Prog X.Right (Right.Ans X) γ} (n : ℕ) (d : X.G.Dg) (t : X.G.accounts.Talk)
    (h : ∀ y T', Aside T T' → Coupled Rel 1 0 (lawWith X.leftHost (f y) (L, T')) (lawWith (X.rightHost μ) (g y) (s, T'))) :
    Coupled Rel 1 0
      (lawWith X.leftHost (Checks.talk S (fun r g e => X.leftCall (.fold r g e)) (fun t => sample (Accounting.drawn S t)) n d t >>= f) (L, T))
      (lawWith (X.rightHost μ)
        (Checks.talk S (fun r g e => X.rightCall (.fold r g e)) (fun t => sample (Accounting.drawn S t)) n d t >>= g) (s, T)) := by
  induction n generalizing T d t with
  | zero => exact h _ _ (.refl _)
  | succ n ih =>
    simp only [Checks.talk, bind_assoc]
    refine coupled_same (Accounting.drawn S t) fun e _ => twin_call (.fold (t.length + 1) d e) (fun _ => rfl) fun y T' a => ?_
    split_ifs
    · exact h _ _ a
    · exact ih _ _ fun y T'' a' => h y T'' (a.trans a')

theorem at_account (j l) : StepAt X μ (.inr (.account j l)) := stepAt_of fun m y L T x st W h => by
  simp only [leftFront, rightFront, front]
  split_ifs
  swap
  · exact at_refused h
  refine twin_call (.claim j _ _) (fun _ => rfl) fun d T₁ a₁ => ?_
  split
  · exact good_pure (z := .inr (.account j l)) fun _ => h.aside a₁ _ _ _
  simp only [boxed, revealer, withAccounts, simulator, bind_map_left]
  refine twin_talk _ _ _ _ fun t T₂ a₂ => ?_
  rcases t with _ | t
  · exact good_pure (z := .inr (.account j l)) fun _ => h.aside ⟨(a₁.trans a₂).up, (a₁.trans a₂).down⟩ _ _ _
  · exact twin_call (.summary _) (fun _ => rfl) fun sm T₃ a₃ =>
      good_pure (z := .inr (.account j l)) fun _ => h.aside ((a₁.trans a₂).trans a₃) _ _ _
theorem at_answer (l z) : StepAt X μ (.inr (.answer l z)) := stepAt_of fun m y L T x st W h => by
  simp only [leftFront, rightFront, front]
  split_ifs
  swap
  · exact at_refused h
  refine twin_call (.summary z) (fun _ => rfl) fun d T₁ a => ?_
  have k := h.aside a m.trail m.proved m.signed
  split_ifs
  swap
  · exact good_pure (z := .inr (.answer l z)) fun _ => k
  have e : y.2 = x.said := h.tied.answers
  simp only [boxed, revealer, withAccounts, simulator, map_bind, map_pure, e]
  refine coupled_same (unif X.G.accounts.veils.Vals) fun u _ => good_pure (z := .inr (.answer l z)) fun _ => ?_
  exact ⟨rfl, rfl, k.order, { k.tied with answers := rfl }⟩
end ExactSeeds.Robust.Proof.Outer
