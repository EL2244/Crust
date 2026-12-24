import Nilas.Proof.LateTop
import Nilas.Witness.Vouches
/-! # Witnesses for approval at Answer

`revealLeavesOpen` and `answerShuts` are facts on one move of the game's host, from any state. -/
noncomputable section
namespace Nilas.Late.Witness
open Common ShortLived ShortLived.Witness Nilas.Witness Classical Function

/-- The win can be met: with an identity scheme that binds nothing, the forger of `vouchesAreNeeded` wins for sure. -/
theorem canBeWon (P : Params) (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128) : verified P lax 1 (Leak.quiet P lax (forger P)) = 1 := by
  rw [← (LateSteps.coversL P lax 1).2]
  refine sure _ fun g => ?_
  have e : ∀ x, fixed g (hashH x : Code Unit P.b Out) = .pure (g (.h x)) := fun _ => rfl
  have win : ∀ a : Rho × Mat, fixed g (verifiedWins P lax a (claim P.T a (zeroAt (fun x => g (.h x)) a (formatted [] [])))
      (⟨[((), ())], [], fun _ => none, 0, []⟩, [])) = .pure True := fun a => by
    have pk : ∀ σ, (claim P.T a σ).c.pk a = PK.of a 0 := fun _ => by simp [claim, Certificate.pk, PK.of]
    have key : ∀ σ j, 1 ≤ j → j ≤ P.T → (claim P.T a σ).L.key j = some () := fun _ j _ _ => by
      simp only [claim, Committee.key]; rw [if_neg (by omega), List.getElem?_replicate, if_pos (by omega)]
    simp only [verifiedWins, verifier, pk]
    rw [if_neg (by simp [claim])]
    simp only [fixed_bind, G, fixed_call, PMF.pure_bind, fixed_pure]
    rw [fixed_all g (fun x hx => by
      have := List.mem_range'_1.1 (List.of_mem_zip hx).1
      rw [key _ x.1 this.1 (by omega)]; rfl), PMF.pure_bind,
      fixed_all g (fun x hx => by rw [List.mem_singleton.1 hx]; exact accepts_zero e a _), PMF.pure_bind, PMF.pure_bind,
      Hop.fixed_eval g (Plan.noDraw_digest _ _), PMF.pure_bind]
    congr 1
    refine eq_true ⟨⟨⟨⟨h2, le_rfl, h128, by simp [claim], by simp [claim]⟩, rfl, by simp [claim], List.pairwise_lt_range' .., fun j hj => ?_,
      by simp [claim], by simp⟩, by simp [claim], by simp [claim], by simp⟩, by simp [claim], by simp [claim], 1, ?_, 0, ((), ()), rfl,
      by simp, key _ 1 le_rfl (by omega), fun ⟨_, _, h, _⟩ => nomatch h⟩
    · have := List.mem_range'_1.1 hj; exact ⟨this.1, by simp only [claim]; omega⟩
    · exact List.mem_range'_1.2 ⟨le_rfl, by omega⟩
  exact (congrArg (PMF.bind (unif (Rho × Mat))) (funext win)).trans (PMF.bind_const ..)

/-- A Reveal leaves the win at Answer open wherever it was, while a Reveal that passes is an approval for `Nilas.wins`, which then
asks for a second signature. -/
def RevealLeavesOpen : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (a : Rho × Mat) (g : State P I) (L : List ℕ)
  ℓ n salt ds sum ctx M, Leaves (fun y => (∀ p v mu, Unanswered a (g, L) p v mu → Unanswered a (y.2, L) p v mu) ∧
    ∀ op r v, y.1 = .ok op → g.runs ℓ = some r → r.vouch a = some v → ¬ y.2.approvals r.p v (formatted ctx M) < 1)
    (host P I a (.reveal ℓ n salt ds sum ctx M) g)
theorem revealLeavesOpen : RevealLeavesOpen := fun P I a g L ℓ n salt ds sum ctx M => by
  have k (r : Run I.PK P.b) : Leaves (fun x => x.2.p = r.p ∧ x.2.vouch a = r.vouch a ∧ x.2.spent = r.spent)
      (reveal P a n salt ds sum ctx M r) := by
    unfold reveal
    split
    · exact leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ =>
        leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => leaves_ite (fun _ => ⟨rfl, rfl, rfl⟩) fun _ =>
        leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  refine Leaves.bind (leaves_onRun ℓ g k) fun y hy => leaves_pure ?_
  rcases hy with rfl | ⟨r, r', er, -, ⟨hp, hv, hs⟩, e⟩
  · exact ⟨fun _ _ _ h => h, fun _ _ _ h => nomatch h⟩
  obtain ⟨x, g'⟩ := y
  cases e
  dsimp only at hp hv hs
  have runs {g' : State P I} (e : g'.runs = update g.runs ℓ (some r')) (p v mu) (h : Unanswered a (g, L) p v mu) :
      Unanswered a (g', L) p v mu := fun ⟨k, q, hq, qp, qv⟩ => by
    have old : ∃ k, FinishedOn a g p v k := by
      rw [e] at hq
      by_cases c : k = ℓ
      · subst c; rw [update_self] at hq; cases hq; exact ⟨k, r, er, hp ▸ qp, hv ▸ qv⟩
      · exact ⟨k, q, (update_of_ne c ..).symm.trans hq, qp, qv⟩
    obtain ⟨k, nl, q, hq, qp, qv, ns⟩ := h old
    by_cases c : k = ℓ
    · subst c
      cases er.symm.trans hq
      exact ⟨k, nl, r', by rw [show (g', L).1.runs = _ from e, update_self], hp.trans qp, hv.trans qv, fun s => ns (by
        unfold Spent at s ⊢; rwa [hs] at s)⟩
    · exact ⟨k, nl, q, by rw [show (g', L).1.runs = _ from e, update_of_ne c]; exact hq, qp, qv, ns⟩
  refine ⟨fun p v mu => ?_, fun op q v ok hq qv => ?_⟩
  · dsimp only; split <;> exact runs rfl p v mu
  · cases er.symm.trans hq
    dsimp only at ok ⊢
    subst ok
    simp [update_self, hv, qv, er, State.approvals]

/-- **Control:** an Answer that passes its first two tests shuts the win on its digest, for a party with one run on the vouch,
whether it then answers or refuses. -/
def AnswerShuts : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (a : Rho × Mat) (g : State P I) (L : List ℕ)
  ℓ n ops r v y op cm β, g.runs ℓ = some r → r.p ∉ g.corrupt → r.vouch a = some v → (∀ k, FinishedOn a g r.p v k → k = ℓ) →
  r.nonces n = some ⟨y, op, cm, some β⟩ → ops.length = P.T → r.answered < r.count →
  Leaves (fun z => ¬ Unanswered a (z.2, L) r.p v β.mu) (host P I a (.answer ℓ n ops) g)
theorem answerShuts : AnswerShuts := fun P I a g L ℓ n ops r v y op cm β er nc hv one hn hl lt => by
  obtain ⟨o, ho⟩ : ∃ o, r.opened = some o := by
    unfold Run.vouch at hv; split at hv
    · exact ⟨_, by assumption⟩
    · cases hv
  have k : Leaves (fun x => x.2.p = r.p ∧ x.2.vouch a = r.vouch a ∧ Spent x.2 β.mu) (answer P a n ops r) := by
    have e : ∀ {q : Run I.PK P.b}, q.spent = ⟨y, op, cm, some β⟩ :: r.spent → Spent q β.mu :=
      fun h => ⟨_, h ▸ List.mem_cons_self, β, rfl, rfl⟩
    unfold answer
    split
    next o' y' op' cm' β' _ h' =>
      cases hn.symm.trans h'
      rw [if_neg (not_not.2 hl), if_neg (not_not.2 lt)]
      exact leaves_seq _ fun _ => leaves_ite (fun _ => ⟨rfl, rfl, e rfl⟩) fun _ => leaves_seq _ fun _ =>
        leaves_ite (fun _ => ⟨rfl, rfl, e rfl⟩) fun _ => ⟨rfl, rfl, e rfl⟩
    next h => exact (h _ _ _ _ _ ho hn).elim
  show Leaves _ (onRun P I ℓ g (answer P a n ops))
  unfold onRun
  simp only [er, if_neg nc]
  refine Leaves.bind (Nilas.leaves_via k _) fun x ⟨hp, hx, sp⟩ h => ?_
  obtain ⟨j, -, q, hq, qp, qv, ns⟩ := h ⟨ℓ, x.2, update_self .., hp, hx.trans hv⟩
  by_cases c : j = ℓ
  · subst c; cases (update_self ..).symm.trans hq; exact ns sp
  · exact c (one j ⟨q, (update_of_ne c ..).symm.trans hq, qp, qv⟩)
end Nilas.Late.Witness
