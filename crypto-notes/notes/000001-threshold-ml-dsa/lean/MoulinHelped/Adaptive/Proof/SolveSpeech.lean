import MoulinHelped.Adaptive.Proof.PlainShape
import MoulinHelped.Adaptive.Proof.SolvePlan
/-! # The course of a plain run, read from its transcript, and the entries of its lists -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

/-- The two states give the same entries in the lists of the check. -/
structure Course.Lists (y : Course) (P : Plan) (t : Task G) (j : Party G) (o o' : PartyState G) : Prop where
  coins : (∀ n < 3, P.coin (P.vals t j o) n = P.coin (P.vals t j o') n) ∧ (wide (P.points t j o false)).2 = (wide (P.points t j o' false)).2
  kept : fitSum (P.kept, P.keptModQ) y.r₀ (P.points t j o true) = fitSum (P.kept, P.keptModQ) y.r₀ (P.points t j o' true)
  ends : j ∈ t.dealers → Patch.lastThree P y (P.vals t j o) = Patch.lastThree P y (P.vals t j o') ∧
    fitSum ((P.count t false).1 - 8, 0) y.r₀ (P.points t j o false) = fitSum ((P.count t false).1 - 8, 0) y.r₀ (P.points t j o' false)
variable [Bad]
namespace Shape
theorem check_last {P : Plan} {t : Task G} {out : Outputs Affine} {r₃ : Broadcast G} {l l' : List OpenedRelation} {γ : List (Got G)} {j : ℕ}
    {r₀ τ₂ r₁ τ₄ r₂} (h : P.checkStage t out r₃ l (γ.take j) = some (.inl (.c6 l' r₀ τ₂ r₁ τ₄ r₂))) :
    r₀ = (γ[0]?.bind t.coinOf).getD 0 ∧ τ₂ = γ[1]?.elim 0 sumsOf ∧ r₁ = ((γ[2]?.bind t.coinOf).getD 0).1 ∧ τ₄ = γ[3]?.elim 0 sumsOf ∧
      r₂ = ((γ[4]?.bind t.coinOf).getD 0).1 := by
  have e (n : ℕ) (hn : n < (γ.take j).length) : γ[n]? = (γ.take j)[n]? := by
    rw [List.getElem?_take, if_pos (by simp only [List.length_take] at hn; omega)]
  generalize γ.take j = δ at h e
  rcases δ with _ | ⟨g₀, δ⟩
  · simp [Plan.checkStage] at h
  rcases e₀ : t.coinOf g₀ with _ | s₀
  · simp [Plan.checkStage, e₀] at h
  rcases δ with _ | ⟨g₁, _ | ⟨g₂, δ⟩⟩
  · simp [Plan.checkStage, e₀] at h
  · simp [Plan.checkStage, e₀] at h
  rcases e₂ : t.coinOf g₂ with _ | s₁
  · simp [Plan.checkStage, e₀, e₂] at h
  rcases δ with _ | ⟨g₃, _ | ⟨g₄, δ⟩⟩
  · simp [Plan.checkStage, e₀, e₂] at h
  · simp [Plan.checkStage, e₀, e₂] at h
  rcases e₄ : t.coinOf g₄ with _ | s₂
  · simp [Plan.checkStage, e₀, e₂, e₄] at h
  rw [e 0 (by simp), e 1 (by simp), e 2 (by simp), e 3 (by simp), e 4 (by simp)]
  simp only [Plan.checkStage, e₀, e₂, e₄, Option.elim_some] at h
  split_ifs at h
  rcases δ with _ | ⟨g₅, δ⟩
  · simp only [Option.some.injEq, Sum.inl.injEq, Stage.c6.injEq] at h
    obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp [e₀, e₂, e₄]
  · rcases e₅ : fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (g₅.2 j) with _ | v
    · simp [e₅] at h
    · simp only [e₅, Option.elim_some] at h
      split_ifs at h <;> cases h
theorem check_reaches {P : Plan} {t : Task G} {out : Outputs Affine} {r₃ : Broadcast G} {l : List OpenedRelation} {γ : List (Got G)} {κ : PrepResult G}
    (h : P.checkStage t out r₃ l γ = some (.inr κ)) : ∀ e ∈ Icc 1 P.k2, ((γ[4]?.bind t.coinOf).getD 0).1 ≠ (e : Kp) := by
  rcases γ with _ | ⟨g₀, γ⟩
  · simp [Plan.checkStage] at h
  rcases e₀ : t.coinOf g₀ with _ | r₀
  · simp [Plan.checkStage, e₀] at h
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, γ⟩⟩
  · simp [Plan.checkStage, e₀] at h
  · simp [Plan.checkStage, e₀] at h
  rcases e₂ : t.coinOf g₂ with _ | r₁
  · simp [Plan.checkStage, e₀, e₂] at h
  rcases γ with _ | ⟨g₃, _ | ⟨g₄, γ⟩⟩
  · simp [Plan.checkStage, e₀, e₂] at h
  · simp [Plan.checkStage, e₀, e₂] at h
  rcases e₄ : t.coinOf g₄ with _ | r₂
  · simp [Plan.checkStage, e₀, e₂, e₄] at h
  by_cases far : ∀ e ∈ Icc 1 P.k2, r₂.1 ≠ (e : Kp)
  · simpa [e₄] using far
  · simp only [Plan.checkStage, e₀, e₂, e₄, Option.elim_some, if_neg far] at h; cases h
end Shape
open MoulinHelped.Adaptive.Shape

/-- The course is that of the run, and it names what the entries of all lists read. -/
theorem Scene.course_spec {X : Scene G} (hG : G.Ok) (hE : X.Ended) (hnew : X.d.task.receivers = ∅) : let y := X.P.course X.d
    (∃ γ, X.P.trace X.d = some (y.out, y.seen, γ)) ∧ (∀ e ∈ Icc 1 X.P.k2, y.r₂ ≠ (e : Kp)) ∧
    ∀ i n o o', y.Lists X.P X.d.task i o o' → (X.says i n o).entry = (X.says i n o').entry := by
  have F := hE.fits
  have done := (member_done F.plain).1 (hE.ends _ (lead_honest hG hE)).1
  have hp := past_gots X.d
  have say := fun n σ => says_of (X := X) (n := n) (σ := σ) F.plain
  have quiet := fun n => says_none (X := X) (n := n) F.plain
  unfold Plan.course
  generalize hγ : X.d.gots = γ at done hp say quiet
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g, γ⟩⟩⟩
  · simp [Plan.stage] at done
  · simp [Plan.stage] at done
  · simp [Plan.stage, hnew, Plan.engineStage] at done
  have r3 : X.d.reply 3 = g.1 := by simp [Transcript.reply, hp]
  simp only [Plan.stage, if_pos hnew, Plan.engineStage] at done
  by_cases sq : X.P.Squared X.d.task g.1
  swap
  · simp [sq] at done
  rw [if_pos sq] at done
  rcases hr : reach (X.P.program (signsOf g.1.sum) (candidateOf X.d.task g.1)) X.P.start (squares X.P g.1) γ with _ | ⟨out, seen, γ'⟩ | ⟨c, cur, s⟩
  · simp [hr] at done
  swap
  · simp [hr] at done
  simp only [hr] at done
  simp only [r3, List.drop_succ_cons, List.drop_zero, hr]
  obtain ⟨r₀, τ₂, r₁, τ₄, r₂, -, -, stages⟩ := check_done done
  have tk := reach_take hr
  generalize flightsOf (X.P.program (signsOf g.1.sum) (candidateOf X.d.task g.1)) X.P.start γ = fl at tk
  refine ⟨⟨γ'.map (·.1), ?_⟩, check_reaches done, fun i n o o' A => ?_⟩
  · have len : 3 ≤ X.d.past.length := by rw [← List.length_reverse, hp]; simp
    have e := walk_reach (X.P.program (signsOf g.1.sum) (candidateOf X.d.task g.1)) X.P.start (squares X.P g.1) γ
    rw [hr] at e
    simp only [Plan.trace, if_pos len, r3, hp, List.map_cons, List.drop_succ_cons, List.drop_zero]
    exact e
  have up : ∃ m, ∀ o, X.says i n o = X.says i (m + 1) o := by
    cases n
    exacts [⟨0, fun _ => rfl⟩, ⟨_, fun _ => rfl⟩]
  obtain ⟨m, hm⟩ := up
  rw [hm, hm]
  by_cases hσ : m ≤ (g₁ :: g₂ :: g :: γ).length ∧ ∃ σ, X.P.stage X.d.task ((g₁ :: g₂ :: g :: γ).take m) = some (.inl σ)
  swap
  · rw [quiet m hσ, quiet m hσ]
  obtain ⟨hn, σ, hσ⟩ := hσ
  rw [say m σ hn hσ, say m σ hn hσ]
  have coin (k) (hk : k < 3) : X.P.coin (X.P.dealt X.d.task i o) k = X.P.coin (X.P.dealt X.d.task i o') k := A.coins.1 k hk
  cases σ with
  | shows r₃ first c cur => simp only [Plan.sentAt]; split_ifs <;> rfl
  | c1 l => simp only [Plan.sentAt, listSent, coin 0 (by omega), A.coins.2]
  | c3 l => simp only [Plan.sentAt, listSent, coin 1 (by omega)]
  | c5 l => simp only [Plan.sentAt, listSent, coin 2 (by omega)]
  | c6 l s₀ σ₂ s₁ σ₄ s₂ =>
    rcases m with _ | _ | _ | m
    · cases hσ
    · cases hσ
    · simp [Plan.stage, hnew, Plan.engineStage] at hσ
    simp only [List.take_succ_cons, Plan.stage, if_pos hnew, Plan.engineStage, if_pos sq] at hσ
    obtain ⟨t1, t2⟩ := tk m
    by_cases lt : m < fl.length
    · obtain ⟨c, cur, s', e, -⟩ := t1 lt
      simp [e] at hσ
    simp only [t2 (not_lt.1 lt)] at hσ
    have hl : l = seen := by
      rcases stages _ _ hσ with e | ⟨-, e⟩ | e | ⟨-, e⟩ | e | e | ⟨_, _, e⟩ <;> cases e
      rfl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := check_last hσ
    subst hl
    have kept := A.kept
    simp only [Plan.sentAt, listSent]
    dsimp only at kept
    rw [kept]
    by_cases hj : i ∈ X.d.task.dealers
    · obtain ⟨e1, e2⟩ := A.ends hj
      simp only [Patch.lastThree] at e1 e2
      rw [show X.P.dealt X.d.task i o = X.P.vals X.d.task i o from rfl, show X.P.dealt X.d.task i o' = X.P.vals X.d.task i o' from rfl, e1, e2]
    · simp only [List.mem_toFinset, hj, if_false]
  | _ => simp only [Plan.sentAt]
end MoulinHelped.Adaptive
