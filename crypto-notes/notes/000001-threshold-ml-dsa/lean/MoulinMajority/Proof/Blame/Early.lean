import MoulinMajority.Proof.Blame.EarlyEnd
import MoulinMajority.Proof.Blame.EarlyFly
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {t : Task G}

theorem startStep : StartStep := startStep'

theorem batch_lock_long {P : Plan} {γ : List (Got G)} {e κ} (hn : t.receivers = ∅) (h : P.stage t γ = some (.inl (.lock e κ))) : 9 ≤ γ.length := by
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
  · simp [Plan.stage] at h
  · simp [Plan.stage] at h
  · simp [Plan.stage, hn, Plan.engineStage] at h
  simp only [Plan.stage, if_pos hn, Plan.engineStage] at h
  split_ifs at h
  rcases e' : reach (P.program (signsOf g₃.1.sum) (candidateOf t g₃.1)) P.start (squares P g₃.1) γ with _ | ⟨⟨out, seen, γ'⟩⟩ | ⟨⟨c, cur, s⟩⟩
    <;> rw [e'] at h
  · cases h
  · obtain ⟨⟨g₄, g₅, g₆, g₇, g₈, g₉, rfl, -⟩, -⟩ := checkStage_lock h
    have := reach_length e'
    simp only [List.length_cons] at this ⊢
    omega
  · simp at h
theorem early_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hb : t.Batch) (key : KeyInfo) (i : Party G)
    (hi : t.slots ≠ 0 → i ∈ t.signers) (p : PreCommit G (PrepResult G)) :
    ∀ (h : RoundLog G) c m (z : St U), z.1.Sane Task.plan → p = (t.plan.party t i).after h.gots → (h.rounds = [] ∨ Tied t h c m z.1) →
    Gives μ (coordBeforeCommit t key p h h.last c) m z fun y m' z' => m.Le m' ∧ match y with
      | .inl y => y.Holds t m'
      | .inr (κ, h, c) => Tied t h c m' z'.1 ∧ (t.plan.party t i).after h.gots = .done κ := by
  induction p with
  | ask x k => exact x.elim
  | done κ =>
    intro h c m z _ e tied
    refine Gives.pure ⟨.refl m, tied.resolve_left fun e' => ?_, e.symm⟩
    simp only [RoundLog.gots, e', List.map_nil, PartySteps.after_nil] at e
    cases e
  | fail =>
    intro h c m z hz e tied
    by_cases hk : t.slots = 0
    swap
    · have ok : Ok t := ⟨hG, hb.1, hk⟩
      have hgots : h.gots = heardOf (h.rounds.map (·.2.broadcast)) := by simp [RoundLog.gots, heardOf]
      rw [hgots] at e
      have go : ¬ Goes t (Call.replyOf (h.rounds.map (·.2.broadcast))) (min h.rounds.length 17) := by
        rcases Call.stage_cases stages ok t.plan i (h.rounds.map (·.2.broadcast)) with ⟨-, -, k', c'⟩ | ⟨-, -, c'⟩ | ⟨b', -⟩
        · rw [← e] at c'; cases c'
        · rw [← e, if_pos (hi hk)] at c'; cases c'
        · simpa using b'
      have three : 3 ≤ h.rounds.length := by
        by_contra hn
        exact go (Call.goes_short (by omega))
      have tied := tied.resolve_left fun e' => by simp [e'] at three
      refine Gives.map (ending_rule hG hρ hb hz tied three (fun hk' => absurd hk' hk) fun _ => ?_)
      by_contra hn
      obtain ⟨l, y, e'⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
      obtain ⟨j, hj⟩ := honest_nonempty hG hb.1
      obtain ⟨-, -, -, -, -, -, g, -⟩ := Name.waits_run ok hz e' (tied.runs j hj)
      have len : h.rounds.length = l.length + 1 := by simp [e']
      have g17 := g.mono (show 17 ≤ l.length by omega)
      rw [Name.digest_reply e'] at g17
      rw [min_eq_right (by omega)] at go
      refine go ((goes_congr fun n hn => ?_).1 g17)
      rw [e', List.map_append, List.map_singleton,
        Call.replyOf_append (l := l.map (·.2.broadcast)) (n := n) (r := y.2.broadcast) (by simp; omega) (by simp; omega)]
    have st := (member_fail hk).1 e.symm
    have three : 3 ≤ h.rounds.length := by
      by_contra hn
      obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots]; omega)
      cases st.symm.trans hσ
    have tied := tied.resolve_left fun e' => by simp [e'] at three
    refine Gives.map (ending_rule hG hρ hb hz tied three (fun _ echo κ hl => ?_) fun hk' => absurd hk hk')
    obtain ⟨l, y, e'⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
    rw [(digest_gots (t := t) e').2.2.1, (digest_gots e').1, (stage_lock hl).2] at st
    cases st
  | send s k ih =>
    intro h c m z hz e tied
    rw [early_fly_eq]
    refine Gives.bind ((hand_rule hG hρ hb hz tied ⟨s, k, e.symm⟩).both (sane_steady hG hρ) hz fun y m₁ z₁ hz₁ ⟨le, h1, h2⟩ => ?_)
    dsimp only at h2 ⊢
    generalize (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) = c' at h2 ⊢
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs]; exact Gives.pure ⟨le, h1⟩
    rw [if_neg hs]
    refine Gives.bind (bound_rule fun h₁ e₁ => Gives.bind (further_rule fun r z₂ e₂ nn ww => ?_))
    have ef : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).rounds =
        h.rounds ++ [(bodies y.2.1, h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)] := by rw [RoundLog.push, e₁]
    have tied' := h2 hs _ _ ef (reply_formed e₁ _ _ _ ww) fun h0 => by rw [reply_r]; exact nn h0
    obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
    have g5 : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).gots.dropLast = h.gots := by
      simp [RoundLog.gots, ef]
    rw [← e₂] at hz₁ tied'
    split_ifs with a1 a2
    · refine Gives.pure ⟨le, fun i hi => ?_, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩
      exact ⟨(List.mem_filter.1 hi).1, (mem_inter.1 (of_decide_eq_true (List.mem_filter.1 hi).2).1).2⟩
    · have n3 : h.rounds.length ≤ 3 := by rcases a2 with a2 | a2 <;> omega
      have n2 : 2 ≤ h.rounds.length := by rcases a2 with a2 | a2 <;> omega
      refine Gives.map ((ending_rule hG hρ hb hz₁ tied' (by simp [ef]; omega) (fun hk echo κ hl => ?_)
        fun _ => by simp [ef]; omega).mono fun _ _ _ h => ⟨le.trans h.1, h.2⟩)
      have a3 : h.rounds.length = 3 := a2.elim (·.1) fun a2 =>
        absurd (fun g _ s hs => absurd hs (by omega) : h₁.SquaresOk t (bodies y.2.1)) a2.2
      have := batch_lock_long hb.new hl
      rw [g5] at this
      simp [RoundLog.gots, a3] at this
    · have := ih _ _ _ c' m₁ z₂ hz₁ (by rw [g3, g1, g5, PartySteps.after_append, ← e]; exact (PartySteps.after_nil _).symm) (.inr tied')
      rw [g4] at this
      exact this.mono fun _ _ _ h => ⟨le.trans h.1, h.2⟩

theorem earlyAll : EarlyAll := fun _ _ _ _ m z hG hρ hb hz key i hi =>
  early_rule hG hρ hb key i hi _ {} 0 m z hz (PartySteps.after_nil _).symm (.inl rfl)
end MoulinMajority
