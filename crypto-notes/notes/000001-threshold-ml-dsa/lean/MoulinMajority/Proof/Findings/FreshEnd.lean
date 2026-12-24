import MoulinMajority.Proof.Findings.Fresh
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem endCnd_core (planned : Planned) {g : Oracles} {S : List (Party G)} {i : Party G} {key : KeyInfo} {K : Size}
    {p₁ : PreCommit G (PrepResult G)} {h₁ : RoundLog G} {c : Party G → ℕ} {m₁ : CoordRuns G} {z₁ : St (later G g)}
    (hG : G.Ok) (hz : Reaches g (.empty, GameState.init.2, false) z₁) (ht : (batchTask S key K).Ok)
    (hrest : RestPre (batchTask S key K) i p₁ h₁ h₁.last c) (tied : Tied (batchTask S key K) h₁ c m₁ z₁.1) :
    Gives (realMode G g) (earlyTo (batchTask S key K) key 2 p₁ h₁ h₁.last c) m₁ z₁ fun y _ z' =>
      ∀ p h v c', y = .inr (p, h, v, c') → c' = c ∧
        ∀ j ∈ (batchTask S key K).parties \ G.corrupt, ∃ a ∈ z'.1.runs[c j]?, a.party = j ∧
          a.transcript.sid = some (batchRid (batchTask S key K) c) := by
  obtain ⟨hl1, hp1, hnon, hrid0, -⟩ := hrest
  have hρ : Fitting (G := G) Task.plan := planned G hG
  have hsane := (tabOwn_reach hG hρ hz).1
  have hb : (batchTask S key K).Batch := ⟨ht, S.toFinset, key, K, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ y0, h₁.rounds = [y0] := by
    rcases e : h₁.rounds with _ | ⟨y0, _ | ⟨y1, l⟩⟩ <;> simp [e] at hl1
    exact ⟨y0, rfl⟩
  obtain ⟨K0, hK0, hK0'⟩ := member_first (batchTask S key K) i
  have hgots : h₁.gots = [(y0.2.broadcast, y0.2.broadcast.list)] := by simp [RoundLog.gots, hy0]
  obtain ⟨K', hK'⟩ := hK0' y0.2.broadcast y0.2.broadcast.list
  have hp : p₁ = .send (dealSent (batchTask S key K) i) K' := by
    rw [hp1, hgots]
    show ((batchTask S key K).plan.party (batchTask S key K) i).after [(y0.2.broadcast, y0.2.broadcast.list)] = _
    rw [hK0]
    show (K0 y0.2.broadcast y0.2.broadcast.list).after [] = _
    rw [hK', PartySteps.after_nil]
  have hfly : ∃ s k, ((batchTask S key K).plan.party (batchTask S key K) i).after h₁.gots = .send s k := ⟨_, _, hp1.symm.trans hp⟩
  have hlast : h₁.last = y0.2 := by simp [RoundLog.last, hy0]
  rw [hp]
  simp only [earlyTo]
  rw [if_neg (show ¬ h₁.rounds.length = 2 by omega)]
  refine Gives.bind ((hand_rule hG hρ hb hsane (.inr tied) hfly).both (sane_steady hG hρ) hsane
    fun y m₂ z₂ hz₂ ⟨le, h1, h2⟩ => ?_)
  have hc0 : (if h₁.rounds.length = 0 then fun j => (y.2.2 j).1 else c) = c := if_neg (by omega)
  simp only [hc0] at h2 ⊢
  by_cases hs : (sortMessages (batchTask S key K) y.2.1 Sends).Nonempty
  · rw [if_pos hs]; exact Gives.pure fun p h v c' e => by cases e
  rw [if_neg hs]
  refine Gives.bind (bound_rule fun h₂ e₂ => Gives.bind (further_rule fun r z₃ e₃ _ _ => ?_))
  rw [if_neg (show ¬ (h₁.rounds.length = 3 ∧ _) by omega), if_neg (show ¬ (h₁.rounds.length = 3 ∧ _ ∨ h₁.rounds.length = 2 ∧ _) by omega)]
  have ef : (h₂.push (bodies y.2.1) (h₂.reply (batchTask S key K) y.1 (bodies y.2.1) r h₁.rounds.length)).rounds =
      h₁.rounds ++ [(bodies y.2.1, h₂.reply (batchTask S key K) y.1 (bodies y.2.1) r h₁.rounds.length)] := by rw [RoundLog.push, e₂]
  have tied' := h2 hs _ _ ef (reply_formed e₂ _ _ _ (by omega)) (fun h0 => absurd h0 (by omega))
  have post : ∀ j ∈ (batchTask S key K).parties \ G.corrupt, ∃ a ∈ z₃.1.runs[c j]?, a.party = j ∧
      a.transcript.sid = some (batchRid (batchTask S key K) c) := by
    intro j hj
    obtain ⟨-, a, ha, hs', hd, -⟩ := tied'.runs j hj
    refine ⟨a, by rw [e₃]; exact ha, hs', ?_⟩
    rw [hd]
    have e1 : (h₂.push (bodies y.2.1) (h₂.reply (batchTask S key K) y.1 (bodies y.2.1) r h₁.rounds.length)).digest (batchTask S key K) =
        ⟨batchTask S key K, [y0.2.broadcast]⟩ := by
      simp [RoundLog.digest, RoundLog.push, e₂, hy0]
    rw [e1]
    rw [hlast] at hnon hrid0
    simp only [Transcript.sid, List.getLast?_singleton, Option.map_some, batchRid, hnon, hrid0]
  generalize K' (h₂.reply (batchTask S key K) y.1 (bodies y.2.1) r h₁.rounds.length).broadcast (h₂.reply (batchTask S key K) y.1 (bodies y.2.1) r h₁.rounds.length).broadcast.list = q
  cases q with
  | send s' k' =>
    simp only [earlyTo]
    rw [if_pos (by rw [ef]; simp [hl1])]
    exact Gives.pure fun p h v c' e => by cases e; exact ⟨rfl, post⟩
  | done κ => simp only [earlyTo]; exact Gives.pure fun p h v c' e => by cases e; exact ⟨rfl, post⟩
  | fail => simp only [earlyTo]; exact Gives.map (gives_all _ _ _ fun _ _ _ p h v c' e => by cases e)
  | ask x _ => exact x.elim

theorem endCnd_of (planned : Planned) : EndCnd := by
  intro G g S i key K p₁ h₁ v₁ c m₁ z₁ hG hz ht hrest _ tied
  have hv := hrest.2.2.2.2
  subst hv
  exact endCnd_core planned hG hz ht hrest tied

end MoulinMajority.Find
