import MoulinMajority.Proof.Findings.Mid
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {t : Task G}

section
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ

theorem early_keeps' (key : KeyInfo) : ∀ (p : PreCommit G (PrepResult G)) (h : RoundLog G) (v : View G) (c : Party G → ℕ) (m : CoordRuns G) (z : St U),
    h.rounds ≠ [] → Gives μ (coordBeforeCommit t key p h v c) m z fun _ m' _ => ∀ c' ∈ m'.prep, c' ∈ m.prep := by
  intro p
  induction p with
  | ask x k => exact x.elim
  | done κ => intro h v c m z _; exact Gives.pure fun c' hc => hc
  | fail => intro h v c m z _; exact Gives.map (ending_keeps hG hρ h c m z)
  | send s k ih =>
    intro h v c m z hne
    rw [early_fly_eq]
    have h0 : ¬ h.rounds.length = 0 := fun h0 => hne (List.length_eq_zero_iff.1 h0)
    have hh : h.hand t v c = fun j => move (.reply (c j) v.broadcast (v.priv j)) := by funext j; simp [RoundLog.hand, h0]
    rw [hh]
    refine Gives.bind ((gather_keeps _ _ _ m z fun j _ m₁ z₁ =>
      move_keeps hG hρ (fun _ _ e => by cases e) m₁ z₁).mono fun y m₁ z₁ h₁ => ?_)
    dsimp only
    generalize (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) = c'
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs]; exact Gives.pure h₁
    · rw [if_neg hs]
      refine Gives.bind (bound_rule fun h₂ _ => Gives.bind (further_rule fun r z₂ _ _ _ => ?_))
      split_ifs
      · exact Gives.pure h₁
      · exact Gives.map ((ending_keeps hG hρ _ _ m₁ z₂).mono fun _ m₃ _ h₃ c'' hc => h₁ c'' (h₃ c'' hc))
      · exact (ih _ _ _ _ _ m₁ z₂ (by simp [RoundLog.push])).mono fun _ m₃ _ h₃ c'' hc => h₁ c'' (h₃ c'' hc)

theorem hitRid_of (_hb : t.Batch) (key : KeyInfo) (n₀ : ℕ) (p : PreCommit G (PrepResult G)) (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G)
    (z : St U) (hz : z.1.Sane Task.plan) (tied : Tied t h c m z.1) (two : h.rounds.length = 2) (r0 : Rid0 h)
    (own : OwnAll t n₀ c m) :
    Gives μ (coordBeforeCommit t key p h h.last c) m z fun _ m' z' => OwnHit n₀ m' z'.1 → z'.1.FindHit (batchRid t c) := by
  have hrid0 : ∀ j ∈ t.parties \ G.corrupt, ∃ a, z.1.runs[c j]? = some a ∧ a.transcript.task = t ∧ a.transcript.sid = some (batchRid t c) := by
    intro j hj
    obtain ⟨-, a, ha, -, hd, -⟩ := tied.runs j hj
    obtain ⟨y0, y1, e2⟩ := List.length_eq_two.1 two
    have hn := tied.nonces y0 (by simp [e2])
    have hr : y0.2.broadcast.sid = ({} : Broadcast G).sid := by simpa [Rid0, e2] using r0
    refine ⟨a, ha, by rw [hd]; rfl, ?_⟩
    rw [hd]
    simp [RoundLog.digest, Transcript.sid, e2, batchRid, hn, hr]
  refine ((early_keeps' hG hρ key p h h.last c m z tied.some).and (Gives.steady (steady_grows hG hρ z) ⟨hz, .refl _⟩
    fun _ _ z' hz' => hz'.2)).mono fun _ m' z' ⟨hm, hgr⟩ hown => ?_
  obtain ⟨c', hc', hn, a', ha', I, hI, hF⟩ := hown
  obtain ⟨j, hj, rfl⟩ := own c' (hm c' hc') hn
  obtain ⟨a, ha, hat, har⟩ := hrid0 j hj
  obtain ⟨b, hb, -, hbt, hbp, -⟩ := hgr.runs (c j) a ha
  have hab : a' = b := Option.some_injective _ ((Option.mem_def.1 ha').symm.trans hb)
  subst hab
  have : a'.transcript.sid = a.transcript.sid := rid_grows hbt hbp (by rw [har]; rfl)
  rw [this, har] at hI
  cases hI
  exact hF
end

theorem hitRid : HitRid := fun _ _ _ _ m z hG hρ hb hz key _ h c n₀ tied two r0 own =>
  hitRid_of hG hρ hb key n₀ _ h c m z hz tied two r0 own

end MoulinMajority.Find
