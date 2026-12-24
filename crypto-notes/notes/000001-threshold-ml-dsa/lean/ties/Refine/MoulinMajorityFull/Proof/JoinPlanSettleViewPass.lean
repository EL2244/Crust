import Refine.MoulinMajorityFull.Proof.JoinPlanTests
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyBase
import Refine.MoulinMajorityFull.Proof.LocalCode
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {X : Tables}

theorem notViewed_of_fail' (K : Kem) {H : Here G} {c p : Bytes} {go : Broadcast G × (Party G → Vals) → Run G β} {L : Line}
    (hb : H.bare = false) (hl : H.lists = false) (ht : H.l.task.attempts ≠ 0) (h2 : 2 ≤ H.l.n)
    (hw : ¬ (H.l.n = 22 ∧ H.l.task matches .keygen _))
    (hgo : ∀ v (H' : Here G) L'', H'.bare = H.bare → H'.seeds = H.seeds → H'.l.n = H.l.n + 1 → H'.l.task = H.l.task →
      H'.l.attempts = H.l.attempts → next X (Run.prog (go v) H') L ≠ .done (.error .fail) L'') :
    ∀ l', next X (Run.prog (Here.take K c p >>= go) H) L = .done (.error .fail) l' →
      ¬ Viewed X (Run.prog (Here.take K c p >>= go) H) L := by
  intro l' hfail
  rcases tests_cases K hb go L with ⟨_, hnv, _⟩ | ⟨x, _, e⟩
  · exact hnv
  exfalso
  rw [e] at hfail
  have hT2 : ¬ headT2 X c H x := fun h => absurd (show H.lists = true from h.1) (by rw [hl]; decide)
  rcases hm : ((H.echo.erase H.l.party).filter (· ∈ badOf X H.l H x)).min with _ | j
  · rw [head_ok X c H x _ L L _ _ _ (headOut_ok X c H x _ L hT2 hm)] at hfail
    have hq := party_quiet K ⟨H.l.n, x, commonL X H x c, headList X c H x⟩ { H with l := headLink X c H x } h2
      (fun h => hw h)
    have key {γ : Type} (y : Run G γ) (H₀ : Here G) (a : γ) (H₁ : Here G) (e : Run.prog y H₀ = pure (.ok (a, H₁))) :
        EndsR X y H₀ L (.ok (a, H₁)) L := by
      unfold EndsR; rw [e]; exact ends_pure (X := X) _ L
    rw [next_run_bind_ok X (key _ _ _ _ hq)] at hfail
    refine hgo _ _ _ ?_ ?_ ?_ ?_ ?_ hfail
    · rfl
    · rfl
    · simp [headLink]
    · simp [headLink]
    · simp [headLink]
  · rw [head_err X c H x _ L _ .complaint _ (by rw [headOut_t4 X c H x _ L j hT2 hm, if_neg ht])] at hfail
    simp at hfail
theorem hview_of_early' (k : Kit G) {p : Paused G β} {kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {lock : Bool}
    {rest : Last (PrepResult G) → Run G β} (hp : p.Early k.K kf lock rest) (hb : p.H.bare = false) (hl : p.H.lists = false)
    (ht : p.H.l.task.attempts ≠ 0) (h2 : 2 ≤ p.H.l.n) (hw : ¬ (p.H.l.n = 22 ∧ p.H.l.task matches .keygen _))
    (common private' : Bytes) (φ : ℕ) (h : Host)
    (hgo : ∀ (v : Broadcast G × (Party G → Vals)) (H' : Here G) L'', H'.bare = p.H.bare → H'.seeds = p.H.seeds →
      H'.l.n = p.H.l.n + 1 → H'.l.task = p.H.l.task → H'.l.attempts = p.H.l.attempts →
      next X (Run.prog (early k.K (kf v.1 v.2) >>= rest) H') (stepLine h) ≠ .done (.error .fail) L'') :
    ∀ l', next X (p.prog (some (common, private', φ))) (stepLine h) = .done (.error .fail) l' →
      ¬ Viewed X (p.prog (some (common, private', φ))) (stepLine h) := by
  rw [paused_reply_early k p kf lock rest hp common private' φ]
  exact notViewed_of_fail' k.K hb hl ht h2 hw hgo
end Refine.MoulinMajorityFull.Send
