import Potluck.Main
import Potluck.Spec.Deployment
/-! The theorem of `Potluck/Spec/Deployment.lean`. -/
namespace Faest
open Prog hiding pure bind
open Group Thr Thr.Once
namespace Deployment

theorem honest_suffices {G : Group} {D β} (hf : G.f < G.t) {s : State G} (h : Once.Inv D s.corrupt s.votes) {what : Vote G → β}
    (hw : ∀ v ∈ s.votes, ∀ w ∈ s.votes, what v = what w → v.req.mu = w.req.mu)
    (hc : ∀ sid, G.Coordinated what (G.honestPart s) sid) : G.singleUse s = true := by
  have sub {v} (hv : v ∈ (G.honestPart s).votes) : v ∈ s.votes := (List.mem_filter.1 hv).1
  have h' : Once.Inv D (G.honestPart s).corrupt (G.honestPart s).votes :=
    ⟨h.few, fun v hv => h.valid v (sub hv), fun e v hv w hw => h.record e v (sub hv) w (sub hw)⟩
  have su := of_decide_eq_true (h'.singleUse hf (fun v hv w hw' => hw v (sub hv) w (sub hw')) hc)
  have keep (r) (hr : r ∈ G.complete s.corrupt s.votes) : r ∈ G.complete s.corrupt (G.honestPart s).votes := by
    obtain ⟨⟨v, hv, rfl⟩, c⟩ := Once.mem_complete.1 hr
    have hon (i) (hi : i ∈ G.members v.req.Q) (hn : i ∉ s.corrupt) : ∃ w ∈ (G.honestPart s).votes, w.req = v.req ∧ w.party = i := by
      obtain ⟨w, a, b, e⟩ := (c i hi).resolve_left hn
      exact ⟨w, List.mem_filter.2 ⟨a, decide_eq_true (e ▸ hn)⟩, b, e⟩
    have nd : (G.members v.req.Q).Nodup := (List.nodup_finRange _).filter _
    have := (Once.quorum_iff.1 (h.valid v hv).1).1
    have := h.few
    obtain ⟨i, hi, _, hn⟩ := Once.meet (bad := s.corrupt) nd nd (fun _ => id) (fun _ => id) (by omega)
    obtain ⟨w, a, b, _⟩ := hon i hi hn
    exact Once.mem_complete.2 ⟨⟨w, a, b⟩, fun i hi => if e : i ∈ s.corrupt then .inl e else .inr (hon i hi e)⟩
  exact decide_eq_true fun r hr r' hr' => su r (keep r hr) r' (keep r' hr')

theorem forges_le (G : Group) (hf : G.f < G.t) (strong A) (H : Query → G.C.Ans) :
    probWith H (G.forges strong A) ≤ probWith H (G.game strong A) + probWith H (G.breaksRules A) := by
  simp only [probWith_eq, forges, game, breaksRules, bind_eq, pure_eq, ex_bind, ex_pure]
  unfold ex
  rw [← expect_add]
  refine expect_mono_on (inv_play (S := Sig.empty) (fun q => .pure (H q)) (fun pk msg mu => mu = Thr.val H (G.C.digest pk msg)) (fun _ _ => rfl) A)
    fun r h => ?_
  by_cases hc : ∀ sid, G.Coordinated (·.msg) (G.honestPart r.2.2) sid
  · rw [honest_suffices hf h (fun v hv w hw (e : v.msg = w.msg) => by rw [(h.valid v hv).2, (h.valid w hw).2, e]) hc]
    exact (by grind : ∀ a b : Rat, 0 ≤ b → a ≤ a + b) _ _ (ind_nonneg _)
  · refine (by grind : ∀ a b c : Rat, a ≤ 1 → 0 ≤ b → c = 1 → a ≤ b + c) _ _ _ ?_ ?_ (by simp only [hc]; simp [ind])
    · exact Rat.le_trans (expect_mono _ fun _ => ind_le_one _) (by rw [expect_const]; exact Rat.le_refl)
    · exact Rat.le_trans (by rw [expect_const]; exact Rat.le_refl) (expect_mono _ fun _ => ind_nonneg _)

end Deployment

theorem rulesSuffice : RulesSuffice := fun G strong A hf => by
  refine ⟨Deployment.forges_le G hf strong A, ?_⟩
  have h := probROM_le_of_probWith (p := G.forges strong A) (p₁ := G.game strong A) (p₂ := G.breaksRules A) (ε := 0)
    fun H => by rw [Rat.add_zero]; exact Deployment.forges_le G hf strong A H
  rwa [Rat.add_zero] at h

end Faest
