import Block.Proof.Core.Respond
import Block.Sets.Statement
import Block.Sets.Proof.Core.Mask
/-! # The last online round -/
noncomputable section
namespace Block.Sets.Core
open Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open scoped ENNReal
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {O : Table} {Q : Caps} {J : Joint} {sid : ℕ} {a : Slot} {σ : F} {known : Vec 5 Fq}

theorem respond_refused {p : Public}
    (h : ¬ ((∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ c, p.tries sid a = .masked c)) :
    (∀ u, real O Q (.respond sid a σ known) (p, u) = PMF.pure (none, p, u)) ∧
      (∀ n, simulate Q (.respond sid a σ known) (p, n) = pure (none, p, n)) ∧ cost Q p (.respond sid a σ known) = 0 := by
  refine ⟨fun u => ?_, fun n => ?_, ?_⟩
  · simp only [real, answer, fix_pure]; split
    · exact absurd ⟨⟨_, _, _, _, _, ‹_›⟩, _, ‹_›⟩ h
    · rfl
  · simp only [simulate]; split
    · exact absurd ⟨⟨_, _, _, _, _, ‹_›⟩, _, ‹_›⟩ h
    · rfl
  · simp only [cost]; split
    · exact absurd ⟨⟨_, _, _, _, _, ‹_›⟩, _, ‹_›⟩ h
    · rfl
variable {old : ℕ} {k : lines18.Pub} {pub : Slot → Digits} {d : KeyVec} {dw : Slot → Fin 768 → Fp} {c : Poly}
theorem real_respond {p : Public} (hb : p.batch sid = some (old, k, pub, .ready d dw)) (ht : p.tries sid a = .masked c) (u : Secrets) :
    let y := (u.batch sid).tries a
    real O Q (.respond sid a σ known) (p, u) = PMF.pure (some (Field.z.of (embed ((u.y sid a).1 +
      scale c (modq (u.keying old).wide.1) + known) + Moulin.cover (y.Δ.2.1 + σ) y.Δ.2.2)), p.setTry sid a .done, u) := by
  simp only [real, answer, hb, ht, fix_pure, Batch.cover_total]
theorem both_respond (F : J.Facts O Q) (hb : J.p.batch sid = some (old, k, pub, .ready d dw)) (ht : J.p.tries sid a = .masked c) :
    ∃ J', J.Moves J' sid a ∧ J'.p = J.p.setTry sid a .done ∧ J'.box.log = J.box.log ∧
      both O Q (.respond sid a σ known) J = (if J.Clean sid a ∧ σ = (J.n.tries sid a).sum then
        PMF.pure (embed ((J.held sid a).y.1 + scale c (modq (J.s.1 - (J.n.keying old).D)) + known)) else unif _).map
          fun y => (some (Field.z.of y), J') := by
  have fit := ((F.batch _ _ _ _ _ hb).2.2.2 d dw rfl).2 a
  simp only [Joint.Fits, ht] at fit
  obtain ⟨pk, h1, h2⟩ := fit
  have h := F.held hb a
  have un (box : BlockSigner.State) : PMF.map (fun r => (r.1.1, (⟨r.1.2.1, r.1.2.2, J.s, r.2⟩ : Joint)))
      (srv O Q J.s (do let y ← sample (unif (Vec 5 Fp)); pure (some (Field.z.of y), J.p.setTry sid a .done, J.n)) box) =
      (unif _).map fun y => (some (Field.z.of y), ⟨J.p.setTry sid a .done, J.n, J.s, box⟩) := by
    rw [srv_bind, srv_sample, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
    exact congrArg _ (funext fun y => by rw [comp_apply, srv_pure, PMF.pure_map]; rfl)
  rw [both_eq]
  simp only [simulate, hb, ht]
  by_cases go : (J.n.tries sid a).ok ∧ σ = (J.n.tries sid a).sum
  · obtain ⟨p, rfl, rfl⟩ := h2 go.1
    have m := J.moves_move (st := .done) (l := J.p.signed) (x := J.n.tries sid a) (z := .spent) (lg := J.box.log)
      h rfl
    have e : J.move sid a .done J.p.signed (J.n.tries sid a) .spent J.box.log = ⟨J.p.setTry sid a .done, J.n, J.s,
        J.box.setAttempt (named sid) a { J.held sid a with stage := .spent }⟩ := by
      simp only [Joint.move, Notes.setTry, update_eq_self]; rfl
    rw [e] at m
    refine ⟨_, m, rfl, rfl, ?_⟩
    rw [if_pos go, srv_bind, srv_map, srv_release h h1, PMF.pure_map, PMF.pure_bind]
    by_cases acc : Accepts (row sid) (J.n.tries sid a).v (J.held sid a).r
    · rw [if_pos acc, if_pos (show J.Clean sid a ∧ _ from ⟨⟨go.1, acc⟩, go.2⟩), PMF.pure_map]
      simp only [Option.join_some, Option.elim_some, srv_bind, srv_pure, PMF.pure_bind, PMF.pure_map, modq_sub, scale_sub,
        add_sub_assoc]
    · rw [if_neg acc, if_neg (show ¬ (J.Clean sid a ∧ _) from fun c => acc c.1.2)]
      exact un _
  · refine ⟨_, J.moves_same .done, rfl, rfl, ?_⟩
    rw [if_neg go, if_neg (show ¬ (J.Clean sid a ∧ _) from fun c => go ⟨c.1.1, c.2⟩), srv_bind, srv_pure, PMF.pure_bind]
    exact un _

theorem step_respond (sid a σ known) : Step (.respond sid a σ known) := fun O Q => by
  refine ⟨fun J F ν G hG => ?_, fun J F => ?_, fun p u u' h G hG => ?_⟩
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ c, J.p.tries sid a = .masked c
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, c, ht⟩ := c
      obtain ⟨J', m, hp, -, e⟩ := both_respond (σ := σ) (known := known) F hb ht
      rw [e, mean_map, cost_respond hb ht, one_mul]
      refine le_trans ?_ (add_le_add (mean_mono _ fun y _ => le_after O hG ν sid (some (Field.z.of y), J')) le_rfl)
      rw [mean_comm, ← mean_add_const, mean_withKeys a]
      refine mean_mono _ fun e _ => le_trans (le_of_eq (congrArg _ (funext fun K => ?_))) (mean_cover (J.Clean sid a) _ σ _
        (fun y => G (some (Field.z.of y), J'.p, J'.plus O e.1 (update ν sid e.2))) fun _ => hG.le _)
      have e1 : (((J.plus O e.1 (update ν sid (withKeys e a K).2)).batch sid).tries a).Δ =
          (K.1, (if J.Clean sid a then 0 else K.2.1) - (J.n.tries sid a).sum, K.2.2) := by
        simp only [Joint.plus, Joint.batch, withKeys, update_self, Joint.keys, ht]
      rw [show Call.sid (.respond sid a σ known) = sid from rfl, real_respond hb ht, mean_pure, ← hp]
      simp only [show (withKeys e a K).1 = e.1 from rfl, e1]
      have := m.agree_keys (O := O) ν e (K := K) (K' := e.2.2.2 a) (by
        rw [hp, Public.setTry_self]; exact ⟨rfl, rfl, rfl, rfl, trivial⟩)
      rw [show (withKeys e a (e.2.2.2 a)).2 = e.2 from noise_self e.2 a] at this
      exact hG.agree _ _ _ _ this
    · have hb : both O Q (.respond sid a σ known) J = PMF.pure (none, J) := by
        rw [both_eq, (respond_refused (O := O) c).2.1, srv_pure, PMF.pure_map]
      exact couples_of_refused O Q J ν hG none (respond_refused c).1 hb
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ c, J.p.tries sid a = .masked c
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, c, ht⟩ := c
      obtain ⟨J', m, hp, hl, e⟩ := both_respond (σ := σ) (known := known) F hb ht
      intro r hr
      rw [e, PMF.mem_support_map_iff] at hr
      obtain ⟨y, -, rfl⟩ := hr
      have st : J'.p.tries sid a = .done := by rw [hp, Public.setTry_self]
      refine ⟨m.facts F hb (by simp only [Joint.Fits, st]) ⟨by rw [hl, hp]; exact F.log.1, ?_⟩,
        m.p.budget (by rw [ht]; exact ⟨nofun, nofun⟩) (by rw [hp]; rfl) (by rw [hb]; rfl) (by rw [cost_respond hb ht, if_pos st])⟩
      rw [hl, m.p.count]
      exact (add_le_add le_rfl (le_self_add.trans (m.p.unopened (by rw [st]; nofun) (by rw [hb]; rfl)))).trans F.log.2
    · exact keeps_of_refused F (by rw [both_eq, (respond_refused (O := O) c).2.1, srv_pure, PMF.pure_map])
        (respond_refused (O := O) c).2.2
  · by_cases c : (∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)) ∧ ∃ c, p.tries sid a = .masked c
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, c, ht⟩ := c
      have s := (h.batch sid _ hb).2.2.2 a
      rw [ht] at s
      rw [real_respond hb ht, real_respond hb ht, mean_pure, mean_pure, (h.batch sid _ hb).2.2.1, h.wide sid _ hb,
        show ((u.batch sid).tries a).Δ.2 = _ from s.2.2.2.2]
      refine hG.agree _ _ _ _ (h.moves (p.moves_set _ p.signed) fun _ => ?_)
      simp only [Public.setTry_self]; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, trivial⟩
    · rw [(respond_refused c).1, (respond_refused c).1, mean_pure, mean_pure]; exact hG.agree _ _ _ _ h
end Block.Sets.Core
