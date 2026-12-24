import ExactSeeds.Robust.Proof.RunsSoundTied
import ExactSeeds.Proof.RulesMarks
/-! # An audit catches a false refusal -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sound
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)
open Runs (Scene φ0_iff unmarked_iff honest_eq small_of_valid chal_append topsIn_append)
open ExactSeeds.Proof.Runs (Wired)
open ExactSeeds.Proof (marks)
open ExactSeeds.Proof.Loop (AllClear capped honest_capped honest_marked join_range capped_eq)

variable {E : Scene} {st : E.St} {r : Request E.Γ} {a : ℕ} {w : ℕ → Tops} {u : List Reply}
/-- Under a true reply to Top, the challenge of the attempt is that of the true view. -/
theorem chal_true {h : Held E.ρ} (l : a < r.attempts.length) (top : w a = tops (E.a.2.app (modq (h.nonce (r.name a))))) (u') :
    E.chal r (.tops w :: u) a = E.chal r (.tops (E.top0 r h) :: u') a := by
  simp only [Scene.chal, Scene.top0, if_pos l, top]
section Rows
variable (T : Tied st) (l : a < r.attempts.length) (top : w a = tops (E.a.2.app (modq (st.values.nonce (r.name a)))))
include T l top
/-- True rows of Shift and Mark on one side hold the values of the true view. -/
theorem mark_true {side s φ} (k : ((Reply.tops w :: u).length == 3) = side) (e : st.errors (r.name a) side = some 0)
    (h : (r, .tops w :: u, a, .shifts (s a)) ∈ st.seen) (h' : (r, .tops w :: u ++ [.shifts s], a, .marks φ) ∈ st.seen) :
    φ = E.markV r st.values side a (E.shiftV r st.values side a) := by
  obtain ⟨δ, e', es⟩ := (T.seen _ h).2.2
  rw [k] at e' es
  obtain rfl : δ = 0 := Option.some.inj (e'.symm.trans e)
  have := (T.seen _ h').2.2 _ s rfl
  rw [show ((Reply.tops w :: u ++ [Reply.shifts s]).length == 4) = side by simpa using k, es, chal_true l top []] at this
  exact this
/-- A true row of Low holds the value of the true view. -/
theorem low_true {g V} (e : E.stepAt r (.tops w :: u) = .low a g) (h : (r, .tops w :: u, a, .residues V) ∈ st.seen) :
    V = E.lowAt r st.values (E.five r st.values) a g := by
  obtain ⟨g', ⟨e', rfl⟩ | ⟨D, e', -⟩⟩ := (T.seen _ h).2.2 <;> cases e.symm.trans e'
  unfold Scene.lowAt
  rw [chal_true l top]
  simp only [topsIn, Scene.five, Scene.top0, if_pos l, top]
  rfl
omit T in
theorem eps_true : hints E r (some (.tops w)) a = E.eps r (E.five r st.values) a := by
  rw [show hints E r (some (.tops w)) = E.eps r [.tops w] from (eps_eq r [.tops w]).symm, Scene.eps, chal_true l top]; rfl
end Rows

theorem row_seen {v x t y} (h : Row st r (v ++ [x]) a t v.length) (hx : x = .low y ∨ x = .band y) :
    (r, v, a, .residues y) ∈ st.seen := by
  unfold Row at h
  rw [show (v ++ [x])[v.length]? = some x by simp, List.take_left' rfl] at h
  rcases hx with rfl | rfl <;> exact h
/-- If the rows of a refused attempt are true, the steps on true values give no signature on its nonce, under some gate in range. -/
theorem refused_true (V : E.Γ.Valid) (key : size E.s.2 ≤ 4) (K : Core E.C (hints E) st) (S : Seconds st) (T : Tied st) {j y}
    (R : Refused (hints E) st j y) (sound : y.Sound st (tops (E.a.2.app (modq (st.values.nonce y.name))))) :
    ∃ g, honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu y.req.msg) (st.values.nonce y.name) (st.values.gate g) =
      pure none := by
  obtain ⟨r, _, a⟩ := y
  obtain ⟨sent, l, v, x, rfl, ref⟩ := R
  change ∃ g, honest _ _ _ _ _ _ (st.values.nonce (r.name a)) _ = _
  dsimp only at sent l ref
  by_cases c : AllClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (st.values.nonce (r.name a))
  swap
  · exact ⟨default, honest_marked c _⟩
  have wired := T.wired (live_attempt K sent.has l).1 (live_attempt K sent.has l).2
  have clear := (unmarked_iff marks l wired).2 c
  have last : Row st r (v ++ [x]) a _ v.length := sound _ (by simp) (.inr (by simp))
  obtain ⟨side, φ, k, rfl⟩ | ⟨g, L, k, rfl⟩ | ⟨g, D, m, k, rfl⟩ := refuses_step ref
  · have z := ((refuses_mark k).1 ref).1
    cases side
    · obtain ⟨w, s, rfl⟩ := step_mark_false.1 k
      have r1 := sound 1 (by simp) (by simp)
      have := mark_true (u := []) (side := false) T l (sound 0 (by simp) (by simp)) rfl r1.1 r1.2 last
      refine (z (this.trans ?_)).elim
      simpa only [Scene.φ0, Scene.s0, if_pos l] using clear _ List.mem_cons_self
    · obtain ⟨w, s, ψ, s', rfl, -⟩ := step_mark_true.1 k
      have r3 := sound 3 (by simp) (by simp)
      have := mark_true (u := [.shifts s, .marks ψ]) (side := true) T l (sound 0 (by simp) (by simp)) rfl r3.1 r3.2 last
      refine (z (this.trans ?_)).elim
      simpa only [Scene.φ1, Scene.s1, if_pos l, if_pos (clear _ List.mem_cons_self)] using clear (E.φ1 r st.values) (by simp)
  · have k' := (stepAt_hints r v).trans (stepAt_of (List.prefix_append _ _) k nofun)
    have seen := row_seen last (.inl rfl)
    obtain ⟨w, _, _, _, _, _, rfl, -⟩ := step_tail (a := a) (g := g) (by rw [k]; rfl)
    have top : w a = _ := sound 0 (by simp) (by simp)
    have shut := (refuses_count k rfl).1 ref
    rw [low_true T l top k' seen] at shut
    refine ⟨_, (honest_eq (g := g) l key (small_of_valid V) (T.gate _) c).trans (congrArg pure (if_neg fun x => x.1 ?_))⟩
    rw [← eps_true l top, show topsIn (E.five r st.values) a = w a from (if_pos l).trans top.symm]
    exact shut
  · have k' := (stepAt_hints r v).trans (stepAt_of (List.prefix_append _ _) k nofun)
    have seen := row_seen last (.inr rfl)
    obtain ⟨u, L, w, rfl, e1, -, e2, hd, bn, rfl⟩ := step_band k
    obtain ⟨u, rfl⟩ : ∃ u', u = .tops w :: u' := by cases u <;> simp_all
    have top : w a = _ := sound 0 (by simp) (by simp)
    have fails := (refuses_banded k rfl).1 ref
    have eL := low_true T l top ((stepAt_hints r (.tops w :: u)).trans e1) (S j r (.tops w :: u) L a g (sent.take (by simp)) e2)
    obtain ⟨g', ⟨e', -⟩ | ⟨D, e', em⟩⟩ := (T.seen _ seen).2.2 <;> cases k'.symm.trans e'
    refine ⟨_, (honest_eq (g := g) l key (small_of_valid V) (T.gate _) c).trans (congrArg pure (if_neg fun x => ?_))⟩
    rw [← eps_true l top, show topsIn (E.five r st.values) a = w a from (if_pos l).trans top.symm, ← eL] at x
    exact x.2.elim bn.2 (em ▸ fails)
end Sound

open Common Sound ExactSeeds.Proof.Loop in
theorem auditSound : Completes.AuditSound := fun H Γ ρ C cap a s α B V hC h1 h2 r hr j _ y hy => by
  let E : Runs.Scene := ⟨H, Γ, ρ, C, cap, a, s⟩
  obtain ⟨K, S, T⟩ := sure_play (E := E) V hC B r hr
  intro n sound
  obtain ⟨g, e⟩ := refused_true (E := E) V h2 K S T ((K.audits j).refused y hy) sound
  have e' := (honest_capped (H := H) (σ := Γ.σ) (A := a.2) (mu := E.mu y.req.msg) h1 h2
    (join_range (T.kept (r.2.values.parts y.name).1).1 (T.fresh (r.2.values.parts y.name).2).1) (T.gate g)).symm.trans e
  rw [← capped_eq] at e'
  by_cases c : Γ.σ.Over (leakW (a.2.app (modq n)) 0) (leakY n 0)
  exacts [.inr c, .inl ((if_neg c).symm.trans e')]
end ExactSeeds.Robust.Proof
