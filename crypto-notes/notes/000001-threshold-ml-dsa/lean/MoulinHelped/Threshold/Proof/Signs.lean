import MoulinHelped.Threshold.Proof.Relay
import MoulinHelped.Threshold.Proof.Said
import MoulinHelped.Threshold.Proof.SaidEarly
import MoulinHelped.Proof.Correct.Phase
import Common.Threshold.Proof.Course
/-! # A complete phase with a valid signature is carried into the common game, where the coordinator notes the signature -/
open Common.Threshold MoulinHelped.Approvals MoulinHelped.Lineage
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch MoulinHelped.Correct
open Common.Hop (fixed_bind fixed_map fixed_pure avg_le_avg avg_const)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {o : Oracles} {z : GameState G}

theorem Follows.some {β : Type} {p : X (β × GameState G)} {q} (h : Follows o p q) {y z} (m : (y, z) ∈ (fixed o p).support) :
    ∃ r ∈ (fixed o q).support, Link z r.1.2 r.2 := by
  by_contra u
  have := (h (fun r => if r.2 = z then 1 else 0) (fun r => if Link z r.1.2 r.2 then 1 else 0) fun _ _ _ _ L => by
    dsimp only; split_ifs with a b; exacts [le_rfl, (b (a ▸ L)).elim, zero_le, le_rfl]).trans
      ((avg_le_avg (F' := fun _ => 0) fun r m => (if_neg fun L => u ⟨r, m, L⟩).le).trans_eq (avg_const ..))
  exact m (by simpa using (ENNReal.le_tsum (y, z)).trans this)
theorem plays_link (hG : G.Ok) (h : Plays o z) : ∃ s c, (model G).Course o G.corrupt c ∧ Link z s c := by
  induction h with
  | init => exact ⟨_, _, .first (S := scheme G) (y := ((), fun _ => [], GameState.init)) ((PMF.mem_support_pure_iff ..).2 rfl), link_first⟩
  | @step x _ _ _ _ q d ih =>
    obtain ⟨s, c, h, L⟩ := ih
    by_cases u : Carried x
    swap
    · rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | ⟨e, r⟩) <;> try exact (u q).elim
      cases (Lineage.step hG o (.online (.peek e r)) trivial L.inv.core d).2.1
      exact ⟨s, c, h, L⟩
    obtain ⟨r, m, L'⟩ := (follows_carry hG L _ u).some d
    exact ⟨_, _, h.serve _ m, L'⟩
theorem eq_pure {α : Type} {p : PMF α} {a} (h : ∀ b ∈ p.support, b = a) : p = .pure a := by
  have e : p.support = {a} := Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨p.support_nonempty, h⟩
  refine PMF.ext fun b => ?_
  by_cases u : b = a
  · rw [u, PMF.pure_apply_self]; exact (p.apply_eq_one_iff a).2 e
  · rw [PMF.pure_apply_of_ne _ _ u]; exact (p.apply_eq_zero_iff b).2 fun m => u (h b m)
theorem valid_of {v : Phase G} {held good} (h : fixed o (gives v held good z) = .pure true) :
    let A := o (.a v.key.rho); ∃ p wt, let σ := assemble (v.key.pk A) wt p (v.z (picksAt o v) p)
      v.digits A v.τ = some wt ∧ Correct.Picked o v.d.task.row (v.key.pk A) v.msg wt p ∧ Accepted o (v.key.pk A) v.msg σ ∧ v.attempts ≠ [] ∧
      ∀ good', (∀ a s, good z A a s p σ → good' z A a s p σ) → fixed o (gives v held good' z) = .pure true := by
  intro A
  have no (e : PMF.pure false = PMF.pure true) : False := by simpa using congrArg PMF.support e
  rw [gives, fails_eq] at h
  rcases hp : picksAt o v v.τ with _ | p <;> rcases hw : v.digits (o (.a v.key.rho)) v.τ with _ | wt <;> rw [hp, hw] at h
  iterate 3 exact (no h).elim
  dsimp only at h
  rw [fixed_bind] at h
  have all (b) (m : b ∈ (fixed o (KeyOnly.accepts hash 55 (v.key.pk A) v.msg (assemble (v.key.pk A) wt p (v.z (picksAt o v) p)))).support) :
      v.τ ∈ v.taken (picksAt o v) ∧ ∃ a s, held z A (picksAt o v) a s ∧
        ¬ ¬ (b ∧ good z A a s p (assemble (v.key.pk A) wt p (v.z (picksAt o v) p))) :=
    of_decide_eq_true ((PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_bind_iff ..).2 ⟨b, m, (PMF.mem_support_pure_iff ..).2 rfl⟩))
  have acc : Accepted o (v.key.pk A) v.msg (assemble (v.key.pk A) wt p (v.z (picksAt o v) p)) :=
    eq_pure fun b m => let ⟨_, _, _, _, u⟩ := all b m; eq_true (not_not.1 u).1
  obtain ⟨tk, a, s, H, hq⟩ := all True (by rw [show fixed o _ = _ from acc]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨p, wt, rfl, picked_iff.2 ?_, acc, List.ne_nil_of_mem (List.mem_of_mem_filter (List.mem_of_mem_filter tk)), fun P u => ?_⟩
  · simp only [picksAt, Ask.ans] at hp
    split_ifs at hp
    rwa [hw, Option.bind_some] at hp
  · rw [gives, fails_eq, hp, hw]
    dsimp only
    rw [fixed_bind, show fixed o _ = _ from acc, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (decide_eq_true ⟨tk, a, s, H, not_not.2 ⟨trivial, u a s (not_not.1 hq).2⟩⟩)
attribute [local irreducible] pickOffset digest KeyOnly.accepts in
theorem finish_eq (u : Unit) {key : KeyInfo} (S aux) {m wt p y} (pick : Correct.Picked o (G.params key.committee).row (key.pk (o (.a key.rho))) m wt p)
    (acc : Accepted o (key.pk (o (.a key.rho))) m (assemble (key.pk (o (.a key.rho))) wt p y)) :
    fixed o ((scheme G).verify u (holding G key).key m (assemble (key.pk (o (.a key.rho))) wt p y)) = .pure True ∧
      fixed o ((forming G).finish u ⟨holding G key, S, m, aux⟩ (wt, y - offset p.k)) = .pure (.signature (assemble (key.pk (o (.a key.rho))) wt p y)) := by
  have v : fixed o ((scheme G).verify u (holding G key).key m (assemble (key.pk (o (.a key.rho))) wt p y)) = .pure True := acc
  have : fixed o ((forming G).form u ⟨holding G key, S, m, aux⟩ (wt, y - offset p.k)) = .pure (some (assemble (key.pk (o (.a key.rho))) wt p y)) := by
    show fixed o (digest hash (key.pk (o (.a key.rho))) m >>= fun mu => pickOffset (G.params key.committee).row hash (key.pk (o (.a key.rho))).A mu wt >>=
      fun p' => pure (p'.map fun p' => assemble (key.pk (o (.a key.rho))) wt p' (y - offset p.k + offset p'.k))) = _
    rw [← LawfulMonad.bind_assoc, fixed_bind, show fixed o _ = _ from pick, PMF.pure_bind, fixed_pure, Option.map_some, sub_add_cancel]
  refine ⟨v, ?_⟩
  rw [Scheme.Forming.finish, fixed_bind, this, PMF.pure_bind]
  dsimp only
  rw [fixed_bind, v, PMF.pure_bind, fixed_pure, if_pos trivial]
theorem ends_of (hG : G.Ok) (h : Plays o z) {v : Phase G} {held good S K ts m b past sid}
    (e : v.d = ⟨.batch S v.key K, { request := (ts, m), fast := b } :: past⟩) (ok : v.d.task.Ok) (hs : v.d.sid = some sid) (sg : z.2.Signed v.d)
    (valid : fixed o (gives v held good z) = .pure true) : Ends o v held good := by
  obtain ⟨s, c, hc, L⟩ := plays_link hG h
  obtain ⟨p, wt, hw, pick, acc, ne, again⟩ := valid_of valid
  let a : Opened G := ⟨S, v.key, K, ts, m, b, past, sid, wt, v.z (picksAt o v) p - offset p.k⟩
  have ed : v.d = a.transcript := e
  have et : v.attempts = a.attempts := by rw [Phase.attempts, e]; rfl
  have er : requestOf v sid = a.request := by rw [requestOf, et, Phase.msg, e]; rfl
  obtain ⟨i, -⟩ := ok.2.1
  obtain ⟨new, live⟩ := live_of hG L i a (ed ▸ ok) (et ▸ ne) (ed ▸ hs) (ed ▸ sg)
  have row : v.d.task.row = (G.params v.key.committee).row := by rw [e]; rfl
  rw [row] at pick
  obtain ⟨v₁, v₂⟩ := finish_eq c.log.pub v.d.task.signers (.attempts sid v.attempts (v.d.past.head?.any (·.fast))) pick acc
  obtain ⟨c', hc', sh, nt, dl⟩ := Coordinated.course_delivers (F := forming G) (p := s.session i a) (r := requestOf v sid) idles hc v₂ v₁ new trivial
    (by rw [er]; exact live)
  exact ⟨c', _, sid, hc', hs, dl, by rw [sh, L.shared]; exact again _ fun _ _ u => ⟨u, wt, hw, nt⟩⟩
theorem logged : Logged := fun _ _ _ hG h => ⟨(course_early hG (Coordinated.course_strip h)).2, (course_said hG (Coordinated.course_strip h)).2.1⟩
end MoulinHelped.Threshold
