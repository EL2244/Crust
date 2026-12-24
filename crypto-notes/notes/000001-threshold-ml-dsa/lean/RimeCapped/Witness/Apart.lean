import RimeCapped.Witness.Wins
import RimeCapped.Witness.ControlClaims
/-! # The two wins differ -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {α β : Type} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair}

namespace Apart
/-- Each result of the caller's code, with the party's state after it, meets P. -/
def Goes (O : Ora D) (i : Fin ρ.T) (a : Rho × Mat) (x : Pair) (p : Lead D α) (s : State ρ) (P : α → State ρ → Prop) : Prop :=
  ∀ r, Can O.rel (p.serve (answer D i a x) s) r → P r.1 r.2
variable {s : State ρ}
theorem goes_bind {p : Lead D α} {f : α → Lead D β} {P} (h : Goes O i a x p s fun v s' => Goes O i a x (f v) s' P) :
    Goes O i a x (p >>= f) s P := fun r c => let ⟨u, c, c'⟩ := can_bind.1 (serve_seq _ p f s ▸ c); h u c r c'
theorem goes_obind {p : OptionT (Lead D) α} {f : α → OptionT (Lead D) β} {P}
    (h : Goes O i a x p.run s fun o s' => ∃ v, o = some v ∧ Goes O i a x (f v).run s' P) : Goes O i a x (p >>= f).run s P :=
  goes_bind fun r c => by obtain ⟨v, e, k⟩ := h r c; rw [e]; exact k
theorem goes_pure {v : α} {P} (h : P v s) : Goes O i a x (pure v) s P := fun _ c => by cases c; exact h
theorem goes_call {m : Move ρ} {P} (h : ∀ r, Can O.rel (answer D i a x m s) r → P r.1 r.2) : Goes O i a x (call m) s P :=
  fun r c => h r (serve_call (answer D i a x) m s ▸ c)
theorem goes_is {m : Move ρ} {P v} (h : Is O.rel (answer D i a x m s) v) (k : P v.1 v.2) : Goes O i a x (call m) s P :=
  goes_call fun _ c => h.eq _ c ▸ k
theorem goes_reads {p : Lead D α} {v P} (h : Reads (passing_answer (O := O) i a x) p v) (k : P v s) : Goes O i a x p s P :=
  fun r c => by obtain ⟨e, e'⟩ := h.eq _ _ c; rw [e, ← e']; exact k
theorem padded_some {γ : Type} [Fintype γ] [Nonempty γ] {v} (m : v ∈ (padded (pure false) γ).support) : ∃ p, v.2 = some p := by
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨_, b, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨p, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  cases (PMF.mem_support_pure_iff _ _).1 b
  cases (PMF.mem_support_pure_iff _ _).1 m
  exact ⟨p, rfl⟩
variable {n : ℕ} (S : Steady D n) (F : O.Fits)
include S F
theorem low_some (gid l sd) : ∃ p, (O.C (.low gid l sd)).2 = some p := padded_some (S.draws.2.2.1 ▸ F.1 (.low gid l sd))
theorem high_some (gid l sd) : ∃ p, (O.C (.high gid l sd)).2 = some p := padded_some (S.draws.2.2.2 ▸ F.1 (.high gid l sd))
theorem lows_some {gid list} {sds : Fin ρ.T → Seed} (h : ∀ l, (O.C (.low gid l (sds l))).1 = (list l).1) :
    ∃ p, O.lows gid list sds = some p := Option.isSome_iff_exists.1 <| isSome_every.2 fun l => by
  obtain ⟨p, e⟩ := low_some S F gid l (sds l)
  rw [if_pos (h l), e]; rfl
theorem commit_some (A gid tk) : ∃ r u, O.commit i A gid tk = some (r, u) ∧ r.1 = u.cm ∧ r.2.1 = u.cm' ∧ (O.C (.low gid i u.sd)).1 = u.cm := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (isSome_every.2 fun j => S.draws.1 A (O.C (.draw tk 0 j)))
  obtain ⟨p, e'⟩ := low_some S F gid i (O.C (.seeds tk)).1
  obtain ⟨p', e''⟩ := high_some S F gid i (O.C (.seeds tk)).2
  simp only [Ora.commit, e, e', e'', Option.bind]
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩
end Apart
open Apart

theorem can_approved (S : Steady D 1) (F : O.Fits) {gid msg l r}
    (c : Can O.rel ((approved D i x gid msg (a, l)).serve (answer D i a x) start) r) :
    r.1 = O.blank a msg ∧ r.2.key = some 0 ∧ r.2.approved = [msg] ∧ r.2.flagged = [] := by
  refine (?_ : Goes O i a x _ _ fun o s => o = O.blank a msg ∧ s.key = some 0 ∧ s.approved = [msg] ∧ s.flagged = []) r (can_deal c)
  refine goes_bind (goes_is (v := ((), ⟨some 0, some gid, [], .empty, [], []⟩)) ((Is.pure _).congr (by simp)) ?_)
  refine goes_bind (goes_bind (f := fun _ => pure ()) ?_)
  refine goes_obind (goes_obind (goes_call fun u c => ?_))
  obtain ⟨_, tk, -, rfl⟩ := can_answer_commit rfl c
  obtain ⟨q, u, e, e1, e2, e3⟩ := commit_some (i := i) S F a.2 gid tk
  simp only [e, Option.map, Option.toList, List.nil_append]
  refine ⟨_, rfl, goes_obind (goes_reads (Reads.lift (.each fun _ => (Reads.ask _).bind ((Reads.ask _).bind (.pure _)))) ⟨_, rfl, ?_⟩)⟩
  refine goes_obind (goes_is (is_open O i a x (u := u) rfl rfl _ _) ?_)
  obtain ⟨-, -, -, -, k, -, k'⟩ := S.room
  rw [if_pos ⟨by rw [update_self, e1, e2], by simpa [Books.empty] using k, by simpa using k'⟩]
  refine ⟨_, rfl, goes_pure ⟨_, rfl, goes_obind (goes_is (is_answer_refine O i a x rfl rfl _ _) ?_)⟩⟩
  obtain ⟨lows, e4⟩ := lows_some S F (gid := gid) (sds := update 0 i u.sd)
    (list := update (fun l => ((O.C (.low gid l 0)).1, (O.C (.high gid l 0)).1)) i (q.1, q.2.1)) fun l => by
    by_cases h : l = i
    · subst h; rw [update_self, update_self, e3, e1]
    · rw [update_of_ne h, update_of_ne h]; rfl
  simp only [Ora.refine, e4, Option.bind, Option.map]
  refine ⟨_, rfl, goes_is (is_reveal O i a x rfl rfl _ _) ?_⟩
  rw [if_pos (by simp)]
  exact goes_pure (goes_reads (reads_blank a msg) ⟨rfl, rfl, rfl, rfl⟩)

theorem apart : Apart := fun ρ D i x gid msg S e => by
  have ends (O : Ora D) (F : O.Fits) v (k : Ends O (answer D i) (approved D i x gid msg) v) :
      v.out = O.blank v.a msg ∧ v.state.key = some 0 ∧ v.state.approved = [msg] ∧ v.state.flagged = [] := by
    obtain ⟨l, m, c⟩ := k.unlog
    obtain ⟨a, y, o, s, log⟩ := v
    have m' := mem_search m
    rw [e] at m'
    cases (PMF.mem_support_pure_iff _ _).1 m'
    exact can_approved S F c
  rw [tied, tied]
  refine ⟨odds_one (none_notMem_search S.piece) fun O F v k b c => ?_, odds_zero fun O F v k c => ?_⟩ <;>
    obtain ⟨e1, e2, e3, e4⟩ := ends O F v k <;> simp only [Verified, e1, e2, e3, e4, Option.elim] at c
  · exact (can_blank c).2 (by simp)
  · simpa [Ora.blank] using (can_blank c).1 trivial
end RimeCapped.Wit
