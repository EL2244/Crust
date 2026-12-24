import RimeCapped.Levers.Witness.HonestRun
import RimeCapped.Levers.Witness.Samplers
import RimeCapped.Witness.ZeroPath
/-! # The honest run: all compute one input, and the protocol signs -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
variable {ρ : Row} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Fin ρ.T → Pair} {y : Pair} {ω : ℕ} {gid : Dig} {F msg : Bytes}
  {t : Vec 6 Fq} {o : Option Forgery} {S : Fin ρ.T → State ρ}

theorem Crewed.free {α : Type} {p : Crew D α} {S' v} (c : Crewed O i a y p S v S') : Crewed O.free i a y p S v S' :=
  c.imp fun _ c => c.imp fun _ c => ⟨free_of c.1, c.2⟩
/-- The pieces of the other parties, and the session that a run of crew plays. -/
theorem crew_ends {l r} (c : Can O.rel ((crew D i ω gid F msg (a, l)).serve (answer D i a y) start) r) :
    ∃ x o S, (∀ l, ∃ k ∈ (D.search 64).support, x l = k.elim 0 (·.1)) ∧ r.1.1 = o.getD nothing ∧ r.2 = S i ∧ (∀ l ≠ i, r.1.2 l = S l) ∧
      Crewed O.free i a y (session D i ω a x (∑ l, image a.2 (whole (update x i y l))) gid F msg).run
        (fun _ => keyed (∑ l, image a.2 (whole (update x i y l))) gid) o S := by
  obtain ⟨x, hx, u, d, rfl⟩ := (can_crew (inp := (a, l))).1 c
  exact ⟨x, u.1.1, update u.1.2 i u.2, hx, rfl, (update_self i u.2 u.1.2).symm, fun l h => (update_of_ne h ..).symm, (crewed_of d).free⟩
theorem honest_ends {v} (e : Ends O (answer D i) (honest D i ω gid F msg) v) :
    ∃ l st, some (v.x, l) ∈ (D.search 64).support ∧ Can O.rel ((crew D i ω gid F msg (v.a, l)).serve (answer D i v.a v.x) start) ((v.out, st), v.state) := by
  obtain ⟨l, m, c⟩ := e.unlog
  rw [honest, serve_map] at c
  obtain ⟨u, c, e⟩ := can_map.1 c
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  exact ⟨l, u.1.2, m, e ▸ e' ▸ c⟩
theorem ct_ne (mu w) : O.ct mu w ≠ [] := fun h => by have := congrArg List.length h; rw [Ora.ct, length_take48] at this; cases this
theorem given_eq {k w z σ} : given O ω k msg w z = some σ ↔ (size z < 524288 - 196 ∧
    (∀ p, useHint ((combine k (O.ct (O.mu k msg) w) (O.ch (O.mu k msg) w) w z).h p) (reached k (O.ch (O.mu k msg) w) z p) = w p) ∧
    weight (combine k (O.ct (O.mu k msg) w) (O.ch (O.mu k msg) w) w z).h ≤ ω) ∧ (msg, combine k (O.ct (O.mu k msg) w) (O.ch (O.mu k msg) w) w z) = σ := by
  simp only [given, Option.ite_none_right_eq_some, Option.some.injEq]
/-- What the coordinator gives out is accepted at the input of w. -/
theorem is_verified {v : View ρ Forgery} {w z} (k : v.state.key = some t) (g : given O.free ω (.of v.a t) msg w z = some v.out) (new) :
    weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧ Is O.rel (Verified D new v) (new v (O.mu (.of v.a t) msg ++ w1Encode w)) := by
  obtain ⟨⟨a, b, c⟩, e⟩ := (given_eq (O := O)).1 g
  obtain ⟨p, p', -⟩ := combine_passes (Q := Empty) (R := fun _ => Unit) O.H (.of v.a t) msg w z b a
  refine ⟨e ▸ c, e ▸ rfl, ?_⟩
  rw [Verified, k, Option.elim]
  refine (is_forged O _ _ _).congr ?_
  have p : w1At (.of v.a t) v.out.2 (O.H v.out.2.ct) = w := e ▸ p
  have p' : size (centred v.out.2.z) < 524288 - 196 := e ▸ p'
  rw [p, show v.out.1 = msg from e ▸ rfl]
  exact propext ⟨And.right, fun h => ⟨⟨p', e ▸ rfl⟩, h⟩⟩
theorem not_verified {v : View ρ Forgery} (e : v.out = nothing) (new) : ¬ Can O.rel (Verified D new v) True := fun c => by
  rw [Verified] at c
  rcases k : v.state.key with _ | t <;> rw [k, Option.elim] at c
  · exact (can_pure.1 c).mp trivial
  · have := (of_eq_true ((is_forged O _ _ _).eq _ c).symm).1.2
    rw [e] at this
    exact ct_ne _ _ this.symm
/-- A run gives nothing, or a signature at a flagged input. -/
theorem signed_or {v} (e : Ends O (answer D i) (honest D i ω gid F msg) v) : v.out = nothing ∨ ∃ input, (weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧
    v.state.approved = [msg] ∧ input ∈ v.state.flagged ∧ v.state.books.res = 1) ∧ ∀ new, Is O.rel (Verified D new v) (new v input) := by
  obtain ⟨l, st, -, c⟩ := honest_ends e
  obtain ⟨x, o, S, -, e₁, e₂, -, c⟩ := crew_ends c
  rcases session_ends rfl c with ⟨rfl, -⟩ | ⟨B, -, ⟨rfl, -⟩ | ⟨j, e, I, r, n, -, -, ⟨k, ap, res, fl⟩, g⟩⟩
  iterate 2 exact .inl e₁
  rcases o with _ | σ
  · exact .inl e₁
  rw [← show v.state = S i from e₂] at k ap res fl
  rw [← show v.out = σ from e₁] at g
  have h new := is_verified k g.symm new
  exact .inr ⟨_, ⟨(h fun _ _ => True).1, (h fun _ _ => True).2.1, ap, fl, res⟩, fun new => (h new).2.2⟩

theorem agrees : Agrees := fun ρ D i ω gid F msg => by
  refine ⟨odds_zero fun O _ v e c => ?_, odds_zero fun O _ v e c => ?_, fun w => tied ρ D i w _ ▸ odds_zero fun O _ v e c => ?_⟩
  · obtain ⟨l, hl, f, f', ready, ready', j, r, hr, r', hr', s, s', ne⟩ := of_eq_true (can_pure.1 c).symm
    obtain ⟨_, -, c⟩ := e.unlog
    obtain ⟨x, o, S, -, -, e₂, e₃, c⟩ := crew_ends c
    rw [show v.state = S i from e₂] at s
    rw [show v.out.2 l = S l from e₃ l hl] at s'
    rcases session_ends rfl c with ⟨-, h, -⟩ | ⟨B, h, -⟩
    · exact h _ _ _ s
    cases h _ _ _ s; cases h _ _ _ s'
    obtain ⟨e, I, u, L⟩ := Begun.lives_of_ready hr
    rw [Option.mem_def, L.ready, Option.bind_eq_some_iff] at hr hr'
    obtain ⟨n, hn, hr⟩ := hr; obtain ⟨n', hn', hr'⟩ := hr'
    cases hn.symm.trans hn'
    rw [Option.ite_none_right_eq_some] at hr hr'
    cases hr.2; cases hr'.2; exact ne rfl
  · obtain ⟨b, c, h⟩ := can_bind.1 c
    obtain ⟨n, h⟩ := of_eq_true (can_pure.1 h).symm
    obtain ⟨_, p, k⟩ := (signed_or e).resolve_left n
    exact h ((k _).eq _ c ▸ p)
  · rcases signed_or e with n | ⟨_, p, k⟩
    · exact not_verified n _ c
    have := of_eq_true ((k _).eq _ c).symm
    split_ifs at this
    · exact this (by simp [p.2.1, p.2.2.1])
    · exact this p.2.2.2.1

/-- On these answers no step of a session fails. -/
structure Lucky (O : Ora D) (ω : ℕ) (a : Rho × Mat) (X : Fin ρ.T → Pair) (gid : Dig) (F msg : Bytes) (t : Vec 6 Fq) : Prop where
  commits : ∀ l tk, O.commit l a.2 gid tk ≠ none
  room : ρ.K ≤ ρ.Qa ∧ (Books.empty : Books ρ).Holds ρ.ns ∧ 0 < ρ.Q ∧ 0 < ρ.ns
  flags : ∀ B : Begun O a.2 gid (a, t) F, ∃ j, ∀ l, (B.ready (O.mu (.of a t) msg) (X l) l j).isSome
  passes : ∀ (B : Begun O a.2 gid (a, t) F) j e s r n, B.Lives j e s r → let w := candidate s.2 (B.pos j s r) n
    given O ω (.of a t) msg w (ρ.off (a, t) F e (beta (B.lo j)) + ∑ l, ((B.Y l j).1 + scale (O.ch (O.mu (.of a t) msg) w - ρ.fixed) (whole (X l)).1)) ≠ none
theorem Lucky.gives (L : Lucky O ω a (update x i y) gid F msg t) (hO : O.free = O)
    (c : Crewed O i a y (session D i ω a x t gid F msg).run (fun _ => keyed t gid) o S) : o.getD nothing ≠ nothing := by
  rcases session_ends hO c with ⟨-, -, ⟨l, tk, h⟩ | h⟩ | ⟨B, -, ⟨-, h⟩ | ⟨j, e, I, r, n, K, -, -, g⟩⟩
  · exact absurd h (L.commits l tk)
  · exact absurd ⟨L.room.1, L.room.2.1⟩ h
  · exact absurd ⟨L.flags B, L.room.2.2⟩ h
  · obtain ⟨σ, h⟩ := Option.ne_none_iff_exists'.1 (L.passes B j e I r n K)
    rw [g, h, ← (given_eq.1 h).2]
    exact fun h => ct_ne _ _ (congrArg (·.2.ct) h)
theorem Begun.lives {A : Mat} {pk} (B : Begun O A gid pk F) {j} (h : ∃ e, (B.sets j e).isSome)
    (f : ∀ l I, (D.finer A (B.Y l j) I (O.C (.draw (B.tk l) 1 j))).isSome) : ∃ e s r, B.Lives j e s r :=
  ⟨h.choose, _, fun l => (D.finer ..).get (f l _), dif_pos h, (Option.some_get h.choose_spec).symm, fun l => (Option.some_get (f l _)).symm⟩
end RimeCapped.Levers.Wit
