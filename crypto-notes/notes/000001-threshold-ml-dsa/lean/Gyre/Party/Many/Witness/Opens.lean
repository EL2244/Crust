import Gyre.Party.Proof.HonestMain
/-! # In an honest batch that takes a message, all listed members begin the first attempts at one view -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial
open Gyre.Engine (Plan byShows spend)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}

/-- A run that has ended stays as it is under a larger cap on rounds. -/
theorem drive_more {me} : ∀ {n c xs}, (drive O H E Ends dec assemble me n c xs).1 ≠ .next → ∀ j,
    drive O H E Ends dec assemble me (n + j) c xs = drive O H E Ends dec assemble me n c xs
  | 0, _, _, h, _ => absurd rfl h
  | n + 1, c, xs, h, j => by
    rw [Nat.add_right_comm, drive, drive] at *
    split
    · next e => rw [e] at h; exact drive_more h j
    · rfl
theorem drive_same {me n n' c xs} (h : (drive O H E Ends dec assemble me n c xs).1 ≠ .next) (h' : (drive O H E Ends dec assemble me n' c xs).1 ≠ .next) :
    drive O H E Ends dec assemble me n c xs = drive O H E Ends dec assemble me n' c xs := by
  rw [← drive_more h n', ← drive_more h' n, Nat.add_comm]
/-- The second round after the request brings each listed member to an opening that begins attempts, after its lock and at a common view. -/
theorem signs_opens {x : Task} {me link fresh here} {s : Sharing} {P : Fin 1280 → Fq[X]} {s1 : Vec 5 Fq} {ctx m : Bytes} (hO : Sound O) (hd : Keeps dec)
    (kind : x.kind = .sign) (sh : x.sharing = some s) (hC : Committed O x me link fresh here) (hc : ctx.length ≤ 255) (hm : m.length < 2 ^ 31)
    (hP : ∀ j, (P j).natDegree ≤ x.who.f ∧ (P j).eval 0 = s1 j) :
    ∃ c xs, start O x me link fresh (fun i => some ⟨s, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), link i⟩) here = some (c, xs) ∧
      (Headed O x me link fresh c.batch → let τ := clear O x link fresh c.batch
      ¬ Zero O (round O H E Ends dec assemble me c xs).2.1.view (Engine.sign x.suite H (s.rho, E s.rho) s.t s1 (x.atOnce - 1) x.attempts τ) →
      ((List.range x.attempts).filterMap fun b => (x.suite.prepare (E s.rho) fun i => τ (2944 + x.suite.len * b + i)).run.2) ≠ [] →
      ∃ n, let r := drive O H E Ends dec assemble me n c xs
        r.1 = .ready ∧ ∃ c' xs' V, round O H E Ends dec assemble me (r.2.1.sign O (formatted ctx m) [] []).2 (fun i => (r.2.2 i).approve O ctx m) = (.next, c', xs') ∧
          ∀ i ∈ c.batch.listed, let z := (round O H E Ends dec assemble me c' xs').2.2 i
            z.batch = c.batch ∧ ∃ q v note g, z.phase = .running q ∧ q.locked = true ∧ q.view = V ∧ q.plan = .show v note g ∧ note ≠ []) := by
  obtain ⟨c, xs, st, ⟨-, l₀⟩, hK, fit, step⟩ := start_step (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) hO hC
    (fun i => some ⟨s, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), link i⟩) (fun i j => (P j).eval (i : Fq)) (by simp [sh])
  refine ⟨c, xs, st, fun head => ?_⟩
  intro τ nz ne
  generalize hrs : List.filterMap _ _ = rs at ne
  generalize hM : formatted ctx m = M
  let K : Party.Cast := ⟨x, c.batch, me, link, fresh⟩
  obtain ⟨b1, b2, b3, b4⟩ := hC.valid.2.2.2.2.2.2 kind
  obtain ⟨⟨v, g₀, hM'⟩, m1, m2, low⟩ := pair_sign H x (s.rho, E s.rho) s.t (x.atOnce - 1) b1 (K.tapePoly O) P (tapePoly_low hK)
    fun j => hK.f ▸ (hP j).1
  rw [hM'] at m1 m2 low
  obtain ⟨c₁, x₁, rd, h₁, l₁, -, -⟩ := step (.sum v g₀) (.inl ⟨_, _, rfl⟩) head (by simp only [Task.program, kind, sh, fit kind]; exact m1) fun i _ => by
    simp only [Task.program, kind, sh, fit kind]; exact m2 i
  have cl : (Plan.sum v g₀).map (pt 0) = Engine.sign x.suite H (s.rho, E s.rho) s.t s1 (x.atOnce - 1) x.attempts τ := by
    rw [m2 0, Nat.cast_zero]; congr 1
    · exact funext fun j => (hP j).2
    · exact funext (tapePoly_clear hK)
  rw [rd] at nz
  obtain ⟨s₁, s₂⟩ := shape_sign H x (s.rho, E s.rho) s.t s1 (x.atOnce - 1) ⟨b1, b2⟩ τ
  obtain ⟨c₂, x₂, V₂, u, g, Q, go, h₂, low₂, hu, e, q, l₂, -⟩ := to_lock (dec := dec) (assemble := assemble) hK 20 h₁ low (cl ▸ s₁) (cl ▸ s₂)
    (cl ▸ nz) (.inl ⟨_, _, rfl⟩) (by omega)
  obtain ⟨a1, -, -, a3⟩ := lock_sign (assemble := assemble) hK hd kind h₂ low₂ hu e (by omega) hc hm
  obtain ⟨n, -, en⟩ := ((Goes.one (K := K) rd (by omega)).trans go).last rfl (by rw [a1]; simp)
  have lowQ : (Q.map Prod.fst).Low K.B.f := by have := low₂.2 (u.map (pt 0)); simp only [e] at this; exact this
  rw [hrs] at q
  refine ⟨n, ?_⟩
  simp only [show drive O H E Ends dec assemble me n c xs = _ from en]
  obtain ⟨N, hN⟩ : ∃ N, 2 * x.attempts = N + 1 + 1 := ⟨2 * x.attempts - 2, by omega⟩
  rw [hN, Engine.spend_none _ _ _ _ _ _ _ ne] at q
  cases Q <;> simp only [Plan.map, reduceCtorEq, Plan.ask.injEq] at q
  rename_i kk
  have q' := congrFun q M
  have lowM := lowQ M
  cases hkk : kk M <;> simp only [hkk, Plan.map, reduceCtorEq, Plan.echo.injEq] at q' lowM
  rw [hM] at a3
  obtain ⟨-, -, y3, V₃, h₃⟩ := a3 kk _ rfl hkk
  obtain ⟨u₄, g₄, rfl⟩ := spend_show x s s1 M (by omega) N ne q'
  have nn : ((rs.take (x.atOnce - 1 + 1)).map fun r => (x.suite.pub r, M)) ≠ [] := by simpa using ne
  obtain ⟨c₄, x₄, r₄, h₄, -⟩ := echo_step (dec := dec) (assemble := assemble) hK h₃ (by omega) (by simp only [shownOn, if_neg nn]; decide) (by simp)
  have hv : u₄.length ≤ 2 ^ 24 := by
    obtain ⟨t1, t2, -⟩ := set_run H E x s s1 M (rs.take (x.atOnce - 1 + 1)) (by simpa using ne) (by simp; omega)
    rw [spend_set _ _ _ _ _ _ ne] at q'
    generalize Engine.together (S := Fq) false x.suite.joint _ = T at q' t1 t2
    cases T with
    | ret a => simp [Circuit.Circ.run] at t2
    | ask r f =>
      simp only [Plan.map, byShows, Plan.show.injEq] at q'
      have := t1.2.1
      rwa [← q'.1, List.length_map] at this
  obtain ⟨d, own, ys, o, r⟩ := show_opened (assemble := assemble) hK hd h₄ lowM hv (by simp only [shownOn, if_neg nn]; decide)
  refine ⟨a1, c₄, x₄, O.view V₃ 5 [], r₄, fun i hi => ?_⟩
  rw [show round O H E Ends dec assemble me c₄ x₄ = _ from r]
  have a := (o.mem i hi).1
  exact ⟨a.batch, _, _, _, _, a.phase, rfl, rfl, rfl, nn⟩
end Gyre.Party.Many.Witness
