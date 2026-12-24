import Gyre.Party.Proof.HonestEnds
import Gyre.Party.Proof.HonestStart
/-! # Progress under an honest coordinator -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}
open Gyre.Circuit (keyPrepare keyFinish)
open Gyre.Engine (byShows spend keyRest)

/-- Any `T` or more of the parties serve, the listed ones among them: those that key generation gives shares can sign. -/
theorem Committed.fewer {x me link fresh here few} (h : Committed O x me link fresh here) (s : few.Sublist here) (l : x.who.T ≤ few.length) :
    Committed O x me link fresh few :=
  ⟨h.valid, ⟨s.trans h.enough.1, l⟩, fun i hi => h.keys i (s.subset hi), fun i hi j hj => h.links i (s.subset hi) j (s.subset hj),
    fun i hi => h.hellos i (s.subset hi)⟩
theorem generates : Generates O H E Ends dec assemble := by
  intro x me link fresh here hO hd kind hC
  have sh : x.sharing = none := by
    have := hC.valid.2.2.2.1; cases h : x.sharing <;> simp_all
  obtain ⟨c, xs, st, ⟨li, l₀⟩, hK, -, step⟩ := start_step (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) hO hC
    (fun _ => none) (fun _ => 0) (by simp [sh])
  refine ⟨c, xs, st, li, fun head => ?_⟩
  intro τ
  let K : Cast := ⟨x, c.batch, me, link, fresh⟩
  obtain ⟨⟨v, k, hM⟩, m1, m2, low⟩ := pair_keygen E (K.tapePoly O) (tapePoly_low hK)
  rw [hM] at m1 m2 low
  obtain ⟨c₁, x₁, rd, h₁, l₁, -, -⟩ := step (.sum v k) (.inl ⟨_, _, rfl⟩) head (by simp only [Task.program, kind]; exact m1) fun i _ => by
    simp only [Task.program, kind]; exact m2 i
  have cl : (Plan.sum v k).map (pt 0) = Engine.keygen E τ := (m2 0).trans (congrArg _ (funext fun t => by
    rw [Nat.cast_zero]; exact tapePoly_clear hK t))
  rw [rd, or_iff_not_imp_left]
  intro nz
  obtain ⟨s1, s2⟩ := shape_keygen E τ
  obtain ⟨c₂, x₂, V₂, u, g, P, go, h₂, low₂, hu, e, q, l₂, -⟩ := to_lock (dec := dec) (assemble := assemble) hK 20 h₁ low (cl ▸ s1) (cl ▸ s2)
    (cl ▸ nz) (.inl ⟨_, _, rfl⟩) (by omega)
  replace go := (Goes.one (K := K) rd (by omega)).trans go
  obtain ⟨d, own, ys, o, r⟩ := show_opened (assemble := assemble) hK hd h₂ low₂ hu (by omega)
  have nk : ¬ c₂.task.kind = .sign := by rw [h₂.calm.task]; simp [kind]
  simp only [e, Plan.map, afterOpening, if_neg nk] at r
  have lowP : (P.map Prod.fst).Low K.B.f := by have := low₂.2 (u.map (pt 0)); simp only [e] at this; exact this
  cases hk : (keyPrepare fun t => τ (2944 + t)).run.2 with
  | none =>
    rw [hk] at q
    obtain rfl : P = .stop := by revert q; cases P <;> simp [Plan.map, keyRest]
    obtain ⟨n, ln, e⟩ := go.last r (by simp [Plan.map, Lead.fail])
    exact ⟨n, by omega, by rw [e]; rfl⟩
  | some κ =>
    rw [hk] at q
    cases P <;> simp only [Plan.map, keyRest, Option.elim_some, reduceCtorEq, Plan.echo.injEq] at q
    rename_i P
    obtain ⟨p1, p2⟩ := plain_keyFinish E κ
    obtain ⟨u₃, g₃, rfl⟩ : ∃ u g, P = .show u [] g := by
      revert q p2; cases keyFinish E κ <;> cases P <;> simp [Plan.map, byShows, Circuit.Circ.run]; tauto
    have h₃ := opened_ready (H := H) (E := E) (Ends := Ends) hK o ⟨by have := h₂.long; omega, by omega⟩ (N := .echo (.show u₃ [] g₃)) (l' := true)
      (X := { d with set := Lead.feed (c₂.shown = 1) d.set (u.map (pt 0)), plan := _, locked := true }) { o.calm with } o.caught o.thin.1 o.len rfl rfl rfl
      o.count (by simp [shownOn]) (.inr ⟨e, rfl⟩) (by simp)
    obtain ⟨c₄, x₄, r₄, h₄, l₄, -⟩ := echo_step (dec := dec) (assemble := assemble) hK h₃ (by simp [Lead.send, o.len]; omega) (by simp [shownOn]) (by simp)
    obtain ⟨c₅, x₅, V₅, u₅, n₅, g₅, sh₅, go₅, h₅, low₅, hu₅, hs₅, e₅, l₅, -⟩ := shows_run (assemble := assemble) hK hd _ h₄ lowP q p1
      (by simp [← List.length_pos_iff, p2]) (by simp [shownOn]) (by simp [shownOn, p2]) (by simp [l₄, Lead.send, o.len]; omega)
    have lowS := low₅.2 (u₅.map (pt 0))
    cases hg : g₅ (u₅.map (pt 0)) <;> simp only [hg, Plan.map, reduceCtorEq, Plan.store.injEq] at e₅ lowS
    rename_i rho t s1
    obtain ⟨c₆, x₆, V₆, r₆, h₆, l₆, -⟩ := show_next (assemble := assemble) hK hd h₅ low₅ hu₅ hs₅ (by simp [l₄, Lead.send, o.len] at l₅; omega) hg hs₅
      (.inr (.inr ⟨_, _, _, rfl⟩))
    obtain ⟨ne, fin⟩ := store_step (dec := dec) (assemble := assemble) hK h₆ kind
    replace r : round O H E Ends dec assemble K.me c₂ x₂ = (.next, (Lead.send { d with
      set := Lead.feed (c₂.shown = 1) d.set (u.map (pt 0)), plan := (Plan.echo (.show u₃ [] g₃)).map Prod.snd, locked := true } [6] own .running).2, ys) := r
    obtain ⟨n, ln, e⟩ := (go.trans ((Goes.one r (by simp [Lead.send, o.len])).trans ((Goes.one r₄ l₄).trans (go₅.trans (.one r₆ l₆))))).last rfl ne
    refine ⟨n, by simp [l₄, p2, Lead.send, o.len] at l₅; omega, ?_⟩
    obtain ⟨e1, e2, e3⟩ := e₅
    simp only [show drive O H E Ends dec assemble me n c xs = _ from e, ← e1, ← e2]
    split_ifs at fin ⊢
    · exact ⟨ne, _, rfl, rfl, ⟨fun j => (s1 j).1, fun j => ⟨hK.f ▸ lowS j, by simpa [pt] using congrFun e3 j⟩, fin.1⟩, fin.2⟩
    · exact fin
theorem signs : Signs O H E Ends dec assemble := by
  intro x me link fresh here s κ k P ctx m hO hd kind sh hC hc hm hk ht hP
  obtain ⟨c, xs, st, ⟨li, l₀⟩, hK, fit, step⟩ := start_step (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) hO hC
    (fun i => some ⟨s, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), link i⟩) (fun i j => (P j).eval (i : Fq)) (by simp [sh])
  refine ⟨c, xs, st, li, fun head => ?_⟩
  intro τ M pk rs
  let K : Cast := ⟨x, c.batch, me, link, fresh⟩
  obtain ⟨b1, b2, b3, b4⟩ := hC.valid.2.2.2.2.2.2 kind
  obtain ⟨⟨v, g₀, hM⟩, m1, m2, low⟩ := pair_sign H x (s.rho, E s.rho) s.t (x.atOnce - 1) b1 (K.tapePoly O) P (tapePoly_low hK)
    fun j => hK.f ▸ (hP j).1
  rw [hM] at m1 m2 low
  obtain ⟨c₁, x₁, rd, h₁, l₁, -, -⟩ := step (.sum v g₀) (.inl ⟨_, _, rfl⟩) head (by simp only [Task.program, kind, sh, fit kind]; exact m1) fun i _ => by
    simp only [Task.program, kind, sh, fit kind]; exact m2 i
  have cl : (Plan.sum v g₀).map (pt 0) = Engine.sign x.suite H (s.rho, E s.rho) s.t k.s1 (x.atOnce - 1) x.attempts τ := by
    rw [m2 0, Nat.cast_zero]; congr 1
    · exact funext fun j => (hP j).2
    · exact funext (tapePoly_clear hK)
  rw [rd, or_iff_not_imp_left]
  intro nz
  obtain ⟨s1, s2⟩ := shape_sign H x (s.rho, E s.rho) s.t k.s1 (x.atOnce - 1) ⟨b1, b2⟩ τ
  obtain ⟨c₂, x₂, V₂, u, g, Q, go, h₂, low₂, hu, e, q, l₂, -⟩ := to_lock (dec := dec) (assemble := assemble) hK 20 h₁ low (cl ▸ s1) (cl ▸ s2)
    (cl ▸ nz) (.inl ⟨_, _, rfl⟩) (by omega)
  obtain ⟨a1, a0, a2, a3⟩ := lock_sign (assemble := assemble) hK hd kind h₂ low₂ hu e (by omega) hc hm
  obtain ⟨n, ln, en⟩ := ((Goes.one (K := K) rd (by omega)).trans go).last rfl (by rw [a1]; simp)
  have lowQ : (Q.map Prod.fst).Low K.B.f := by have := low₂.2 (u.map (pt 0)); simp only [e] at this; exact this
  change Q.map (pt 0) = spend _ _ _ _ _ _ _ _ rs at q
  have few : rs.length ≤ x.attempts := (List.length_filterMap_le ..).trans (by simp)
  refine ⟨n, by omega, ?_⟩
  simp only [show drive O H E Ends dec assemble me n c xs = _ from en]
  by_cases ne : rs = []
  · rw [ne, Engine.spend_nil] at q
    have := a2 (by revert q; cases Q <;> simp [Plan.map])
    exact ⟨a1, a0, by simpa [ne] using this, fun h => absurd ne h⟩
  obtain ⟨N, hN⟩ : ∃ N, 2 * x.attempts = N + 1 + 1 := ⟨2 * x.attempts - 2, by omega⟩
  rw [hN, Engine.spend_none _ _ _ _ _ _ _ ne] at q
  cases Q <;> simp only [Plan.map, reduceCtorEq, Plan.ask.injEq] at q
  rename_i kk
  have q' := congrFun q M
  have lowM := lowQ M
  cases hkk : kk M <;> simp only [hkk, Plan.map, reduceCtorEq, Plan.echo.injEq] at q' lowM
  rename_i R
  obtain ⟨y1, y2, y3, V₃, h₃⟩ := a3 kk R rfl hkk
  obtain ⟨u₄, g₄, rfl⟩ := spend_show x s k.s1 M (by omega) N ne q'
  have nn : ((rs.take (x.atOnce - 1 + 1)).map fun r => (x.suite.pub r, M)) ≠ [] := by simpa using ne
  obtain ⟨c₄, x₄, r₄, h₄, l₄, s₄, t₄⟩ := echo_step (dec := dec) (assemble := assemble) hK h₃ (by omega) (by simp only [shownOn, if_neg nn]; decide) (by simp)
  rw [show shownOn _ true 0 = 1 by simp only [shownOn, if_neg nn]; rfl] at h₄
  obtain ⟨n', ln', e'⟩ := sets_run (assemble := assemble) hK hd (by simp [kind]) sh k.s1 M (by omega : x.atOnce - 1 < 8) (N + 1) rs ne (by omega) h₄ lowM q'
    (s₄.trans (enter_fresh h₃.calm.task h₃.lock sh _ nn _)) (by omega)
  obtain ⟨j, lj, hj⟩ := Goes.one r₄ l₄
  refine ⟨a1, a0, by simpa [ne] using y1, fun _ => ⟨n' + j, by omega, ?_⟩⟩
  rw [show drive O H E Ends dec assemble me (n' + j) _ _ = _ from hj n']
  rw [t₄, y2, zero_add] at e'
  cases hf : rs.findSome? (signed H E x.suite s k.s1 M) with
  | none => rw [show List.findSome? _ rs = none from hf] at e'; exact e'
  | some y =>
    rw [show List.findSome? _ rs = some y from hf] at e'
    obtain ⟨r, hr, hy⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨b, -, hb⟩ := List.mem_filterMap.1 hr
    exact ⟨signed_accepts H E x hk ht hb hy, e'⟩
end Gyre.Party
