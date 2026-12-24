import Sylvanite.Proof.Math.Uc.RefuseT11Books
/-! From the audited world to the forger's program against simulated clients. -/
open ENNReal
namespace Sylvanite.Final.Uc.T11
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A} {α β : Type}
set_option linter.unusedSectionVars false
variable {free : Q → Prop} (hs : Static U bytes free) (hl : Laws U bytes H) {lim : ℕ∞} {n m : ℕ}
include hs hl

theorem ok_step (q) {b : Books F} {g : Ghost C F} (h : b.dead ∨ Inv H b g) :
    Ok U bytes H g (bookStep (free := free) P bytes lim n m q b) fun o g' => o.2.dead ∨ Inv H o.2 g' := by
  have : ¬ b.over → Inv H b g := fun c => h.resolve_left fun e => c (by simp [Books.over, e])
  rcases q with (e | q) | q
  · exact e.elim
  · unfold bookStep; dsimp only; split
    exacts [.pure h, by
      simpa only [id_map'] using (ok_hash hs hl q (this ‹_›)).map (k := fun x => x)
        fun _ _ e => .inr ((this ‹_›).congr e.1 e.2)]
  · unfold bookStep; dsimp only; split
    exacts [.pure h, ok_call hs hl _ _ _ q (this ‹_›)]

theorem ok_sim (Z : Env (Rom Q A) free Leak α) {b : Books F} {g : Ghost C F} (h : b.dead ∨ Inv H b g) :
    Ok U bytes H g (Z.sim (bookStep P bytes lim n m) b) fun _ _ => True := by
  induction Z generalizing b g with
  | pure a => exact .pure trivial
  | query q k ih => exact (ok_step hs hl q h).bind fun o _ e => ih o.1 e
  | sample p k ih => exact fun tb t r => Agree.bind_same fun c _ => ih c h tb t r

omit hs in
theorem audit_bad {g : Ghost C F} {o}
    (ho : May H (audit P g) o) (h1 : ¬ o.1) (h2 : ¬ o.2) :
    ¬ Bad P H g ∧ ∀ p ∈ g.nonces, ¬ Gives H (symbolAt P g.servers p) none := by
  classical
  choose s hsy using symbolAt_gives hl g.servers
  have a := gives_mapM (H := H) (l := g.tested) (c := fun e => do
      let some (ref, c) ← symbolAt P g.servers e.1 | pure false
      let a ← Comp.ask (P.last (ref, e.1.2.1, e.1.2.2, e.2 c))
      let a' ← Comp.ask (P.last (ref, e.1.2.1, e.1.2.2, c))
      pure (decide (e.2 c ≠ c ∧ (P.split a).1 = (P.split a').1)))
    (v := fun e => (s e.1).any fun x => decide (e.2 x.2 ≠ x.2 ∧
      (P.split (H (P.last (x.1, e.1.2.1, e.1.2.2, e.2 x.2)))).1 =
        (P.split (H (P.last (x.1, e.1.2.1, e.1.2.2, x.2)))).1)) fun e _ => by
      rw [Gives, eval_bind, hsy, PMF.pure_bind]
      rcases s e.1 with _ | ⟨r, c⟩ <;> rfl
  have b := gives_mapM (H := H) (l := g.nonces) (c := fun p => Option.isNone <$> symbolAt P g.servers p)
    (v := fun p => (s p).isNone) fun p _ => by rw [Gives, eval_map, hsy, PMF.pure_map]
  obtain ⟨x, hx, ho⟩ := may_bind.1 ho
  obtain ⟨y, hy, ho⟩ := may_bind.1 ho
  cases may_pure.1 ho
  cases Gives.eq a hx
  cases Gives.eq b hy
  have z : ∀ p ∈ g.nonces, ¬ Gives H (symbolAt P g.servers p) none := fun p hp c => h2 (by
    simpa using ⟨p.1, p.2.1, p.2.2, hp, (Gives.eq (hsy p) (Gives.may c)).symm⟩)
  refine ⟨?_, z⟩
  rintro (⟨e, he, r, c, x, y⟩ | ⟨p, hp, -, c⟩)
  · refine h1 (List.any_eq_true.2 ⟨true, List.mem_map.2 ⟨e, he, ?_⟩, rfl⟩)
    rw [← Gives.eq (hsy _) (Gives.may x)]
    exact decide_eq_true y
  · exact z p hp c

omit hs hl in
theorem Rel.nonce_key {s t} (r : Rel U H s t) : ∀ p ∈ s.1.nonces, (s.1.servers.keys[p.1]?.join).isSome := by
  intro p hp
  obtain ⟨e, he, hp⟩ := List.mem_flatMap.1 (r.nonces.subset hp)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.reduceOption_mem_iff.1 he)
  have sr := r.sr j
  rw [hj] at sr
  rcases hg : s.1.sessions[j]?.join with _ | e' <;> rcases hc : t.2.2.sessions[j]?.join with _ | c <;>
    rw [hg, hc] at sr <;> try exact sr.elim
  obtain ⟨-, -, -, -, -, -, -, sk, a, k⟩ := sr
  simp [k.key]

theorem pointwise (Z : Env (Rom Q A) free Leak α) :
    Lift (fun x y => x.1.1.short.isSome ∧ ¬ Touch x.1.1 x.1.2.nonces ∧ ¬ x.2.1 ∧ ¬ x.2.2 → Wins y) 0
      ((do let o ← inside U bytes lim n m Z; (o, ·) <$> audit P o.2).eval H)
      ((Model.plain (Prod.fst <$> serve (both S.servers (scl C)) (judged U bytes lim n m Z) ({}, {}))).eval H) := by
  have r0 : Rel U H (({} : Ghost C F), []) ({}, {}, {}) :=
    ⟨rfl, ⟨nofun, nofun⟩, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, .refl _⟩
  have i0 : Inv H ({} : Books F) ({} : Ghost C F) := ⟨rfl, nofun, rfl, nofun, rfl, rfl, rfl, nofun⟩
  have key := (ok_sim hs hl (lim := lim) (n := n) (m := m) Z (.inr i0)).map (k := Prod.snd)
    (q := fun _ _ => True) (fun _ _ _ => trivial) _ _ r0
  have e : ∀ {γ} (c : DProg Q A Leak γ) s, (Model.plain (Prod.fst <$> serve (both S.servers (scl C)) c s)).eval H =
      (c.run (dq C H) s).map Prod.fst := fun c s => (congrArg (Comp.eval H) (subst_map ..)).trans
    ((eval_map ..).trans (congrArg _ (eval_serve c s)))
  rw [e, eval_bind, inside, eval_map, eval_inside, g2, run_sim, judged, run_bind, red, wrap_eq, run_sim,
    PMF.map_comp, PMF.bind_map, PMF.bind_map, PMF.map_bind]
  refine (Lift.bind key ?_).mono (fun _ _ x => x) (add_zero _).le
  rintro ⟨b, g, tb⟩ hg ⟨b', d, sv, cl⟩ - e
  refine Lift.of_forall fun x hx y hy ⟨w1, w2, w3, w4⟩ => ?_
  obtain ⟨o, ho, rfl⟩ := may_map.1 hx
  rcases e with e | ⟨rfl, r, -⟩
  · exact absurd e (audit_bad hl ho w3 w4).1
  have k := r.nonce_key
  obtain ⟨-, z⟩ := audit_bad (g := g) hl ho w3 w4
  obtain rfl : sv = g.servers := r.servers
  have v := run_mapM (h := dq C H) (s := (g.servers, cl)) (l := d.nonces)
    (c := fun p => (fun r => r.2.isSome) <$> (srv (.value p.1 p.2.1 p.2.2) : DProg Q A Leak _))
    (v := fun _ => true) fun p hp => by
      have hp := r.nonces.symm.subset hp
      obtain ⟨sk, e : g.servers.keys[p.1]?.join = _⟩ := Option.isSome_iff_exists.1 (k p hp)
      have s := sym_gives hl (P.key sk.1) (S.ref sk.1) p.2.1 p.2.2
      obtain ⟨-, l, c⟩ := eval_check hs hl [] e s
      rw [run_map]; erw [dq_srv, c]
      simp only [PMF.pure_map]
      cases hc : sym hl (P.key sk.1) (S.ref sk.1) p.2.1 p.2.2
      · exact absurd (by rw [Gives, symbolAt_eq e, eval_map, s, hc, PMF.pure_map]; rfl) (z p hp)
      · rfl
  simp only [Function.comp, run_map] at hy
  erw [v] at hy
  simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hy
  subst hy
  exact ⟨w1, fun c => w2 (c.imp (fun a b => a (r.nonces.nodup_iff.1 b))
    fun ⟨p, a, b⟩ => ⟨p, r.nonces.symm.subset a, b⟩), by simp⟩

end Sylvanite.Final.Uc.T11

namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {cKey cLoad cBlind cEval cFin cVal cExt : ℕ} {lim : ℕ∞} {α : Type}
  {Z : Env (Rom Q A) free Leak α} {n m : ℕ}

theorem audited_against (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt) :
    Pr (audited U bytes lim n m Z) (fun x =>
      x.1.1.short.isSome ∧ ¬ Touch x.1.1 x.1.2.nonces ∧ ¬ x.2.1 ∧ ¬ x.2.2) ≤
      Pr (against U bytes lim n m Z ((S.simulated C false).clients ⊤)) Wins := by
  refine (Lift.pr_le (rom_lift (ε := 0) fun H => ?_) fun _ _ e => e).trans (add_zero _).le
  rw [plain_hon]; exact T11.pointwise h.static (h.laws H) Z

end Sylvanite.Final.Uc
