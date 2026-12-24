import Sylvanite.Spec.Math.Uc.Defs
/-!
The binding game of keys: `keyCall` and `keyStep` answer the adversary's queries, `bindAdv` is the chance of
`Keys.Bad`, and `BindCore` bounds it.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak : Type}
variable [DecidableEq Q] [Field F] [DecidableEq F] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F)

variable {P} (U : Aux P)
noncomputable def keyCall : ∀ q : KQ, Keys P × P.L → Comp Q (fun _ => A) (q.Ans P × (Keys P × P.L))
  | .srv (.key src), (s, L) => do
    let ((r, sv), L) ← P.logged (S.servers (.key src) s.servers) L
    let ck ← r.2.elim (pure none) fun k => Prod.snd <$> S.validate k.1 (some k.2)
    pure (r, { s with
      servers := sv, cks := ck.toList ++ s.cks
      stale := s.stale ∨ ∃ k ∈ r.2, k.2 ∈ s.seen.map Prod.fst ∨ findRef S s.servers.keys k.2 ≠ none }, L)
  | .srv q, (s, L) => (fun o => (o.1.1, { s with servers := o.1.2 }, o.2)) <$>
      P.logged (S.servers q s.servers) L
  | .load l, (s, L) => do
    let ((r, cl), L) ← P.logged (S.clients ⊤ (.load l) s.clients) L
    let ck := cl.keys.getLast?.join
    pure ((r, ck), { s with
      clients := cl, cks := ck.toList ++ s.cks
      seen := ck.toList.map (fun k => (S.cref k, some (U.keyOf k))) ++ s.seen }, L)
  | .probe ref, (s, L) => (fun o => (o.1, { s with seen := (ref, o.1.2) :: s.seen }, o.2)) <$>
      P.keyFor s.servers.keys ref L
  | .keys, s => pure (s.1.servers.keys, s)

variable [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]

/-- The adversary's hash queries are logged too. -/
noncomputable def keyStep : ∀ q : ((Rom Q A).E ⊕ Q) ⊕ KQ, Keys P × P.L →
    Comp Q (fun _ => A) (SumR (SumR (Rom Q A).RE fun _ => A) (KQ.Ans P) q × (Keys P × P.L))
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => (fun o => (o.1, s.1, o.2)) <$> P.logged (Comp.ask q) s.2
  | .inr q, s => keyCall U q s

noncomputable def bindAdv {α} (Z : (Rom Q A).Adv KQ (KQ.Ans P) α) : ℝ≥0∞ :=
  Pr ((Rom Q A).run (hon (Z.sim (keyStep U) ({}, [])))) fun o => o.2.1.Bad

/-- The bound in the numbers of hash queries, keys, upkeep, evaluations, loads and probes, for adversaries that make no
value, check, session or finish calls. -/
def BindCore (ε : (qH u qU qE qL qP : ℕ) → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (Z : (Rom Q A).Adv KQ (KQ.Ans P) α) qH u qU qE qL qP, Hashes Z qH → Calls Z KQ.wKey u →
    Calls Z KQ.wUpkeep qU → Calls Z KQ.wEval qE → Calls Z KQ.wOther 0 → Calls Z KQ.wLoad qL →
    Calls Z KQ.wProbe qP → bindAdv U Z ≤ ε qH u qU qE qL qP

end Sylvanite.Final.Uc
