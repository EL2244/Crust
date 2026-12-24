import CellSpec.HonestTransaction
import LedgerRules.PerCellCircuitRun
/-! A run with one circuit per cell. The transaction is that of `Cell.Honest`: a 2-of-n account spends 1,000 in two cells, and the quorum
crosses the link. Cell i has circuit id i, and its verifier accepts the signature of key i and the filler, and nothing else. -/
namespace Cell.PerCellCircuits
open TowerField Leaf Honest
variable (P : Par) (q : Plan)
/-- the parameters of circuit j -/
def withId (j : Nat) : Par := { P with id := j }
/-- the verifier of cell i -/
def only (i : Nat) (a m : Dg) (σ : Nat → K) : Prop := let k := if i = 0 then q.k0 else q.k1
  (a, m, σ) = (k.ak, msg P q, k.sig) ∨ (a, m, σ) = (q.fill.ak, q.fillMsg, q.fill.sig)
variable {P q} {j : Nat}
theorem H_id : H (withId P j) = H P := by funext s m; unfold H kd; rfl
theorem hank_id : ∀ s n, hank (withId P j) n s = hank P n s
  | [], _ => rfl
  | _ :: s, n => by simp only [hank, hank_id s]; rfl
theorem Com_id : Com (withId P j) = Com P := by funext d m s; simp only [Com, H_id, hank_id]
theorem link_id : link (withId P j) = link P := by funext a b; simp only [link, H_id, Com_id]
theorem cmOf_id : cmOf (withId P j) = cmOf P := by funext a b c d e; simp only [cmOf, H_id, Com_id]
theorem pol_id (A : Act) : A.pol (withId P j) = A.pol P := by simp only [Act.pol, H_id]; rfl
theorem lam_id (A : Act) : A.lam (withId P j) = A.lam P := by simp only [Act.lam, Act.pk, Act.ow, pol_id, cmOf_id, H_id, Com_id]
theorem nf_id (A : Act) : A.nf (withId P j) = A.nf P := by simp only [Act.nf, Act.k, lam_id, Com_id]
theorem node_id (l p) : ∀ n, node (withId P j) l p n = node P l p n
  | 0 => rfl
  | n+1 => by simp only [node, H_id, node_id l p n]
theorem knode_id (A : Act) : ∀ n, A.knode (withId P j) n = A.knode P n
  | 0 => by simp only [Act.knode, H_id]
  | n+1 => by simp only [Act.knode, H_id, knode_id A n]
/-- A step does not depend on the circuit id, and needs the verifier on its own signature only. -/
theorem step_id {V V' x a nf cm A s s'} (h : Step P V x a nf cm A s s') (v : V' A.ak A.msg A.sig) : Step (withId P j) V' x a nf cm A s s' :=
  ⟨nf_id A ▸ h.S1, by rw [Member, lam_id, node_id]; exact h.S2, cmOf_id ▸ h.O, h.A1, pol_id A ▸ h.A2,
    ⟨v, by rw [H_id, knode_id]; exact h.A3.2⟩, pol_id A ▸ h.A4, h.B⟩
theorem rel_id : ∀ i < 2, Rel (withId P i) (only P q i) (x P q i) (u P q i)
  | 0, h => let r := rel (P := P) (q := q) signed_exact 0 h
    ⟨r.shape, link_id ▸ r.start, step_id r.act0 (.inl rfl), step_id r.act1 (.inr rfl), link_id ▸ r.fin⟩
  | 1, h => let r := rel (P := P) (q := q) signed_exact 1 h
    ⟨r.shape, link_id ▸ r.start, step_id r.act0 (.inl rfl), step_id r.act1 (.inr rfl), link_id ▸ r.fin⟩
/-- The hypotheses of `cells_run` hold with two circuits, and its collision case does not occur. -/
theorem two_circuits (P : Par) (q : Plan) : ∃ nf cm, Run (fun a => withId P (a / 2)) (fun a => only P q (a / 2)) 4 (x P q 0) nf cm
    (actOf (u P q)) (stOf (u P q)) := by
  have e : ∀ {α} (f : Nat → α), (fun a => f (a / 2)) = two f f := fun f => by funext a; simp only [two, ite_self]
  rw [e (withId P), e (only P q)]
  refine ⟨_, _, (cells_run P (fun _ => link_id) 2 (by omega) (x P q) (u P q)
    (fun i hi => ⟨rel2_self.2 (rel_id i hi), ?_, rfl, rfl, rfl, rfl, rfl⟩) fun i hi => ?_).resolve_right ?_⟩
  · interval_cases i <;> rfl
  · obtain rfl : i = 0 := by omega
    simp [x]
  · rintro ⟨i, hi, c⟩; obtain rfl : i = 0 := by omega
    simp [Col, u] at c
end Cell.PerCellCircuits
#print axioms Cell.PerCellCircuits.two_circuits
