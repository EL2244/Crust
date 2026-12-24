import LedgerRules.ClosedQuorumExample
import LedgerRules.FewUnitsBytes
/-! theftQuad and nonmalQ on the payment story under opsQuad (the mined payment and its second version), in the kernel. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List Fam
set_option maxRecDepth 100000
section
variable (o : Ops W4) {Hs : Hist} (F : Fam o P0 Hs) (s : Acc)
def NsF : List (Note W4) := s.Lg.flatMap (·.1.q.acts false)
abbrev DF := hdC o s.y.1.toHd ++ hdC o s.v.1.toHd ++ (NsF s).flatMap (noteC o) ++ (BQ o F s ++ (hon o s).calls 2 F (JQ s)) ++ (UQ s).flatMap (cl1 2 F)
def PreF : Prop := s.y.1.m o P0 = s.v.1.m o P0 ∧ s.v.1.x.toNat < JQ s ∧ (∃ n ∈ NsF s, n.cm o ∈ s.y.1.pairs.map (·.1)) ∧ clean o o.H tbAcc (DF o F s) = true
instance : Decidable (PreF o F s) := by unfold PreF; infer_instance
variable {o F s}
theorem Fit.b0 {y} (h : Fit o F s y) : BodyOk o (F.at' 6) Hs (asQ o F s) 6 y := { h.body with }
theorem Fit.backed {y} (h : Fit o F s y) : ∀ f ∈ y.1.facts o (F.at' 6) y.2.2, Backed F (UQ s) 6 f := fun f m => by
  obtain ⟨z, p, rfl⟩ := mem_map.1 (h.2.2 f m); obtain ⟨⟨_, _⟩, q, rfl⟩ := mem_map.1 p
  obtain ⟨u, e⟩ := mem_filter.1 q; cases beq_iff_eq.1 e
  exact ⟨.inr _, _, mem_map_of_mem u, .head _, .inl rfl⟩
theorem backed2 (h : PreQ o F s) : ∀ p ∈ [(6, s.y), (6, s.v)], ∀ f ∈ p.2.1.facts o (F.at' p.1) p.2.2.2, Backed F (UQ s) p.1 f :=
  forall_mem_cons.2 ⟨h.1.2.2.1.backed, forall_mem_singleton.2 h.1.2.2.2.1.backed⟩
end
theorem preF : (accQ oQ FOneLane).any (PreF oQ FOneLane ·) = true :=
  have g : ∀ H e, (accQ _ (FH H e)).any (PreF _ (FH H e) ·) = true → (accQ oQ FOneLane).any (PreF oQ FOneLane ·) = true := fun _ e => by subst e; exact id
  g _ tb_ok (by decide +kernel)
/-- the list of nonmalQ is clean (it holds the list of theftQuad), and both apply -/
theorem few_ex : ∃ s, accQ oQ FOneLane = some s ∧ ∃ (h : PreQ oQ FOneLane s) (r : ResQ oQ FOneLane s) (p : PreF oQ FOneLane s), NC oQ.H (zero oQ) (DF oQ FOneLane s) ∧
    (∃ g mg e, type_of% (theftQuad (J := JQ s) (g := g) okQuad r.pre.1 r.pre.2.1 r.pre.2.2.1 h.1.2.2.1.b0 (.head _) mg e fun _ => h.1.2.2.1.backed)) ∧
    type_of% (nonmalQ (Ns := NsF s) okQuad r.pre.1 r.pre.2.1 r.pre.2.2.1 h.1.2.2.1.b0 h.1.2.2.2.1.b0 p.1 p.2.1 fun _ => backed2 h) :=
  let ⟨s, e, h, r, _⟩ := acct_Q.1
  have p : PreF oQ FOneLane s := by have := preF; rw [e] at this; exact of_decide_eq_true this
  let ⟨g, mg, q⟩ := h.2.1.2.2.2.2.2.1
  ⟨s, e, h, r, p, clean_nc p.2.2.2, ⟨g, mg, q, theftQuad okQuad r.pre.1 r.pre.2.1 r.pre.2.2.1 h.1.2.2.1.b0 (.head _) mg q fun _ => h.1.2.2.1.backed⟩,
    nonmalQ okQuad r.pre.1 r.pre.2.1 r.pre.2.2.1 h.1.2.2.1.b0 h.1.2.2.2.1.b0 p.1 p.2.1 fun _ => backed2 h⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.few_ex
