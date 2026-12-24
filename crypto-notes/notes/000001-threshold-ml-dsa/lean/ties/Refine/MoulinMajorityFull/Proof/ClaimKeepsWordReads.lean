import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordPath
import Refine.MoulinMajorityFull.Proof.RelayWords
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {γ : Type}
variable {k : Kit G} {X : Tables}

theorem gateAct_fn {f : Fun} {d d' : Hosts G} {y : f.Ans} (h : GateAct k X (.inl (.inr (.fn f))) d y d') :
    y = X.call f ∧ d' = d := by
  obtain ⟨v, u, hv, e, -⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨hv, rfl⟩
theorem wpD_real_fn (f : Fun) {d : Hosts G} {P : f.Ans → Hosts G → Prop} :
    WpD k X (real (.fn f)) d P ↔ P (X.call f) d := by
  constructor
  · intro u; exact u _ _ ⟨X.call f, d, ⟨X.call f, (), rfl, rfl, rfl⟩, rfl, rfl⟩
  · rintro u r d' ⟨y, d₁, m, e1, e2⟩
    obtain ⟨rfl, rfl⟩ := gateAct_fn m
    cases e1; cases e2; exact u
theorem wpD_hashing (s : String) (parts : List Bytes) {d : Hosts G} {P : Bytes → Hosts G → Prop} :
    WpD k X (hashing (G := G) s parts) d P ↔ P (List.ofFn (X.call (.hash (encode (label s :: parts))))) d := by
  unfold hashing; rw [wpD_map, wpD_real_fn]
theorem wpD_approvalRead (nm m : Bytes) {d : Hosts G} {P : Unit → Hosts G → Prop} :
    WpD k X (approvalRead (G := G) nm m) d P ↔ P () d := by
  unfold approvalRead; rw [wpD_map, wpD_hashing]
theorem wpD_mapM_keep {α : Type} (f : α → Dn G γ) (hf : ∀ a d (P : γ → Hosts G → Prop), (∀ r, P r d) → WpD k X (f a) d P) :
    ∀ (l : List α) d (P : List γ → Hosts G → Prop), (∀ r, P r d) → WpD k X (l.mapM f) d P := by
  intro l
  induction l with
  | nil => intro d P u; rw [List.mapM_nil, wpD_pure]; exact u _
  | cons a l ih =>
    intro d P u
    rw [List.mapM_cons, wpD_bind]
    refine hf a d _ fun r => ?_
    rw [wpD_bind]
    exact ih d _ fun rs => by rw [wpD_pure]; exact u _
theorem wpD_withdrawReads (p : Proc G) (m : Bytes) {d : Hosts G} {P : Unit → Hosts G → Prop} (u : P () d) :
    WpD k X (p.withdrawReads m) d P := by
  unfold Proc.withdrawReads; rw [wpD_map]
  exact wpD_mapM_keep _ (fun n d P v => by rw [wpD_approvalRead]; exact v ()) _ d _ fun _ => u
end Refine.MoulinMajorityFull
