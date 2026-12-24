import MoulinMajority.Proof.RealXRead
import MoulinMajority.Proof.TopCallsProfiles
import MoulinMajority.Proof.TopJoinRows
open Common.Hop Shared.Games.Lifted MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
open Common.Hop (Tools Lasts tools lasts)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def ReducerSteps : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → ∃ Inv : (reducer k Win).σ → Prop,
  (reducer k Win).Steps isOra (Sum.elim Move.isOra fun _ => true) Inv (2 ^ 40) ∧
  (reducer k Win).Steps isOra (onBelow fun y => !Move.isOra y) Inv (2 ^ 30)

theorem leads_reducer (steps : ReducerSteps) {k : Kit G} (hk : k.Ok) :
    ShapedAbove (reducer k Win) isOra Move.isOra (fun s => storeData s.2.2) (fun _ => True) (fun n => 2 * max n 1) (2 ^ 40) (2 ^ 30) 4
      False := by
  obtain ⟨ans, r⟩ := reads_reducer k
  obtain ⟨Inv, s1, s2⟩ := steps G k hk
  exact ⟨ans, Inv, r, s1, s2, fun _ _ => trivial, fun h => h.elim⟩

theorem made_drop {I Q α' I' Q' α'' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α' I' R' α''} {o o'}
    {data : L.σ → T} {fits c w j j'} (h : Shaped L o o' data fits c w j True) : Shaped L o o' data fits c w j' False := by
  obtain ⟨ans, Inv, r, s, f, _⟩ := h
  exact ⟨ans, Inv, r, s, f, fun h => h.elim⟩

theorem run_leaves {I Q β I' Q' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R β I' R' β) (P : β → Prop)
    (hl : ∀ a s, P a → Leaves P (L.last a s)) (A : I → Prog Q R β) (hA : ∀ y, Leaves P (A y)) (i : I') : Leaves P (L.run A i) := by
  unfold Layer.run aside
  refine leaves_bind' (leaves_serve_fst _ _ _ ?_) fun r hr => hr
  refine leaves_any' _ fun y => leaves_bind' (leaves_serve_fst _ (A y.1) y.2 (hA y.1)) fun r hr => ?_
  exact hl r.1 r.2 hr

theorem reduced_silent (A : ByteAdversary G Win) (hA : ∀ i, Leaves (fun o => ¬ o matches Win.forged ..) (A i)) {k : Kit G} (i : Unit) :
    Leaves (fun o => ¬ o matches Win.forged ..) (reduced (k := k) A i) :=
  run_leaves (reducer k Win) _ (fun _ _ h => h) A hA i

theorem rows_key (steps : ReducerSteps) (G : Setup) (k : Kit G) (κ) (hk : k.Ok) : let C := G.caps
    Solver ((reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp
      (toMLWE C))))) isOra (fun _ => false)
      (fun A => (toMLWE C).run ((keyFree C).run ((oneKey C κ).run ((simulator G).run (reduced (k := k) A)))))
      (fun s => (storeData s.1.2.2, (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
      (Chain.Written C ·.2.2.2.2) 4 (2 ^ 41 + (2 ^ 30 + 1) * 4522) False := by
  intro C
  have inner : Shaped ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))
      Move.isOra (fun _ => false) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written C ·.2.2.2)
      (fun _ => 2) _ 4 False := made_drop (Chain.widen (c' := fun _ => 2) ((Shaped.comp'' tools lasts (j := 2) (by omega) (leads_sim profiles G 2 True)
      (.comp'' tools lasts (by omega) (leads_one True _ κ) (.comp'' tools lasts (by omega)
        (leads_core le_rfl True _) (made_key le_rfl True lasts _)))).mono
        (le_of_eq rfl) fun _ d => d.2.2.2) fun _ => by simp)
  refine ((Shaped.comp'' tools lasts (by omega) (leads_reducer steps hk) inner).mono (w' := 2 ^ 41 + (2 ^ 30 + 1) * 4522) (le_of_eq (by norm_num)) fun _ d => d.2).solver'''
    tools lasts (fun A => ?_) rfl (fun h => h.elim) fun h => h.elim
  simp only [reduced, reducer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]

theorem rows_sis (steps : ReducerSteps) (G : Setup) (k : Kit G) (κ) (hk : k.Ok) : let C := G.caps
    Solver ((reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp
      (toSelfTarget C))))) isOra (fun _ => true)
      (fun A => (toSelfTarget C).run ((keyFree C).run ((oneKey C κ).run ((simulator G).run (reduced (k := k) A)))))
      (fun s => (storeData s.1.2.2, (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
      (Chain.Written C ·.2.2.2.2) 4 (2 ^ 41 + (2 ^ 30 + 1) * 4522) False := by
  intro C
  have inner : Shaped ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))
      Move.isOra (fun _ => true) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written C ·.2.2.2)
      (max · 2) _ 4 False := made_drop (Chain.widen (c' := (max · 2)) ((Shaped.comp'' tools lasts (j := 2) (by omega)
      (leads_sim profiles G 2 True) (.comp'' tools lasts (by omega) (leads_one True _ κ) (.comp'' tools lasts (by omega)
        (leads_core le_rfl True _) (made_sis le_rfl True lasts _)))).mono
        (le_of_eq rfl) fun _ d => d.2.2.2) fun _ => by simp only [id]; omega)
  refine ((Shaped.comp'' tools lasts (by omega) (leads_reducer steps hk) inner).mono (w' := 2 ^ 41 + (2 ^ 30 + 1) * 4522)
    (le_of_eq (by norm_num)) fun _ d => d.2).solver''' tools lasts (fun A => ?_) rfl (fun h => h.elim) fun h => h.elim
  simp only [reduced, reducer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]

theorem rows_silent (G : Setup) (k : Kit G) (κ : ℕ) (A : ByteAdversary G Win) (hA : ∀ i, Leaves (fun o => ¬ o matches Win.forged ..) (A i)) :
    Shared.Gauss.selfTarget ((toSelfTarget G.caps).run ((keyFree G.caps).run ((oneKey G.caps κ).run
      ((simulator G).run (reduced (k := k) A))))) = 0 :=
  reduction.2.2.1 G.caps κ _ (sim_silent _ (reduced_silent A hA))
end MoulinMajority.ByteMove
