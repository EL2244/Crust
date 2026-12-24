import MoulinUnaided.Witness.EngineWireRound
import Common.Tools.Law
/-! # Control: a reply with one wrong tag fails C4 -/
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Moulin.Engine Classical Finset

/-- **Control.** Under any streams, the test of an echo fails if the tag of one honest sender is not the true one. -/
def WrongTagFails : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) g (i j : Party G) (d : Digest G) e x (tags : Party G → Γ.Tag) z,
  j ∈ (Echo.senders d.1 e).erase i → j ∉ G.C → tags j ≠ (at_ g (.inl (e, j, i, between j i d, x j))).1 →
  ∀ r ∈ (lawWith (served (F := F) g) (tested i e d x tags) z).support, ¬ r.1

theorem wrongTagFails : WrongTagFails := fun G F Γ g i j d e x tags z hj hc ht => by
  let f (k : Party G) : Prop := (if k ∈ G.C then z.1.read i k (.inl (e, k, i, between k i d, x k)) else
    at_ g (.inl (e, k, i, between k i d, x k))).1 = tags k
  have one (k) : lawWith (served (F := F) g) (prim (.test e k i d (x k) (tags k))) z = .pure (f k, z) := by
    refine (PMF.bind_pure _).trans ?_
    simp only [served, primitives, stream, f]
    split_ifs <;> rfl
  have all : ∀ l : List (Party G), lawWith (served (F := F) g) (l.mapM fun k => prim (.test e k i d (x k) (tags k))) z = .pure (l.map f, z) := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => rw [List.mapM_cons, lawWith_seq, one, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind]; rfl
  intro r hr
  rw [tested, lawWith_map, all, PMF.pure_map] at hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  exact fun h => ht (by simpa only [f, if_neg hc] using (h _ (List.mem_map_of_mem ((mem_sort _).2 hj))).symm)
end MoulinUnaided.EngineWire.Witness
