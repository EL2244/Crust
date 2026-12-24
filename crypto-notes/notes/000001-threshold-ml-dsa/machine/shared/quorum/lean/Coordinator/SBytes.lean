import Coordinator.SDef
import CoordinatorProg.Serve
/-! The claims of the coordinator are bytes. -/
namespace Threshold.Moulin.Out.S
open Hon Lang
theorem slab_bytes {a : Vec} {y n c e : Nat} {t : Bytes} (b : Bnd a 256) (p : RPf.Pad a y n t) (h : c + e ≤ n) : IsBytes (slab t c e) := fun z m => by
  obtain ⟨v, q, rfl⟩ := List.mem_map.1 m
  have := List.mem_range.1 q
  exact p (c + v) (by omega) ▸ b _
theorem bytewise : Bytewise fun o x z => RPf.Keep o x z.1.toArray z.2.toArray := fun o s D z W i u k => by
  have H := W.fix.hd
  unfold claim
  dsimp only
  split
  · exact ib_nil
  next g =>
  obtain ⟨g1, g2, g3, -⟩ := Classical.not_not.1 g
  obtain ⟨i, hi, rfl⟩ := H.pos g1
  obtain ⟨u, hu, rfl⟩ := H.pos (List.mem_filter.1 g2).1
  have ne := (H.peer hu hi).1.1 g2
  have tg : ∀ n, n < 2 → IsBytes (etag s D n (s.at u) (s.at i)) := fun n hn =>
    slab_bytes (W.partySlots.2.2 u hu).bnd ((W.partySlots.2.2 u hu).data.tags n hn) (by rw [H.slot hi hu ne.symm]; split <;> omega)
  have ec : ∀ th nm v, IsBytes (encTn nm) → IsBytes (encTy (.echo th nm v)) := fun _ _ _ h =>
    ib_cons (by decide) (ib_app (ib_app (ib_bytesOf _) h) (ib_encV _))
  split
  · exact ib_app (ib_cons (by decide) (ib_app (ib_bytesOf _) (ib_cons (by decide) ib_nil))) (octs_take _ _).2
  split
  · exact ib_app (ec _ _ _ (ib_cons (by decide) ib_nil)) (tg 0 (by decide))
  split
  · refine ib_app (ec _ _ _ (ib_cons (by decide) (ib_cons (Nat.lt_of_le_of_lt W.pc.2.2.1 (by decide)) (ib_flat fun a _ y m => ?_)))) (tg 1 (by decide))
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    omega
  · exact ib_app (ib_app (ib_cons (by decide) (ib_app (ib_app (ib_bytesOf _) (ib_cons (Nat.lt_trans H.codes.2.2 (by decide)) (ib_cons (by omega) ib_nil)))
      (ib_encP _))) (ib_encP _)) (slab_bytes (W.partySlots.2.2 i hi).bnd ((W.partySlots.2.2 i hi).data.tick _ (by omega) u hu) (Nat.le_refl _))
end Threshold.Moulin.Out.S
