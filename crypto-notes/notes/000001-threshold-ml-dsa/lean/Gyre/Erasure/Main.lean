import Gyre.Erasure.Proof.Ideal
/-! # Erasure never loses the key: the theorems -/
namespace Gyre.Erasure.Main
open Gyre.Party

theorem keeps : Keeps := fun _ _ _ _ r p => let ⟨_, q⟩ := p.shared; Fine.safe ⟨r, p, q⟩
theorem stays : Stays := fun _ _ _ _ r p _ _ t =>
  let ⟨_, q⟩ := p.shared; let ⟨c, P, k, e, s, g⟩ := Fine.node ⟨r, p, q⟩ t; ⟨c, P, ⟨k.sized, k.asked⟩, e, s, g⟩
theorem enough : Enough := fun _ _ c v fit => by
  have := few v fit (l := c.all) List.nodup_range' fun _ q => q
  rw [show c.all.length = c.keys.length from List.length_range' ..] at this
  obtain ⟨a, b, c, -⟩ := v
  omega
theorem joins : Joins := fun _ _ _ _ _ s x _ ⟨a, b, w, c, p, k, l, _⟩ v e o w' => by
  subst e
  rw [join, if_pos ⟨v, p, k, l, by rw [o]; exact ⟨s, rfl, by rw [← a, ← b], c, rfl, w.trans w'.symm⟩⟩]; rfl
theorem joined : Joined := fun _ _ x _ _ s _ h k => by
  unfold join at h
  split_ifs at h with c
  swap
  · cases h
  obtain ⟨v, p, own, -, c⟩ := c
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (v.2.2.2.1.2 (by simp [k]))
  rw [e] at c
  obtain ⟨_, ⟨⟩, rfl, c, rfl, w⟩ := c
  exact ⟨v, p, own, e, c, w⟩
theorem gives : Gives := fun _ x _ _ s _ _ t l i => by simp only [Member.give, digests, parcels, given, t, l, i, Option.elim_some, List.append_assoc]
theorem lasts : Lasts := Erasure.lasts
end Gyre.Erasure.Main
