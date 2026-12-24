import Aggregate.RandomSet.Main
import Aggregate.RingForm.Proof.Layers
import Aggregate.RingForm.Statement.Sets
/-! The ring form with a random set of planted addresses. -/
noncomputable section
namespace Aggregate.RingForm
open Classical Finset Aggregate.Iop Aggregate.Iop.KeyLists Aggregate.Form Aggregate.Lazy Digest.Family

theorem streams_local {p : Params} (S : Streams.Source (KeyMatrix p)) (Place : Type) [Fintype Place] :
    RandomSet.Local (Streams.digest S Place) := by
  refine ⟨⟨fun _ => Streams.addTo S (Matrix.fromRows 0 (p.Λ • 1)), fun α (T : Place → S.X) => ⟨?_, fun β e => ?_⟩⟩,
    fun (T T' : Place → S.X) s h (d : Value p) => ?_⟩
  · exact congrArg (fun σ : Equiv.Perm S.X => σ (T α)) (if_pos rfl)
  · exact congrArg (fun σ : Equiv.Perm S.X => σ (T β)) (if_neg e)
  · have hm : ∀ β ∈ s, Streams.matrices S T β = Streams.matrices S T' β := fun β hβ =>
      congrArg (fun x => (S.read x).getD 0) (h β hβ)
    refine ⟨fun (X : Place → Digits p) ⟨h0, h1, h2⟩ => ⟨fun β hβ => h β hβ ▸ h0 β hβ, h1, ?_⟩,
      fun K => congrArg (decode p K · d) (sum_congr rfl hm)⟩
    rw [← sum_congr rfl fun β hβ => congrArg (fun G : KeyMatrix p => G * red p (X β)) (hm β hβ)]
    exact h2

theorem covers : Covers := by
  refine ⟨fun _ S Place _ => streams_local S Place, fun F b S => ⟨fun _ _ => rfl, fun h ⟨o, w, e⟩ ⟨⟨_, htaken⟩, hrel, hmem⟩ => ?_⟩⟩
  dsimp only at htaken hrel hmem
  have hl := htaken.1
  have hfit : S.fits h.salt (keys o.list) o.salt := by_contra fun a =>
    empty_fails _ _ w (by have := hrel; simp only [form, if_neg a] at this; exact this)
  have hr : Outer.Relation F (o.claim F h.table) w := by
    have := hrel; simp only [form, if_pos hfit] at this; exact this
  obtain ⟨⟨j, m⟩, hp, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨hs, -, hj, -, h4⟩ := leaf_spec _ h.table o hl hr hp
  refine ⟨mem_image.2 ⟨j, hj, rfl⟩, card_image_le.trans (card_image_le.trans (h4.2.2.2.trans ?_))⟩
  rw [hs, Entries.classOf]
  split_ifs <;> decide

theorem setOnDemand : SetOnDemand := by
  intro F₀ sol hs b U n coin B hn h0 h1 P loss
  have c := Streams.carries source Addr
  have := RandomSet.OnDemand.Proof.bound (names := named) B addr coin c.2.2.2.1 (fun test => (c.2.2.2.2 test).1) 4080 n
    Aggregate.Outer.error (form_local _ b _) (covers.2 _ b _)
    ((Lazy.paidOnce _ _ U P named B).2 _ (Proof.extracts_closed.2 F₀ sol hs).1) hn h0 h1
  rwa [Fin.sum_univ_one] at this
end Aggregate.RingForm
