import Moulin.IdealSigner.Proof.Strong.Keeps
import Moulin.IdealSigner.Proof.Cheap
/-! # The solvers for the strong form are cheap -/
noncomputable section
namespace Moulin.IdealSigner.Strong
open Common Classical Function
open Common.Hop (spends_of leaves_bind calls_add)
open Released (calls_unwritten)
variable (C : Caps)

theorem light {β : Type} [Nonempty β] (last : Output × Sig → Instance → State × Table → Code β)
    (h : ∀ c o i u, Law.Calls c (last o i u) 64) : Light C last := by
  refine Hop.reduces_layer _ _ _ _ _ _ _ _ _ (reduction C last) _ _ _ _ reading _ (max · 1) (fun u => Sound C u.1.1 u.2.1) 64 1
    ⟨?host, ?weigh⟩ ⟨fun i => spends_of (fun _ _ => trivial) fun _ => sound_empty .., fun x u _ hu => spends_of
      (Shared.Gauss.Core.calls_map _ (Law.calls_mono (Third.calls_simulate C _ _ _ x _) (by omega)))
      (leaves_bind (Third.sound C _ _ x _ hu) fun _ h => h), fun o u _ => h _ _ _ _⟩
    (fun u hu => hu.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 hu.cap)) ⟨?flat, fun z => by cases z <;> simp [reduction]⟩
    (Hop.small_of_kinds [Out, Mat, Weights] (by simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, inferInstance, nofun⟩) ?small)
    (Hop.small_const Out) (.inr (.inr ⟨?forwards, le_rfl⟩))
  case host =>
    rintro u ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ := (u : Kept)
    · simp only [reduction, simulate, Released.simulate, IdealSigner.simulate, reading, Functor.map_map]; rfl
    · simp only [reduction, simulate, Released.simulate, IdealSigner.simulate, reading]; split_ifs <;> rfl
    · rfl
  case weigh =>
    rintro ⟨d, T⟩ ((y | r | ⟨s, w⟩) | _ | _ | _ | _ | _ | _ | _ | _) k hx <;> try cases hx
    · simp only [reading, Table.read]; cases T y; exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, trivial]
    · simp only [reading]; split_ifs; exacts [trivial, ⟨by omega, fun _ => trivial⟩]
    · exact ⟨by omega, fun _ => trivial⟩
  case flat => rintro (_ | _ | _) <;> exact ⟨inferInstanceAs (Fintype (_ → _)), inferInstanceAs (Nonempty (_ → _)), rfl⟩
  case small => rintro ((_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> simp
  case forwards =>
    rintro ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _) u hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ := (u : Kept)
    · simp only [reduction, simulate, Released.simulate, IdealSigner.simulate, Table.read]
      cases T y; exacts [.inr ⟨.inl y, rfl, rfl, rfl⟩, .inl ⟨_, rfl⟩]
    · simp only [reduction, simulate, Released.simulate, IdealSigner.simulate]
      split_ifs; exacts [.inl ⟨_, rfl⟩, .inr ⟨.inr (.expandA r), rfl, rfl, rfl⟩]
    · exact .inr ⟨.inr (.weights s d), rfl, rfl, rfl⟩
theorem light_selected {β : Type} [Nonempty β] (last : Output → Instance → State × Table → Code β)
    (h : ∀ c o i u, Law.Calls c (last o i u) 57) : Light C (selected last) := light C _ fun c _ _ _ =>
  calls_add (n := 7) (m := 57) (calls_add (m := 0) (calls_unwritten ..) fun _ => trivial) fun _ => h c _ _ _
theorem cheap : Cheap := fun C => by
  refine ⟨light_selected C _ fun _ _ _ _ => trivial, light_selected C _ fun _ _ _ _ => trivial,
    light_selected C _ fun c o i u => Law.calls_mono (calls_unwritten c o i u) (by omega), light_selected C _ fun c o i u => ?_,
    light C _ fun _ _ _ _ => trivial⟩
  unfold lastTarget; split
  exacts [Shared.Gauss.Core.calls_map _ (Law.calls_mono (Shared.Gauss.Core.calls_recompute (calls_read c _) ..) (by omega)), trivial]
end Moulin.IdealSigner.Strong
