import Rime.BoundSessions.Proof.ByteClean
import Rime.BoundSessions.Proof.HashBytes.Order
import Rime.BoundSessions.Witness.CarryKey
import Rime.BoundSessions.Witness.Plan
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting Sound)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Whole
export Rime.Whole (Proper Sizes proper_bind proper_each proper_elim proper_ite proper_map proper_mono proper_pure proper_sample proper_via)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Encoding Rime.BoundSessions.Whole
variable {ρ : Row} {W : World ρ.n}
def Marked (s : State ρ W) : Prop := ∃ a ∈ s.processes, Half a.1.rho
structure Kept (ok : Store ρ W → Prop) (s : State ρ W) : Prop where
  label : ∀ p ∈ s.description, p.name.length < 256
  runs : ∀ y ∈ s.runs, ∀ a ∈ y.2, Shaped a
  kept : ∀ m, ok (s.kept m)
  free : ¬ Marked s
variable {w : Wire (setting ρ W)} (S : (codeMasked w).Sound) (z : Sizes w) {ok : Store ρ W → Prop}
include S z
theorem proper_opening (e : ok .empty) : Proper (Good (codeMasked w)) Whole.Rare setup fun y => Kept ok y.2 :=
  proper_bind (proper_sample _) fun _ _ => proper_bind (proper_each (P := fun _ _ => True) fun _ =>
    proper_ite (fun _ => proper_mono (tidy_H S z (x := .identity _) trivial) fun _ _ => trivial) fun _ => trivial) fun _ _ =>
    ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ => e, fun ⟨_, m, _⟩ => nomatch m⟩
theorem proper_tested (k least E f) {s : State ρ W} (h : Kept ok s) (n : ¬ Half (Prod.fst f).recoveryData.publicValues.rho) :
    Proper (Good (codeMasked w)) Whole.Rare (tested k least E f s) fun _ => True :=
  proper_elim (fun _ => trivial) fun p m => proper_bind (tidy_check S z (h.label p m) _) fun _ u =>
    proper_elim (fun _ => trivial) fun g e => proper_bind (proper_pointOf (fine_ora S) (k := g.pk) (fun c => n ((u g e : g.rho = _) ▸ c)) ..) fun _ _ => trivial
theorem proper_move (cl : ∀ g a room y s, ¬ Half g.rho → ok s → Proper (GoodAsk (codeMasked w)) RareAsk
    (Masked.step g a room y s) fun r => ok r.2.1 ∧ Plainly r.2.2) (x) (y : Move ρ W) (s : State ρ W) (h : Kept ok s) :
    Proper (Good (codeMasked w)) Whole.Rare (answer x y s) fun o => Kept ok o.2 ∨ Marked o.2 := by
  cases y with
  | name p =>
    refine proper_pure (.inl ?_); dsimp only; split_ifs with c
    · exact ⟨by rintro _ ⟨⟩; exact c.2.1, h.runs, h.kept, h.free⟩
    · exact h
  | start i =>
    simp only [answer]; split
    · next p e =>
      refine proper_ite (fun _ => proper_bind (tidy_round1 S z (h.label p e) _ i) fun o k => .inl ⟨h.label, ?_, h.kept, h.free⟩) fun _ => .inl h
      refine List.forall_mem_append.2 ⟨h.runs, List.forall_mem_singleton.2 fun a m => ?_⟩
      obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 m; exact k y u
    · exact .inl h
  | deliver m c =>
    simp only [answer]; split
    · next p i a e e' =>
      refine proper_bind (tidy_round S z (h.label p e) x _ i (h.runs _ (List.mem_of_getElem? e') a rfl) c) fun o k =>
        .inl ⟨h.label, fun y u => (List.mem_or_eq_of_mem_set u).elim (h.runs y) ?_, h.kept, h.free⟩
      rintro rfl b v
      obtain ⟨y, u, w⟩ := Option.bind_eq_some_iff.1 v; exact k y u b w
    · exact .inl h
  | recover i c =>
    simp only [answer]; split
    · next p e => exact proper_ite (fun _ => proper_bind (tidy_recover S z (h.label p e) _ i c) fun o _ =>
        (Classical.em _).symm.imp_left fun n => ⟨h.label, h.runs, h.kept, n⟩) fun _ => .inl h
    · exact .inl h
  | ack i gid =>
    simp only [answer]
    exact proper_ite (fun _ => proper_bind (proper_sample _) fun _ _ => proper_map (proper_mono (tidy_sign S z ..) fun _ _ => .inl h))
      fun _ => .inl h
  | request m y =>
    simp only [answer]; split
    · next g a e =>
      refine proper_map (proper_mono (proper_via (proper_held S a) (cl g _ free y _
        (fun k => h.free ⟨_, List.mem_of_getElem? e, k⟩) (h.kept _))) fun o k => .inl ⟨h.label, h.runs, fun j => ?_, h.free⟩)
      dsimp only; rw [update_apply]; split_ifs
      · exact k.1
      · exact h.kept j
    · exact .inl h
end Rime.BoundSessions.Model.Wit
