import Rime.BoundSessions.Proof.HashBytes.Lift
import Rime.BoundSessions.Proof.HashBytes.StrayBack
import Rime.Proof.Bound.Fit
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit Pos calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Fit pos_under)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (Few Sizes weight)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Shared.Games Common Rime.BoundSessions.Encoding Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
structure Steps : Prop where
  (tools : Tools) (tabled : Tabled) (strays : Strays) (orders : Orders) (rares : Rares) (halves : Halves) (back : Back)
variable (H : Steps)
include H
theorem under {G : Setting} {T : Signer G} {C : Coding T} {whole w E A v N terms tag C' ld} (s : C.Sound) (z : Sizes C.w)
    (c : Clean C) (f : Keygen.Fit T C' ld w) (few : Few T w) (p : Pos v) (b : v.Bounds Ask.isOra A) (n : Sends Ask.isOra A N)
    (h : ∀ B u, Pos u → u.Bounds Call.isOra B → Sends Call.isOra B N →
      (∀ c, (BoundSessions.game T c).chance B ≤ terms c B u) ∧ (Recorded.game T E).chance B ≤ tag B u) :
    Under C whole w E A v N terms tag := by
  obtain ⟨b', n'⟩ := typed_pass C H.tools whole b n
  have p' := pos_under p (weight whole) 0
  have k (l) (e : Ending l) : (game C whole l).chance A ≤ (typed l).chance ((toTyped C whole).run A) +
      heading ((toTyped C whole).run A) (v.under (weight whole) 0) (2 * calls G w N) := by
    obtain ⟨Inv, o⟩ := H.orders G T C l s z c e
    rw [H.tabled G T C whole l A s, heading, ← add_assoc]
    exact (H.strays G T C whole l Inv A s o).trans
      (add_le_add (add_le_add le_rfl (H.rares G T C' ld w l _ _ N f few e b' n')) (H.halves G T C' ld w _ _ N f p' b' n'))
  have k' (l) (e : Ending l) : (typed l).chance ((toTyped C whole).run A) ≤ (game C whole l).chance A +
      heading ((toTyped C whole).run A) (v.under (weight whole) 0) (2 * calls G w N) := by
    obtain ⟨Inv, o⟩ := H.orders G T C l s z c e
    rw [H.tabled G T C whole l A s, heading, ← add_assoc]
    exact (H.back G T C whole l Inv A s o).trans
      (add_le_add (add_le_add le_rfl (H.rares G T C' ld w l _ _ N f few e b' n')) (H.halves G T C' ld w _ _ N f p' b' n'))
  have t := h _ _ p' b' n'
  exact ⟨fun c => ⟨(k _ (.inl ⟨c, rfl⟩)).trans (add_le_add (t.1 c) le_rfl), k' _ (.inl ⟨c, rfl⟩)⟩, (k _ (.inr ⟨E, rfl⟩)).trans (add_le_add t.2 le_rfl)⟩
end Rime.BoundSessions.Whole
