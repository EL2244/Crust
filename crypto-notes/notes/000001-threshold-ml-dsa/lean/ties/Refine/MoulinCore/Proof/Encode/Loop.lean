import Mathlib
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import Rust.Std.SpecLoop
/-! # A loop on a range of indices -/
namespace Refine.Moulin.Turns
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow
export Rust (Span nextOf)
/-- A loop on a range a..b with a state, where I k s holds before turn k. -/
theorem span_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ :=
  Rust.index_loop body I post a b s hab h0 hs hd
end Refine.Moulin.Turns
