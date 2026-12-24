import Spec.Call

/-! # Weaker statements of a call -/

namespace FrodoAsm

open Isa.Core

variable {c : Convention} {mc : List (BitVec 8)} {pc sp ra : BitVec 64} {args : List (BitVec 64)}
  {rr rr' ws ws' : List (BitVec 64 × Nat)} {pre pre' : Mem → Prop}

theorem call_mono {post post' : State → List Event → Prop} (h : call c mc pc sp ra args ws pre post)
    (hws : ws ⊆ ws') (hpre : ∀ m, pre' m → pre m) (hpost : ∀ s es, post s es → post' s es) :
    call c mc pc sp ra args ws' pre' post' := fun s u h1 h2 h3 h4 h5 h6 h7 h8 =>
  let ⟨n, s', es, a, i, b, d, e, f, g⟩ := h s u h1 h2 h3 h4 h5 h6 h7 (hpre _ h8)
  ⟨n, s', es, a, i, b, d, e, fun x hx => f x fun r hr => hx r (hws hr), hpost _ _ g⟩

theorem call_correct_mono {post post' : (Loc → BitVec 64) → Mem → Prop}
    (h : call_correct c mc pc sp ra args ws pre post) (hws : ws ⊆ ws') (hpre : ∀ m, pre' m → pre m)
    (hpost : ∀ z m, post z m → post' z m) : call_correct c mc pc sp ra args ws' pre' post' :=
  call_mono h hws hpre fun _ _ => hpost _ _

theorem inbounds_mono {es : List Event} (h : inbounds es rr ws) (hr : rr ⊆ rr') (hws : ws ⊆ ws') :
    inbounds es rr' ws' := fun e he hs => by
  obtain ⟨r, hm, hc⟩ := h e he hs
  refine ⟨r, ?_, hc⟩
  split at hm <;> rename_i h <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
  · exact hws hm
  · exact hr hm

theorem call_safe_mono {evs : List Event} (h : call_safe c mc pc sp ra args rr ws evs)
    (hws : ws ⊆ ws') (hr : rr ⊆ rr') : call_safe c mc pc sp ra args rr' ws' evs :=
  call_mono h hws (fun _ h => h) fun _ _ h =>
    ⟨h.1, inbounds_mono h.2 (List.cons_subset_cons _ hr) hws⟩

end FrodoAsm
