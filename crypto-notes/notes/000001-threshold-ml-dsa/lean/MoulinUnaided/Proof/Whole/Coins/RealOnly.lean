import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Engine.Ring
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.TopSecret
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
open Common
noncomputable section
namespace MoulinUnaided.Whole.Draws.Quit
open Classical Shared.Games Common Shared.Gauss
variable {I Q α β σ I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

def Only (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Only ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Only ok P (k r)
variable {ok : Q → Prop} {ok' : Q' → Prop} {P : α → Prop} {p : Prog Q R α}
theorem Only.mono {ok₂ : Q → Prop} {P₂ : α → Prop} (h : Only ok P p) (a : ∀ x, ok x → ok₂ x) (b : ∀ y, P y → P₂ y) :
    Only ok₂ P₂ p := by
  induction p with
  | ret y => exact b y h
  | draw q k ih => exact fun c => ih c (h c)
  | ask x k ih => exact ⟨a x h.1, fun r => ih r (h.2 r)⟩
theorem Only.leaves (h : Only ok P p) : Leaves P p := by
  induction p with
  | ret y => exact h
  | draw q k ih => exact fun c => ih c (h c)
  | ask x k ih => exact fun r => ih r (h.2 r)
theorem Only.of_leaves (h : Leaves P p) : Only (fun _ => True) P p := by
  induction p with
  | ret y => exact h
  | draw q k ih => exact fun c => ih c (h c)
  | ask x k ih => exact ⟨trivial, fun r => ih r (h r)⟩
theorem Only.bind {P' : β → Prop} {f : α → Prog Q R β} (h : Only ok P p) (hf : ∀ a, P a → Only ok P' (f a)) :
    Only ok P' (p >>= f) := by
  induction p with
  | ret y => exact hf y h
  | draw q k ih => exact fun c => ih c (h c)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {P' : β → Prop} {f : α → β} (h : Only ok P p) (hf : ∀ a, P a → P' (f a)) : Only ok P' (f <$> p) :=
  h.bind hf
theorem Only.via (h : Only ok P p) {e : (x : Q) → Prog Q' R' (R x)} (he : ∀ x, ok x → Only ok' (fun _ => True) (e x)) :
    Only ok' P (p.via e) := by
  induction p with
  | ret y => exact h
  | draw q k ih => exact fun c => ih c (h c)
  | ask x k ih => exact (he x h.1).bind fun r _ => ih r (h.2 r)
theorem Only.serve (h : Only ok P p) {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop}
    (hg : ∀ x s, ok x → Inv s → Only ok' (Inv ·.2) (g x s)) {s} (hs : Inv s) :
    Only ok' (fun r => P r.1 ∧ Inv r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret y => exact ⟨h, hs⟩
  | draw q k ih => exact fun c => ih c (h c) hs
  | ask x k ih => exact (hg x s h.1 hs).bind fun r hr => ih r.1 (h.2 r.1) hr
abbrev beside (ok : Q → Prop) : Q ⊕ Z → Prop := Sum.elim ok fun _ => True
theorem Only.aside {p : Prog (Q ⊕ Z) (Two R V) α} (h : Only (beside ok) P p) (ν : (z : Z) → PMF (V z)) :
    Only ok P (Common.aside ν p) := by
  refine (h.serve (Inv := fun _ => True) (fun x T hx _ => ?_) trivial).map fun _ e => e.1
  rcases x with x | z
  · exact ⟨hx, fun _ => trivial⟩
  · simp only [keeps]
    split
    exacts [trivial, fun _ => trivial]
theorem only_weigh {o : Q → Bool} {k n : ℕ} {p : Prog (Q ⊕ Z) (Two R V) α} (h : Hop.Weigh o k p n) :
    Only (beside (o ·)) (fun _ => True) p := by
  induction p generalizing n with
  | ret y => trivial
  | draw q k ih => exact h.elim
  | ask x k ih =>
    rcases x with x | z
    exacts [⟨h.1, fun r => ih r (h.2.2 r)⟩, ⟨trivial, fun r => ih r (h.2 r)⟩]
theorem run_only (L : Layer I R α I' R' α') {o : Q → Bool} {o' : Q' → Bool} {c} (hL : L.Profile o o' c) (up : ∀ y, o' y → ok' y)
    {A : I → Prog Q R α} (hA : ∀ i, Only (o ·) P (A i)) {Inv : L.σ → Prop} {P' : α' → Prop} (i)
    (first : Only (beside ok') (Inv ·.2) (L.first i)) (last : ∀ a s, P a → Inv s → Only (beside ok') P' (L.last a s)) :
    Only ok' P' (L.run A i) := by
  refine (first.bind fun y hy => ((hA y.1).serve (Inv := Inv) (fun x s hx hs => ?_) hy).bind fun r hr =>
    last _ _ hr.1 hr.2).aside _
  obtain ⟨f, e, w⟩ := hL x s hx
  rw [e]
  exact ((only_weigh (w 1)).mono (fun | .inl y, h => up y h | .inr _, _ => trivial) fun _ h => h).map fun _ _ => hs
theorem run_none (L : Layer I R α I' R' α') {A : I → Prog Q R α} (hA : ∀ i, Only (fun _ => False) P (A i)) {Inv : L.σ → Prop}
    {P' : α' → Prop} (i) (first : Only (beside ok') (Inv ·.2) (L.first i))
    (last : ∀ a s, P a → Inv s → Only (beside ok') P' (L.last a s)) : Only ok' P' (L.run A i) :=
  run_only L (o := fun _ => false) (o' := fun _ => false) (c := id) nofun nofun
    (fun i => (hA i).mono (fun _ h => h.elim) fun _ h => h) i first last
theorem odds_zero {p : Closed Bool} (h : Leaves (· = false) p) : odds p = 0 :=
  (ENNReal.toReal_eq_zero_iff _).2 (.inl ((PMF.apply_eq_zero_iff ..).2 fun m =>
    nomatch Core.support_fixed (E := (· = false)) _ h _ m))
theorem chance_zero (Γ : Game I R Bool) {A : I → Prog Q R Bool} (h : ∀ i, Leaves (· = false) (A i))
    (l : ∀ s, Leaves (· = false) (Γ.last false s)) : Γ.chance A = 0 :=
  odds_zero (Moulin.Proof.Chain.leaves_run Γ h (fun _ s e => e ▸ l s) ())
end MoulinUnaided.Whole.Draws.Quit
