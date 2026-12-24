import Graupel.Keygen.Joins.Proof.Staged.Step
/-! # Forms after key generation: the response on request fits, and programs that call no oracle for halves -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Common.Threshold
open Turns.Keys (terms Noting)
open Links.Trim (Calm Near leaves_seq)
open OnRequest (Rule)

section
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop}
theorem calm_via {p : Prog Q R α} (u : Calm G p) {h : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, G x → Calm G' (h x)) : Calm G' (p.via h) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => exact Near.seq (p := h x) (e x u.1) fun r => ih r (u.2 r)
variable {hash : Bytes → Prog Q R Out} (u : ∀ x, Calm G (hash x))
include u
theorem calm_digest (k m) : Calm G (digest hash k m) := Near.seq (u _) fun _ => Near.seq (u _) fun _ => trivial
theorem calm_recompute (k m s) : Calm G (recompute hash k m s) := Near.seq (calm_digest u ..) fun _ => Near.seq (u _) fun _ => trivial
theorem calm_accepts (ω k m s) : Calm G (accepts hash ω k m s) :=
  Near.seq (Near.seq (calm_recompute u ..) fun _ => Near.seq (u _) fun _ => trivial) fun _ => trivial
end

variable {E : Evaluator} {Aux Mark O X Y α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {P : Form E S X Y α} {T N : ℕ}
  {C : Finset Party}
/-- The form on request fits if the whole form does. -/
def Form.Fits.held (h : P.Fits T N C) (W : Rule S) : (P.held W).Fits T N C where
  sound := h.sound
  β := h.β
  μ := h.μ
  first κ K e i := (h.first κ K e i, W.empty)
  Inv i st := h.Inv i st.1
  noAsk := h.noAsk
  deal := (h.deal.map _).trans (.of_eq (by simp only [_root_.map_bind, map_pure]; rfl))
  base := h.base
  change κ K e b κ' d y i a a' a'' := congrArg (·, W.empty) (h.change κ K e b κ' d y i a a' a'')
  load s p := congrArg (·, W.empty) (h.load s p)
  fresh := h.fresh
  step i run x c st hi inv := by
    have whole (x) : let f (y : (S.Out × List (Note (terms Aux Mark))) × S.State) := ((W.sent y.1.1, y.1.2), y.2, W.keep run x y.1.1 st.2)
        (∀ s, f <$> S.step i run x c (P.lift N s st.1) = (fun y => (y.1, (P.held W).lift N s y.2)) <$> f <$> S.step i run x c st.1) ∧
        Leaves (fun y => h.Inv i y.2.1) (f <$> S.step i run x c st.1) ∧ Calm (Sum.elim h.sound.calm fun _ => True) (f <$> S.step i run x c st.1) := by
      obtain ⟨a, b, d⟩ := h.step i run x c st.1 hi inv
      exact ⟨fun s => by rw [a, Functor.map_map, Functor.map_map]; rfl, leaves_seq b fun _ q => q, Near.map d fun _ => trivial⟩
    rcases x with x | x | x
    exacts [whole _, whole _, ⟨fun _ => rfl, inv, trivial⟩]
  allows s w i run x := forall₂_congr fun y _ => h.allows s (W.log w) i run y
  note t t' κ κ' s g g' i run x r e log st := by
    rcases x with x | x | x
    exacts [rfl, h.note t t' κ κ' s _ _ i run _ _ e (congrArg W.log log) (congrArg Prod.fst st), rfl]
  silent _ _ _ _ _ := rfl
  win l a s g g' log := h.win l a s _ _ (congrArg W.log log)
  quiet l a g := h.quiet l a _
end Graupel.Keygen.Joins
