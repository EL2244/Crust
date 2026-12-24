import Refine.RangeKeys.Proof.Game.BlindKeys
import RangeKeys.Proof.Terms
/-! # Only Vouch adds to the vouches -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

open _root_.RangeKeys (leaves_bind leaves_via leaves_mono leaves_any)
variable {F : Frame} {W : World F} {κ : Fin F.G.U} {l : Party F.G} {s s' : Bridge.State F.G}

theorem leaves_eval {Q α : Type} {R : Q → Type} {g : (x : Q) → R x} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {r}
    (e : eval g p = some r) : P r := by
  induction p with
  | ret a => cases e; exact h
  | draw => cases e
  | ask x k ih => exact ih _ (h _) e
theorem serves_vouched {x : _root_.RangeKeys.Ask F.G} {out} (h : Serves W κ l x out s s') (hx : ∀ o t, x ≠ .vouch o t) :
    s'.1.vouched = s.1.vouched := by
  refine leaves_eval (P := fun r => r.2.1.vouched = s.1.vouched) ?_ h
  simp only [Full.host, _root_.RangeKeys.host]
  refine leaves_bind (P := fun r => r.2.vouched = s.1.vouched) (leaves_via (leaves_via ?_ _) _) fun r (e : r.2.vouched = _) => e
  split
  · exact rfl
  · exact leaves_via (leaves_mono (_root_.RangeKeys.Terms.act_vouches ..) fun r k => k.resolve_right fun ⟨o, t, _, e, _⟩ => hx o t e) _
theorem dealsAs_vouched {O x d} (h : DealsAs W κ l s O x d s') : s'.1.vouched = s.1.vouched := by
  obtain ⟨o, s₁, u, sc, s₂, a1, -, a3, a4, -⟩ := h
  have : s₂.1 = s₁.1 := by
    refine leaves_eval (P := fun r => r.2.1 = s₁.1) ?_ a3
    simp only [Full.host]; split
    · exact leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => rfl
    · exact rfl
  rw [serves_vouched a4 nofun, this, serves_vouched a1 nofun]
theorem takes_vouched {es} (h : Takes W κ l es s s') : s'.1.vouched = s.1.vouched := by
  induction es generalizing s with
  | nil => exact congrArg (·.1.vouched) h
  | cons e es ih =>
    obtain ⟨s₁, h1, h2⟩ := h
    rw [ih h2]; split at h1 <;> exact serves_vouched h1 nofun
theorem silent_vouched {x c y} (h : Silent W κ l s s' x c y) : s'.1.vouched = s.1.vouched := by
  unfold Silent at h
  split at h
  · dsimp only at h; split at h
    · exact serves_vouched h nofun
    · rw [h]
  · rw [h]
theorem said_vouched {O r x c y} (h : Said W κ l s O s' r x c y) (hx : ∀ z, x ≠ .opened z) : s'.1.vouched = s.1.vouched := by
  unfold Said at h
  split at h
  · rw [h]
  · rw [h]
  · obtain ⟨_, -, _, -, h⟩ := h; exact dealsAs_vouched h
  · exact takes_vouched h
  · obtain ⟨_, -, h⟩ := h; exact serves_vouched h nofun
  · rw [h.1]
  · obtain ⟨_, -, -, h⟩ := h; exact serves_vouched h nofun
  · rw [h.1]
  · exact absurd rfl (hx _)
  · dsimp only at h; split at h
    · exact serves_vouched h nofun
    · rw [h]
  · rw [h.1]
  · obtain ⟨_, h, -⟩ := h; exact serves_vouched h nofun
  · exact h.elim
theorem vouched_sub (t : Notes) (O g seed lasting st x c y r) : t.vouched ⊆ (t.after O g seed lasting st x c y r).vouched := by
  unfold Notes.after
  split <;> first | exact List.subset_cons_self .. | exact List.Subset.refl _ | skip
  dsimp only; split <;> exact List.Subset.refl _

end Refine.RangeKeys.Code
