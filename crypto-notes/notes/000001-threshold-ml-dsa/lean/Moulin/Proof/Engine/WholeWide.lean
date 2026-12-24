import Quantum.Proof.WalkChainRuleCut
import Moulin.Engine.Ring
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Engine.WholeCredit
import MoulinUnaided.Proof.Box.Base
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts.Wide
open Classical Shared.Games Common MoulinUnaided.Box
open Shared.Gauss (Key)
open Common (Game Gains Sends)
open Common.Hop (raise lower)
open Quantum (Yields yields_bind yields_all)
open Moulin.Proof.Box (Ora X)
variable {Q Q' Z σ β γ : Type} {R : Q → Type} {R' : Q' → Type}

theorem yields_via {p : Prog Q R β} {P : β → Prop} (h : Yields p P) (g : (x : Q) → Prog Q' R' (R x)) : Yields (p.via g) P := by
  induction p with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact yields_bind.2 (yields_all _ fun r => ih r (h.2 r))
theorem yields_fst {p : Prog Q R β} {P : β → Prop} (h : Yields p P) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Yields (p.serve g s) fun r => P r.1 := by
  induction p generalizing s with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb) s
  | ask x f ih => exact yields_bind.2 (yields_all _ fun r => ih r.1 (h.2 r.1) r.2)
theorem owed_bare {I α I' α' D : Type} {L : Layer I R α I' R' α'} {o o'} {data : L.σ → D} {fits c w e k F}
    (h : Shared.Gauss.Top.Owed L o o' data fits c w e) (hF : ∀ A, F A = L.run A) (hc : c 1 = k) :
    Solver L o o' F data fits k (w + e) False := by
  obtain ⟨ans, Inv, φ, r, u, f⟩ := h
  subst hc
  refine ⟨hF, ans, c, rfl, r, False.elim, fun i A q d n => ⟨fun N hA hN => ?_, False.elim⟩⟩
  have count : (L.wrap fits ans data i).Counted o o' A.shadow ((w + e) * (N + 2)) :=
    Made.spends_up (u.first i) (by nlinarith) fun y j hy l => u.own f i hy.1 (hN y.1) (by
      have := hy.2; rw [Nat.mul_add] at l; omega)
  have b := Quantum.builds _ _ _ _ _ _ _ _ (L.wrap fits ans data i) A A.shadow _ _ 1 _ q d n (Made.ok_wrap r fits i) hA
    fun _ => .refl _
  rw [Nat.one_mul] at b
  rw [hF]
  exact ⟨b.1, b.2.1, count, b.2.2.2 _ count⟩
theorem calls_less {c d : Q → Bool} (l : ∀ x, c x → d x) {p : Prog Q R β} {n : ℕ} (h : Law.Calls d p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have a : (c x).toNat ≤ (d x).toNat := by cases hc : c x; exacts [Nat.zero_le _, by rw [l x hc]]
    exact ⟨a.trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by omega)⟩

end MoulinUnaided.Whole.Parts.Layouts.Wide
