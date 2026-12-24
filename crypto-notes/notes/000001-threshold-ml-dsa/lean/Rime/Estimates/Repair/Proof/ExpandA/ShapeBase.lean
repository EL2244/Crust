import Rime.Estimates.Proof.ExpandA.ShapeBase
import Rime.Estimates.Repair.Proof.ExpandA.Plan
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
section
export Rime.Estimates.Wide (off_bind off_each off_via spends_via)
end
export Rime.Estimates.Wide (expand_calls)
section
export Rime.Estimates.Wide (via_off streamed_calls streamed_all streamed_below patch_calls)
end
section
export Rime.Estimates.Wide (spends_after spends_fmap)
end
theorem planted_steps {p : Route} {r : ℕ} {Inv} {c c' k n} (e : ℕ) (v : ∀ z, (c' (.inr z)).toNat ≤ e)
    (u : ∀ rho₀ y, Law.Calls c' (streamed (R := Dealt.Call.Reply) (p.homes T C' ld r) rho₀ y) (k * (c y).toNat))
    (h : (p.S.toDealt T C' ld r).Steps Call.isOra c Inv n) : (planted p T C' ld r).Steps mark c' (Inv ·.1) (e * 30 + k * n) :=
  ⟨fun i => spends_after (patch_calls c' v ..) fun _ => spends_fmap (spends_via (u _) (h.first i)), fun
    | .x _, _, e, _ => (e rfl).elim
    | .send y _, s, e, v => Bound.spends_mono (spends_fmap (spends_via (u _) (h.host y s.1 e v))) (by omega),
    fun a s v => Law.calls_mono (Hop.calls_via (h.last a s.1 v) (u _)) (by omega)⟩
end Rime.Estimates.Repair.Wide
