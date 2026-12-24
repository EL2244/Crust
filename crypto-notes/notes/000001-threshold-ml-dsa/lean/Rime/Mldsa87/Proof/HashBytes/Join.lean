import Rime.Mldsa87.Proof.HashBytes.HalfTop
import Rime.Mldsa87.Proof.HashBytes.Order
import Rime.Mldsa87.Proof.HashBytes.Rare
import Rime.Mldsa87.Proof.HashBytes.Stray
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Encoding
variable {G : Setting} {T : Signer G}
theorem steps (tl : Tools) : Steps := fun G T C whole l C' ld w A u N S f e p b n => by
  obtain ⟨Inv, o⟩ := orders G T C l S.sound S.sizes S.clean e
  rw [tabled tl G T C whole l A S.sound, heading, ← add_assoc]
  exact (strays G T C whole l Inv A S.sound o).trans
    (add_le_add (add_le_add le_rfl (rares tl G T C' ld w l _ _ N f S.few e b n)) (halves tl G T C' ld w _ _ N f p b n))
theorem few_mono {w w' : ℕ} (h : Few T w) (l : w ≤ w') : Few T w' := fun g a r x s => leaves_of (h g a r x s) fun _ e => e.trans l

variable {Q : Type} {R : Q → Type}
theorem fine_call : Fine (¬ Headed ·) (fun _ o => Headed (B.bytes o)) (call : Bytes → Prog Bytes (fun _ => Out) Out) :=
  fun _ h => proper_call h fun _ => Classical.em _
theorem via_called (r : Bytes → Prog Q R Out) (y : Bytes) : (call y : Prog Bytes (fun _ => Out) Out).via r = r y :=
  bind_pure (r y)
theorem via_pointOf (r : Bytes → Prog Q R Out) (k : PK) (msg y : Bytes) :
    (pointOf (call : Bytes → Prog Bytes (fun _ => Out) Out) k msg y).via r = pointOf r k msg y := by
  unfold pointOf; cases Strong.sigDecode y <;> simp only [Option.elim, verify, recompute, digest, Hop.via_bind, via_called, Hop.via_pure]
theorem ending_of {l : Last T} (v : Verdict G) (e : ∀ f s, l f s = lower (s.description.elim (pure false) fun p => do
      (← (check p f.recoveryData).run).elim (pure false) fun g => (v g.pk (under s.log g.gid) f).via fun y => call (Ora.f y)))
    (good : ∀ k m f, ¬ Half k.rho → (∀ x ∈ points m, ¬ Headed x) →
      Proper (¬ Headed ·) (fun _ o => Headed (B.bytes o)) (v k m f) fun _ => True)
    (few : ∀ k m f, Law.Calls (fun _ => true) (v k m f) ((points m).length + 14)) : Ending l :=
  ⟨v, fun f s => by rw [e, raise_lower, found]; cases s.description <;> rfl, good, few⟩
theorem ending_game (c : Win) : Ending (Mldsa87.game T c).last :=
  ending_of (fun k m f => verdict T c call k m f.ctx f.msg f.first f.second)
    (fun f s => by simp only [verdict, Hop.via_bind, via_pointOf, Hop.via_pure]; rfl)
    (fun _ _ _ h _ => proper_verdict fine_call T c h ..)
    fun _ _ _ => (Keygen.cost_verdict (fun _ => Keygen.cost_call _) ..).le (by omega)
end Rime.Mldsa87.Whole
