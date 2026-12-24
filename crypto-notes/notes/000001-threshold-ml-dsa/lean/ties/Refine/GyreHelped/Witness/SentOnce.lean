import Refine.GyreHelped.Proof.SendsOnce
import Refine.GyreHelped.Witness.HidesFails
/-! # A sender answers a request once -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped

/-- **The claim `SendsOnce` has content.** A sender that is given one request twice sends one message. -/
theorem sent_once [Wide] (O : Oracles) : ∃ (P : Setting) (p : key.Public) (x : hand_off.Sender) (s : Sender P) (b : Slice U8),
    IsPublic p P ∧ IsSender x s ∧ Small b.val ∧ ∃ x' g, @handOffs O.ext p x [b, b] = ok (x', [g]) := by
  obtain ⟨a₀, B, C, hB, hC, m, -⟩ := fails_met O
  have ha := m 0 (by decide)
  have sb : Small C.request.val := by
    rw [Small, ← bytes_length, hC.request]; exact (Request.bytes_length hB.fits).trans (by norm_num)
  refine ⟨_, C.p, C.sender 0, B.sender 0, C.request, hC.p, hC.sender 0 ha, sb, ?_⟩
  obtain ⟨⟨x', sent⟩, e, ne, nd, -⟩ := WP.spec_imp_exists ((@sendsOnce _).1 (X := O.ext) O _ C.p _ _ [C.request, C.request] (plays_ext O) hC.p
    (hC.sender 0 ha) (by simpa using sb))
  obtain ⟨⟨r, y⟩, e1, g, hy⟩ := WP.spec_imp_exists (((@sends _ O.ext O _ C.p (plays_ext O) hC.p).2.2 _ _ (hC.sender 0 ha)).2 _ sb)
  obtain ⟨⟨r', z⟩, e2, -⟩ := WP.spec_imp_exists (((@sends _ O.ext O _ C.p (plays_ext O) hC.p).2.2 _ _ hy).2 _ sb)
  rw [hC.request, Hand.handOff_eq O hB ha] at g
  rcases r with v | _
  swap
  · exact g.elim
  simp only [handOffs, e1, e2, bind_tc_ok, ok.injEq, Prod.mk.injEq] at e ⊢
  obtain ⟨-, rfl⟩ := e
  rcases r' with v' | _
  · generalize (Option.map _ _).getD [] = l at ne nd
    rcases l with _ | ⟨n, l⟩ <;> simp at ne nd
  · exact ⟨_, _, rfl, rfl⟩
end Refine.GyreHelped.Witness
