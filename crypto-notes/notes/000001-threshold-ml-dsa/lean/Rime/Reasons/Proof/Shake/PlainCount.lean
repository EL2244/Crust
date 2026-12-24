import Rime.Proof.Shake.PlainCount
import Rime.Reasons.Statement.Shake.Reductions
open Common.Hop Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Plain
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Keygen Rime.Bound Rime.Shake.Swing Rime.Shake.Passing
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
namespace Shown
theorem relay_two {W : World ρ.n} {O : Type} {Rep : O → Type} (y : Model.Move ρ W) (L : Links) :
    Swing.Asks Sending (Reasons.relay (Rep := Rep) y L) ∧ Law.Calls (fun _ => true) (Reasons.relay (Rep := Rep) y L) 2 := by
  cases y
  case deliver | recover => exact ⟨⟨⟨_, rfl⟩, fun _ => trivial⟩, (one_le_two : 1 ≤ 2), fun _ => trivial⟩
  all_goals exact ⟨(Plain.relay_two _ L).1.bind fun _ => trivial, Law.calls_map.2 (Plain.relay_two _ L).2⟩
end Shown
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) {d : Hash ⊕ Rime.Signed × Key → Bool} {b : Bool}
  (hd : ∀ z, d (.inl z) = b)
include hd
namespace Shown
theorem route_few {p : Shell.Full (signer ρ (marked W₀ lab σ)) α} {n} (u : Law.Calls (Sum.elim (fun _ => false) fun _ => true) p n) :
    Law.Calls (onBelow d) (p.via (shift (shift (shift (shift (Shown.route C use)))))) (b.toNat * 30 * n) := by
  refine read_few C hd _ (fun ⟨_, _, _⟩ => ⟨_, rfl⟩) (fun z => ?_) (fun _ => rfl) u
  have e : Shown.route C use (.inr (.inr (.inr (.inr (.inr (.inl z)))))) = pull C z := by generalize h : pull C z = u; unfold Shown.route; exact h
  simp only [shift]; exact e
end Shown
variable {k : ℕ} (st : (Shell.toEuf (signer ρ (marked W₀ lab σ))).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) k)
include st
namespace Shown
theorem host_few (y : Model.Move ρ (marked W₀ lab σ)) (s : (Shown.chain C use).σ) :
    Law.Calls (onBelow d) (((Shown.chain C use).host (.inr y) s).via (Shown.route C use)) (b.toNat * 30 * k * 2) := by
  have two := relay_two (Rep := (bytes C true).Rep) y s.1
  refine (congrArg (Law.Calls (onBelow d) · _) ((Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..)))).mpr
    (Law.calls_map.2 (serve_few (ok := Sending) (fun x t o => ?_) two.1 two.2))
  obtain ⟨x, rfl⟩ := o
  have e : ((rest C use).inner Nothing (.inl (.inr x)) t).via (Shown.route C use) = (fun r => (r.1, (), (), Swing.kept x r.1 t.2.2.1, r.2)) <$>
      (Shell.serve x.call t.2.2.2).via (shift (shift (shift (shift (Shown.route C use))))) := by
    refine (via_right ..).trans ((via_forward _ _ _ _ _ _ _ rfl).trans ?_)
    refine (congrArg _ ((via_forward _ _ _ _ _ _ _ rfl).trans (congrArg _ (via_forward _ _ _ _ _ x.call
      (fun r => (r, Swing.kept x r t.2.2.1)) (by cases x <;> rfl))))).trans ?_
    exact (congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..)
  exact (congrArg (Law.Calls (onBelow d) · _) e).mpr (Law.calls_map.2 (route_few C use hd
    (Law.calls_iff.2 ((st.host x.call _ (by cases x <;> exact Bool.false_ne_true) trivial).imp fun _ _ _ => trivial))))
theorem last_few (f : Model.Output ρ (marked W₀ lab σ)) (s : (Shown.chain C use).σ) :
    Law.Calls (onBelow d) (((Shown.chain C use).last f s).via (Shown.route C use)) (b.toNat * 30 * k) := by
  have e (p : Shell.Full (signer ρ (marked W₀ lab σ)) (Option (Shell.Forged (setting ρ (marked W₀ lab σ))))) :
      (right (right (right (right p)))).via (Shown.route C use) = p.via (shift (shift (shift (shift (Shown.route C use))))) :=
    (via_right ..).trans ((via_right ..).trans ((via_right ..).trans (via_right ..)))
  have : ((Shown.chain C use).last f s).via (Shown.route C use) =
      (Shell.low (Shell.found (handed use f s.2.2.2.1) s.2.2.2.2)).via (shift (shift (shift (shift (Shown.route C use))))) := by
    cases use <;> exact e _
  exact (congrArg (Law.Calls (onBelow d) · _) this).mpr (route_few C use hd (st.last _ _ trivial))
end Shown
end Rime.Shake.Plain
