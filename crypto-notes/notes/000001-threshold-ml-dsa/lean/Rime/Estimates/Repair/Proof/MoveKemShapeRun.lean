import Rime.Estimates.Repair.Proof.MoveKemShapeDec
import Rime.Estimates.Repair.Proof.MoveKemShapeTop
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Shape
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.Count
open Rime.Estimates.Repair.Keygen (calls_right' calls_congr calls_serveW)
open Rime.Estimates.Repair.Still.Keygen (Fit Cell)
variable {G : Setting} {T : Signer G} [M : Caps] {α β : Type}
abbrev decsL : Last G ⊕ Spot G ⊕ Ora T ⊕ Cell G → Bool := onBelow fun x : Last G => (x matches .dec ..)
theorem spends_serve_le {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (y : Q) → σ → Prog Q' R' (R y × σ)}
    {c : Q' → Bool} {c' : Q → Bool} (hi : ∀ y t, Law.Calls c (h y t) (c' y).toNat) {p : Prog Q R β} {n : ℕ}
    {P : β → ℕ → Prop} (mono : ∀ a m m', m ≤ m' → P a m → P a m') (hp : Law.Spends c' p n P) (t : σ) :
    Law.Spends c (p.serve h t) n fun r m => P r.1 m := by
  induction p generalizing n t with
  | ret a => exact hp
  | draw q k ih => exact fun b hb => ih b (hp b hb) t
  | ask y k ih =>
    exact Law.spends_bind.2 (Law.spends_of_calls (hi y t) hp.1 fun r m hm =>
      spends_budget (ih r.1 (hp.2 r.1) r.2) hm fun a m m' l => mono a.1 m m' l)
theorem calls_pass0 {Z : Type} {V : Z → Type} (p : Prog (Empty ⊕ Z) (Two Nothing V) α) :
    Law.Calls (onBelow fun x : Last G => (x matches .dec ..)) (pass (G := G) p) 0 :=
  Law.calls_mono (calls_via (c := fun _ => false) (k := 0) (calls_false p) fun
    | .inl e => e.elim | .inr _ => calls_call _ (Nat.zero_le _)) (by simp)
theorem inner_dec (c : Win) (y : (Last G ⊕ Still.Call T) ⊕ Spot G) (t : Still.State T) :
    Law.Calls (decsL (T := T)) ((openedL T c).inner (lastMoves T).V y t) (decs y).toNat := by
  rcases y with (x | y) | z
  · exact calls_right' ⟨le_rfl, fun _ => trivial⟩
  · exact calls_right' (calls_pass0 _)
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem lasting_dec (c : Win) (x : Call T) (st : Over G × Still.State T) :
    Law.Spends decsL ((toLasting T c).host x st) (pot st.1) fun y m => pot y.2.1 ≤ m :=
  Law.spends_map.2 (spends_serve_le (inner_dec c) (fun _ _ _ l h => h.trans l) (host_dec x st.1) st.2)
theorem serve_dec (c : Win) (p : Prog (Call T) Call.Reply β) (st : Over G × Still.State T) :
    Law.Spends decsL (p.serve (toLasting T c).host st) (pot st.1) fun _ _ => True := by
  induction p generalizing st with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b st
  | ask x k ih =>
    exact Law.spends_bind.2 ((lasting_dec c x st).imp fun y m hy => spends_budget (ih y.1 y.2) hy fun _ _ _ _ _ => trivial)
theorem calls_aside {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z)) {c : Z → Bool}
    {p : Prog (Z ⊕ Z') (Two V V') α} {n : ℕ} (h : Law.Calls (onBelow c) p n) : Law.Calls c (aside ν' p) n := by
  refine Law.calls_map.2 (Law.calls_mono (calls_serveW (m := fun _ => false) (m' := onBelow c) (K := 0) (fun _ _ h => by cases h)
    (fun y t _ => ?_) h (calls_false p) _) (by simp))
  rcases y with z | z
  · exact Law.calls_map.2 (calls_call _ le_rfl)
  · show Law.Calls c (keeps ν' (.inr z) t) _
    unfold keeps
    dsimp only
    split
    · exact calls_pure _
    · exact Law.calls_map.2 (calls_sample _)
theorem decs_run (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    Law.Calls (· matches .dec ..) ((toLasting T c).run A ()) (G.n * M.restores) := by
  refine calls_aside _ (Law.calls_bind.2 ?_)
  refine (spends_calls_leaves (k := 0) (P := fun y => y.2.1.takes = 0) ?_ ?_ (Nat.zero_le _)).imp fun y m h => ?_
  · refine calls_add (n := 0) (m := 0) (calls_right' (calls_pass0 _)) fun y => Law.calls_map.2 trivial
  · exact leaves_bind (leaves_true _) fun _ _ => rfl
  · refine Law.calls_bind.2 (spends_budget ((serve_dec c (A y.1) y.2).imp fun r m _ => ?_) (by simp only [pot, h.1, Nat.sub_zero]; omega)
      fun _ _ _ l h => Law.calls_mono h l)
    exact Law.calls_mono (calls_add (n := 0) (m := 0) (by exact trivial) fun r => calls_right' (calls_pass0 _)) (Nat.zero_le _)
end Rime.Estimates.Repair.Moves.Shape

namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
variable [M : Caps]
theorem lastShape (tl : Tools) : LastShape := by
  intro G T c C' ld w o' fit
  have st := Shape.steps_all fit c
  exact ⟨Shape.reads c o', ⟨fun i => spends_of (Keygen.Cost.any (Law.calls_iff.2 (st.first i)) _) (leaves_true _),
    fun x s o _ => spends_of (Keygen.Cost.any (Law.calls_iff.2 (st.host x s o trivial)) _) (leaves_true _),
    fun a s _ => Keygen.Cost.any (st.last a s trivial) _⟩, Shape.decs_run c⟩
end Rime.Estimates.Repair.Moves
