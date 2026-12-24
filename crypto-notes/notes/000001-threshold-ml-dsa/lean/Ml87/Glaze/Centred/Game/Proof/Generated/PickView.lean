import Ml87.Glaze.Common.Tools.Same
import Ml87.Glaze.Centred.Statement.Offered
-- A copy of `Glaze.Centred.Game.Proof.Generated.PickView` at the constants of ML-DSA-87.
/-! # The view under the guessed key -/
noncomputable section
namespace Glaze.Game.Generated.Pick
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Named
open Finset hiding image
variable {ρ : Row} {Γ : Setting} {α : Type} {R : ℕ}

/-- The draws with `w` added to `u₀`. -/
def moved (x : Drawn ρ) (w : Pair) : Drawn ρ := (x.1, shift x.2.1 w, x.2.2)
theorem shift_shift (d : Deal ρ) (v w : Pair) : shift (shift d v) w = shift d (v + w) := by simp [shift, add_assoc]
theorem heldBy_shift (d : Deal ρ) (w : Pair) (i) : (shift d w).heldBy i = shift (d.heldBy i) w := by
  simp only [Deal.heldBy, shift, or_true, if_true, Deal.mk.injEq, true_and]
  funext G
  by_cases z : G = ∅
  · subst z; simp
  · simp [z]
theorem clear_shift {Δ : Dealer ρ} (h : Unweighted Δ) (test) (d : Deal ρ) (w : Pair) (i) : Clear Δ test (shift d w) i = Clear Δ test d i := by
  have e (S) : Δ.rest (shift d w) S i = Δ.rest d S i := by rw [Dealer.rest, heldBy_shift, shift, h]; rfl
  simp only [Clear, e]
theorem early_moved (U C : Finset (Party ρ)) (x : Drawn ρ) (w : Pair) : early U C (moved x w) =
    ((early U C x).1, (early U C x).2.1 + w, fun i => ((early U C x).2.2 i).map fun p => (shift p.1 w, p.2)) := by
  simp only [early, moved, heldBy_shift, Prod.mk.injEq, true_and]
  exact ⟨by simp [shift], funext fun i => by split <;> rfl⟩
theorem begun_moved (P : Keyed Γ) (x : Drawn Γ.ρ) (v w : Pair) : P.begun (moved x v) w = P.begun x (v + w) := by
  simp only [Keyed.begun, begun₃, begun, moved, shift_shift]

section Any
variable {O β γ : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (M : Model S) (C : Finset (Party Γ.ρ)) (start start' : Pair → _) (c : Option (Config S))
theorem twice (f : α → β) (g : β → γ) (p : Prog O RO α) : g <$> f <$> p = (fun a => g (f a)) <$> p := Functor.map_map ..
/-- Calls of oracles pass through the game and leave its state. -/
theorem through (p : Prog O RO α) : (p.via fun z => call (R := Late.Reply S) (.inl (.oracle z))).serve (shifting M C start) c = (·, c) <$> p := by
  have e (z c) : shifting M C start (.inl (.oracle z)) c = (·, c) <$> call z := by cases c <;> rfl
  rw [serve_via]
  simp only [serve_call, e]
  rw [serve_still, via_self]
variable (r : Fin R) (g : Fin R → Option (Config S))
theorem passes (p : Prog O RO (α × (Fin R → Option (Config S)))) : (fun a => (a.1, update a.2.1 r a.2.2)) <$> ((fun a => (a.1.1, a.1.2, a.2)) <$>
    (p.via fun z => call (R := Late.Reply S) (.inl (.oracle z))).serve (shifting M C start) c) = (fun a => (a.1, update a.2 r c)) <$> p := by
  simp only [through, Functor.map_map]
theorem relays (y : Late S) : (fun a => (a.1, update a.2.1 r a.2.2)) <$> ((fun a => (a.1.1, a.1.2, a.2)) <$>
    ((·, g) <$> call (R := Late.Reply S) y).serve (shifting M C start) c) =
    (fun a => (a.1, update (update g r c) r a.2)) <$> shifting M C start y c := by
  simp only [serve_map, serve_call, Functor.map_map, update_idem]
theorem moves_same (y : Move S) : shifting M C start (.inl y) c = shifting M C start' (.inl y) c := by cases c <;> rfl
theorem shifts_same {v w : Pair} (e : start v = start' w) : shifting M C start (.inr v) c = shifting M C start' (.inr w) c := by
  cases c <;> simp only [shifting, e]
end Any
/-- A host below a host, read through a map of states. -/
theorem serve_joined {Q Q' Q'' β σ τ υ : Type} {A : Q → Type} {A' : Q' → Type} {A'' : Q'' → Type} {g : (x : Q) → σ → Prog Q' A' (A x × σ)}
    {h : (x : Q') → τ → Prog Q'' A'' (A' x × τ)} {k : (x : Q) → υ → Prog Q'' A'' (A x × υ)} (abs : σ × τ → υ)
    (e : ∀ x u, (fun a => (a.1, abs a.2)) <$> ((fun a => (a.1.1, a.1.2, a.2)) <$> (g x u.1).serve h u.2) = k x (abs u))
    (p : Prog Q A α) (s t) (f : α × υ → Prog Q'' A'' β) :
    p.serve k (abs (s, t)) >>= f = (p.serve g s).serve h t >>= fun a => f (a.1.1, abs (a.1.2, a.2)) := by
  rw [← serve_abs abs e, serve_serve_pair, bind_map_left, bind_map_left]
variable {D : Draws Γ.Δ Γ.R} (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr : ℕ) (r : Fin R) (w : Pair) (X : Fin R → Drawn Γ.ρ) (x : Drawn Γ.ρ)
set_option maxHeartbeats 1600000 in
/-- The guess over the shifted game answers as the game with `R` keys, if all honest rests pass. -/
theorem host_eq (pass : ∀ i ∉ C, Clear Γ.Δ test (moved x w).2.1 i) (y : Offer D R) (u : Configs D R × Option (Config (signing D).scheme)) :
    (fun a => (a.1, update a.2.1 r a.2.2)) <$> ((fun a => (a.1.1, a.1.2, a.2)) <$>
      (picker test C n Qr r w X y u.1).serve (shifting (model₇ D n.Qa n.Qs Qr) C ((signing D).begun x)) u.2) =
    offering test C n Qr (update X r (moved x w)) y (update u.1 r u.2) := by
  obtain ⟨g, c⟩ := u
  rcases y with z | ⟨r', (y | v) | i⟩
  · exact (passes ..).trans (twice ..)
  · simp only [picker, offering]; split
    · next h => subst h; simp only [update_self]; exact (relays ..).trans (congrArg _ (moves_same ..))
    · next h =>
      simp only [update_of_ne h]
      exact (passes ..).trans ((twice ..).trans (congrArg (· <$> _) (funext fun a => congrArg _ (update_comm h ..))))
  · simp only [picker, offering]; split
    · next h => subst h; simp only [update_self]; exact (relays ..).trans (congrArg _ (shifts_same _ _ _ _ _ (begun_moved ..).symm))
    · next h =>
      simp only [update_of_ne h]
      exact (passes ..).trans ((twice ..).trans (congrArg (· <$> _) (funext fun a => congrArg _ (update_comm h ..))))
  · simp only [picker, offering]; split
    · next h => subst h; simp only [update_self, eq_true (pass _)]; rfl
    · next h => simp only [update_of_ne h]; rfl

/-- The game with `R` keys, read at the key `r`. -/
def readAt (A : Chooser D R) : Prog (Hash₇ Γ) (Hashes₇ Γ) Prop := do
  let a ← (A fun r => early U.1 C (X r)).serve (offering test C n Qr X) fun _ => none
  (signing D).verdict (model₇ D n.Qa n.Qs Qr) test C (X r).2.1 a.1.2 (a.2 r)
/-- The shifted game, for fixed draws of the guess. -/
def guessAt (A : Chooser D R) : Prog (Hash₇ Γ) (Hashes₇ Γ) Prop := do
  let a ← ((A (update (fun r => early U.1 C (X r)) r (early U.1 C (moved x w)))).serve (picker test C n Qr r w X) fun _ => none).serve
    (shifting (model₇ D n.Qa n.Qs Qr) C ((signing D).begun x)) none
  (signing D).verdict (model₇ D n.Qa n.Qs Qr) test C x.2.1 a.1.1.2 a.2
theorem readAt_below (h : Unweighted Γ.Δ) (A : Chooser D R) :
    (readAt test C U n Qr r (update X r (moved x w)) A).Below (guessAt test C U n Qr r w X x A) := by
  have same (f g) : (signing D).verdict (model₇ D n.Qa n.Qs Qr) test C (moved x w).2.1 f g = (signing D).verdict (model₇ D n.Qa n.Qs Qr) test C x.2.1 f g := by
    simp only [Keyed.verdict, moved, clear_shift h]
  by_cases pass : ∀ i ∉ C, Clear Γ.Δ test (moved x w).2.1 i
  · refine .of_same (.of_eq ?_)
    have e : (fun r' => early U.1 C (update X r (moved x w) r')) = update (fun r => early U.1 C (X r)) r (early U.1 C (moved x w)) :=
      comp_update (early U.1 C) X r _
    have := serve_joined (fun a => update a.1 r a.2) (host_eq test C n Qr r w X x pass)
      (A (update (fun r => early U.1 C (X r)) r (early U.1 C (moved x w)))) (fun _ => none) none fun a => (signing D).verdict (model₇ D n.Qa n.Qs Qr) test C x.2.1 a.1.2 (a.2 r)
    rw [show update (fun _ => none) r none = fun _ : Fin R => (none : Option (Config (signing D).scheme)) from update_eq_self r _] at this
    simp only [update_self] at this
    simp only [readAt, e, update_self, same]
    exact this
  · intro σ k s
    refine le_of_eq_of_le ((mean_lawWith_seq ..).trans (le_antisymm (mean_le _ fun a _ => ?_) zero_le)) zero_le
    rw [update_self, Keyed.verdict]
    cases a.1.2 r
    · exact (mean_pure ..).trans_le ind_false.le
    · exact (mean_lawWith_seq ..).trans_le (mean_le _ fun b _ => (mean_pure ..).trans_le (ind_neg fun e => pass e.2).le)

end Glaze.Game.Generated.Pick
