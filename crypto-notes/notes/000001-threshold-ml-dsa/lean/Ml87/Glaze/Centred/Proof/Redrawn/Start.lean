import Ml87.Glaze.Common.Smoothing.Proof.Image
import Ml87.Glaze.Centred.Game.Proof.Fixed.Factor
import Ml87.Glaze.Centred.Game.Proof.Fixed.Copy
import Ml87.Glaze.Centred.Game.Proof.Fixed.Compose
-- A copy of `Glaze.Centred.Proof.Redrawn.Start` at the constants of ML-DSA-87.
/-! # Other draws, from any start at which the honest rests pass -/
noncomputable section
namespace Glaze.Game.Generated.Redrawing
open Common hiding Vec
open Common.Threshold Function Classical JointTest Real
open Finset hiding image
open scoped ENNReal
open Fixed Fixed.Factor
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ}

/-- The chance of a true verdict, from the table `T`. -/
def worth (p : Prog _ (Hashes₃ Γ) Prop) (T : Table Γ) : ℝ≥0∞ := mean (lawWith hashes p T) fun r => ind r.1
theorem worth_draw {β : Type} (l : PMF β) (k : β → Prog _ (Hashes₃ Γ) Prop) (T) : worth (.draw l k) T = mean l fun b => worth (k b) T := mean_bind ..
theorem worth_ask (z) (k : Hashes₃ Γ z → Prog _ (Hashes₃ Γ) Prop) (T) : worth (.ask z k) T = mean (hashes z T) fun r => worth (k r.1) r.2 := mean_bind ..
/-- The moves of `p` from `g`, and the verdict. -/
def finish {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (M : Model S) (p : Prog (Move S) Move.Reply (Forgery (types Γ)))
    (g : Config S) : Prog O RO Prop := p.serve M.answer g >>= fun r => M.unapproved 0 r.1 r.2
variable {A : Mat} {pub : (types Γ).Pub} {st : Party Γ.ρ → (scheme₃ Γ).State}
  (ready : ∀ i ∉ C, let c := (st i).1.1; c.1.1.2 = A ∧ Keyed i c.2.2.key ∧ c.2.1 = {})
include ready

theorem worth_odds (p : Prog (Move D.scheme) Move.Reply (Forgery (types Γ))) (T : Table Γ) :
    worth (finish (D.model Qa Qs Qr) p ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, {}), {}⟩) T = (kit D A).odds Γ.Δ (Prod.fst <$>
      (play Qa Qs Qr (p.via (recasting D)) ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, {}), {}, T⟩).serve cap (Qa * honest C)) := by
  have := tied_true (play_tied (Qs := Qs) (Qr := Qr) p (whole_start (D := D) (Qa := Qa) (pub := pub) T ready))
  simp only [← mean_ind_true, mean_map] at this
  refine this.trans ?_
  rw [Kit.odds, ← mean_ind, mean_lawWith_map, mean_lawWith_serve]
  rfl

theorem start_le {ε a d : ℝ} (e0 : 0 ≤ ε) (ha : 1 < a) (d0 : 0 ≤ d) (near : D.Near ε a d)
    (even : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A) (clean : ∀ i, Copy.back₃ (st i, {}) = st i)
    (p : Prog (Move D.scheme) Move.Reply (Forgery (types Γ))) (T : Table Γ) :
    worth (finish (D.model Qa Qs Qr) p ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, {}), {}⟩) T ≤ .ofReal ((Qa * honest C : ℕ) * ε) +
      .ofReal (exp ((Qa * honest C : ℕ) * d)) * worth (finish (model₃ Γ Qa Qs Qr) (p.via (recasting D)) ⟨⟨pub, C.toList.map .corrupt⟩, st, {}⟩) T ^ (1 - 1 / a) := by
  let E := Draws.exact Γ.Δ Γ.R
  let move (x : Move E.scheme) : Prog (Move E.scheme) Move.Reply x.Reply := call x
  let p' : Prog (Move E.scheme) Move.Reply (Forgery (types Γ)) := p.via fun
    | .oracle x => move (.oracle x) | .step i run x => move (.step i run x) | .ideal c x => move (.ideal c x) | .corrupt _ => pure none
  have same : p'.via (recasting E) = p.via (recasting D) := by
    rw [via_via]; exact congrArg (Prog.via · p) (funext fun x => by cases x <;> rfl)
  have back : finish (model₃ Γ Qa Qs Qr) (p.via (recasting D)) ⟨⟨pub, C.toList.map .corrupt⟩, st, {}⟩ =
      finish (E.model Qa Qs Qr) p' ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, {}), {}⟩ := by
    refine .trans ?_ (Copy.run_back ..).symm
    rw [← same, show recasting E = Copy.moved E from funext fun x => by cases x <;> rfl]
    simp only [Copy.backAll, Draws.log, List.map_map, clean]; rfl
  rw [back, worth_odds ready, worth_odds ready, same]
  have θ0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have top {K : Kit Γ.R} {q : Over (Slot Γ) Γ.R Prop} : K.odds Γ.Δ q ≠ ⊤ := event_ne_top _ _
  have := Nonempty.intro (D.listed 0)
  have := Nonempty.intro (D.committed 0)
  choose! l c e₁ e₂ h using fun (y : Rest) κ (u : Γ.Δ.Uses y.1 ∧ (Γ.row y.1).Passes y.2 κ) => near y.1 u.1 A y.2 κ even u.2
  have := composes _ Γ.ρ Γ.Δ Γ.R (kit D A) (kit E A) (fun y κ => l y κ κ) (fun y κ => c y κ A y.2) ε a d (Qa * honest C) _ e0 ha d0
    ((cap_calls (play Qa Qs Qr (p.via (recasting D)) ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, {}), {}, T⟩) _).map (f := Prod.fst)).law
    fun y κ u => ⟨e₁ y κ, e₂ y κ, h y κ u⟩
  rw [← ENNReal.ofReal_toReal top, ← ENNReal.ofReal_toReal (a := (kit E A).odds ..) top,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg θ0.le, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal this

end Glaze.Game.Generated.Redrawing
