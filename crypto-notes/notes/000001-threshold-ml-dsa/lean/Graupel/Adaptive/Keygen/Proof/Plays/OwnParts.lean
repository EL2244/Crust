import Graupel.Adaptive.Keygen.Proof.Plays.Base
import Graupel.Keygen.Whole.Proof.Mac
/-! # The layer that plays all parties but h: the message of h and the states after it -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Draw Point View Reply Message Lists Fits through honest lead)
open Graupel.Keygen.Whole.Order (Takes)
variable {T N : ℕ} {h : Party} {C : Finset Party} {loads : Table → Prop} {pad : Moulin.F}

/-! ## The two forms of a reply -/
theorem take_undealt (v : View) (ι : ℕ) (x : Reply) : v.take ι (undealt x) = v.take ι x := by
  have off (came ω y) (e : ι ≠ 23) : v.take ι (.opened came ω y) = none := by
    unfold View.take
    split <;> first | rfl | omega | contradiction
  cases x <;> try rfl
  by_cases e : ι = 23
  · subst e; rfl
  · rw [undealt, off _ _ _ e, off _ _ _ e]
/-- The view of h in the game with one party after the reply to round ι. -/
def revalued (s : Run) (O : Finset Party) (ι : ℕ) (v : View) : View :=
  if ι = 30 then { v with commits := fun j => if j ∈ O then s.vow j else v.commits j } else v
theorem takes_valued {t} {v v' : View} {ι : ℕ} {x : Reply} (e : Takes t v ι x v') (s : Run) (O : Finset Party) :
    Takes t v ι (valued s O x) (revalued s O ι v') := by
  cases e with
  | commits y => exact .commits _
  | begin => exact .begin
  | opened came ω y A a a' hA ha ha' => exact .opened came ω y A a a' hA ha ha'
  | sums y τ x => exact .sums y τ x
  | projection ω b e => exact .projection ω b e
  | lengths a b d => exact .lengths a b d
  | claims ω w e => exact .claims ω w e
  | digits J => exact .digits J
  | lists ω y φ e => exact .lists ω y φ e
  | store a b => exact .store a b

/-! ## Zero draws -/
theorem fits_zero (bits) : Fits ((⟨0, 0, 0, 0, 0, 0, 0⟩ : Draw).projected bits) := by
  intro b r
  have e : (⟨0, 0, 0, 0, 0, 0, 0⟩ : Draw).projected bits b r = 0 := by
    have g : (⟨0, 0, 0, 0, 0, 0, 0⟩ : Draw).gamma = 0 := funext fun k => by simp [Draw.gamma]
    have u : ((Keygen.Whole.group b).elim (Keygen.Whole.tie 0 (Keygen.Whole.autoOf 0)) fun g => Keygen.Whole.flat ((0 : Keygen.Whole.Errors) g)) = 0 := by
      cases Keygen.Whole.group b
      · funext j; simp [Keygen.Whole.tie, Keygen.Checks.padded, Keygen.Whole.autoOf]
      · rfl
    unfold Draw.projected
    rw [g, u]
    simp [Projection.image]
  rw [e]
  exact ⟨neg_nonpos.2 (by positivity), by positivity⟩
theorem dealt_zero : (⟨0, 0, 0, 0, 0, 0, 0⟩ : Draw).dealt = 0 :=
  Prod.ext (funext fun _ => Int.cast_zero) (funext₂ fun _ _ => by simp [Draw.dealt, Keygen.Whole.join])
theorem through_zero : through T N h 0 0 = 0 := funext fun x => sum_eq_zero fun o _ => by cases o <;> exact smul_zero _

/-! ## The tests of h -/
/-- The tests of h are those that the layer runs and those of the game with one party. -/
theorem passes_own (fit : Fit T N h) (safe : h ∉ C) {s : Run} {y K a} (cover : Cover h s y a) {z : Solo} (sync : Sync h s z)
    (O) (u : Run) (v') : s.Passes T N C loads h O (s.view h) v' (s.round h) ↔
      (masked h s y K a).Passes T N C loads h O (s.view h) v' (s.round h) ∧ z.Passes T (revalued u O (s.round h) v') (s.round h) := by
  by_cases e : s.round h = 25
  · rw [e]
    show (_ → Fits _) ↔ (_ → Fits _) ∧ Fits _
    rw [masked_draws, update_self, sync.draw]
    exact ⟨fun p => ⟨fun _ => fits_zero _, p fit.2.2⟩, fun p _ => p.2⟩
  rw [passes_iff fit safe cover O v' (.inr e)]
  refine ⟨fun p => ⟨p, ?_⟩, And.left⟩
  generalize s.round h = ι at *
  unfold Solo.Passes
  split
  exacts [p, absurd rfl e, p, p.2, trivial]

/-! ## After the message -/
section
variable {t} {s : Run} {x : Reply} {v' : View} (e : Takes t (s.view h) (s.round h) x v') (l : s.round h ≠ 31) (O : Finset Party)
  (order : Order N h s)
include order in
theorem unsent {ι : ℕ} (a : s.round h ≠ 0) (b : s.round h < ι) : s.sent h ι = none := by
  rcases q : s.sent h ι with _ | v
  · rfl
  · have := (order.range h ι v q).2.2; omega
include e l order in
theorem masked_note {y K a} (cover : Cover h s y a) :
    (masked h s y K a).note T N C h O (undealt x) = masked h (s.note T N C h O x) y K a := by
  have zero : s.round h = 23 → y = 0 := fun q => cover.early (unsent order (by omega) (by omega))
  generalize s.round h = ι at e l zero
  cases e with
  | opened =>
    obtain rfl := zero rfl
    simp only [undealt, Run.note, masked, update_self, update_idem, dealt_zero, Pi.zero_apply, ite_self]
    rw [show (fun _ : Party => (0 : Point)) = 0 from rfl, through_zero]
  | store => exact absurd rfl l
  | _ => rfl
theorem masked_send (s : Run) (y K a) (ι : ℕ) (v : View) : ((masked h s y K a).send T N C pad h ι v).2 =
    masked h (s.send T N C pad h ι v).2 y K (if ι = 30 then pad else a) := by
  unfold Run.send masked
  by_cases q : ι = 30
  · simp only [q, if_true, update_self, update_idem, Keygen.Whole.Mac.check_zero, zero_add]
  · simp only [q, if_false]
include e in
theorem given_sync {z : Solo} (sync : Sync h s z) (u : Run) :
    (z.note T N h C (valued u O x)).given = (s.note T N C h O x).given h := by
  generalize s.round h = ι at e
  cases e with
  | opened => simp only [valued, Solo.note, Run.note, update_self, sync.draw, sync.given, sync.lift, Pi.zero_apply, sub_zero]
  | store => exact sync.given.trans (by unfold Run.note; split_ifs <;> rfl)
  | _ => exact sync.given
theorem share_revalued (u : Run) (ι : ℕ) (v : View) (w own one) :
    (revalued u O ι v).share w own one (ι + 1) = v.share w own one (ι + 1) := by
  unfold revalued; split_ifs with q
  · subst q; rfl
  · rfl
include e in
/-- At the reply to round 28 the list of h is the same on the layer's state. -/
theorem list_own (fit : Fit T N h) (safe : h ∉ C) {y : Party → Point}
    (p : s.Passes T N C loads h O (s.view h) v' (s.round h))
    (fetched : s.round h = 28 → ∀ v, s.sent h 28 = some v → v.list (y h) = v.list (s.given h h)) (q : s.round h = 28) :
    v'.list (y h) = v'.list ((s.note T N C h O x).given h h) := by
  rw [note_given e s h O (by omega)]
  have f := fetched q
  rw [q] at e p
  have w : v'.weights = (s.view h).weights := by cases e; rfl
  rw [list_congr w]
  exact f _ (p.1 h (lead_honest fit safe))
include e in
/-- The message of h is that of the game with one party, with the list of the layer. -/
theorem message_own (fit : Fit T N h) {y K a} {z : Solo} (sync : Sync h s z) (u : Run)
    (list : s.round h = 28 → v'.list (y h) = v'.list ((s.note T N C h O x).given h h)) :
    ((s.note T N C h O x).send T N C pad h (s.round h + 1) v').1 =
      { ((z.note T N h C (valued u O x)).send T N h C (s.round h + 1) (revalued u O (s.round h) v')).1 with
        list := ((masked h (s.note T N C h O x) y K a).send T N C pad h (s.round h + 1) v').1.list } := by
  have given := given_sync (T := T) (N := N) (C := C) e O sync u
  have share := share_revalued O u (s.round h) v'
  unfold Run.send Solo.send
  simp only [fit.2.2, and_true, if_true, note_draws, note_held, One.note_draw, One.note_held, share, sync.draw, sync.held,
    Solo.point, One.note_lift, sync.lift, given, Pi.zero_apply, add_zero]
  by_cases a' : s.round h + 1 = 24
  · simp only [a', if_true, revalued, show s.round h ≠ 30 by omega, if_false]
  by_cases b : s.round h + 1 = 26
  · simp only [b, if_true, revalued, show s.round h ≠ 30 by omega, if_false, Nat.reduceEqDiff]
  simp only [a', b, if_false]
  by_cases d : s.round h + 1 = 29
  · simp only [if_pos d, masked_list _ y K a fit.2.2 (list (by omega))]
  · simp only [if_neg d]
include e l order in
theorem cover_own {y a} (cover : Cover h s y a) {z : Solo} (sync : Sync h s z) (u : Run)
    (list : s.round h = 28 → v'.list (y h) = v'.list ((s.note T N C h O x).given h h)) :
    Cover h ((s.note T N C h O x).send T N C pad h (s.round h + 1) v').2 y (if s.round h + 1 = 31 then
      ((z.note T N h C (valued u O x)).send T N h C (s.round h + 1) (revalued u O (s.round h) v')).1.padded.2.2.2 + a
      else if s.round h + 1 = 30 then pad else a) := by
  have r := e.range
  refine ⟨cover.share, fun n => cover.early ?_, fun i hi => ?_, fun n => ?_, fun n => ?_⟩
  · rw [send_sent, update_self, note_sent, update_apply] at n
    split_ifs at n
    exact n
  · rw [send_round, note_round] at hi
    by_cases q : i = h
    · subst q
      rw [update_self] at hi
      rw [send_view, send_given]
      exact list (by omega)
    · rw [update_of_ne q] at hi
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (order.listed i hi)
      have := (order.range h 28 v hv).2.2
      rw [send_view_other T N C _ _ _ _ _ q, send_given, note_given e s h O (by omega)]
      have same : (s.note T N C h O x).view i = s.view i := by simp only [Run.view, note_sent, note_round]
      rw [same]
      exact cover.lists i hi
  · rw [send_sent, update_self, note_sent, update_apply] at n
    split_ifs at n with q
    · rw [if_pos q.symm, One.send_padded, share_revalued, send_vow, if_neg (show ¬ s.round h + 1 = 30 by omega), note_vow,
        cover.vowed (by omega), One.note_held, sync.held, ← q]
      rw [show s.round h = 30 by omega] at e
      cases e
      rfl
    · rw [unsent order (by omega) (by omega)] at n
      cases n
  · rw [send_round, note_round, update_self] at n
    rw [send_view, send_vow, if_pos n, update_self, if_neg (by omega), if_pos n, send_held]
include e l order in
theorem sync_own {z : Solo} (sync : Sync h s z) {y K a} (cover : Cover h s y a)
    (p : s.Passes T N C loads h O (s.view h) v' (s.round h)) :
    Sync h ((s.note T N C h O x).send T N C pad h (s.round h + 1) v').2
      ((z.note T N h C (valued (masked h s y K a) O x)).send T N h C (s.round h + 1) (revalued (masked h s y K a) O (s.round h) v')).2 := by
  have r := e.range
  refine ⟨by simp [sync.draw], by simp [sync.held], given_sync e O sync _, by simp [sync.lift], ?_, fun ι n => ?_, fun _ _ => by simp,
    fun v n => ?_⟩
  · rw [One.send_changed, One.note_changed, send_handle, (note_handle e s h O l).1, sync.changed]
  · rw [One.send_sent, One.note_sent, send_sent, update_self, note_sent, update_apply, update_apply]
    split_ifs with q
    · rw [revalued, if_neg (by omega)]
    · exact sync.sent ι n
  · rw [send_sent, update_self, note_sent, update_apply] at n
    split_ifs at n with q
    swap
    · rw [unsent order (by omega) (by omega)] at n
      cases n
    cases n
    have q' : s.round h = 30 := by omega
    refine ⟨q.symm, fun j => if j ∈ O then (masked h s y K a).vow j else v'.commits j,
      by rw [One.send_sent, ← q, update_self, revalued, if_pos q'], ?_, fun j hj => ?_⟩
    · rw [send_vow, if_neg (show ¬ s.round h + 1 = 30 by omega), note_vow, send_held, note_held, cover.vowed q', masked_vow]
      rw [q'] at e p
      dsimp only
      rw [if_pos p.2.1, update_self]
      cases e
      rfl
    rw [send_own, send_vow, if_neg (show ¬ s.round h + 1 = 30 by omega), note_vow, masked_vow]
    dsimp only
    rw [update_of_ne hj]
    rw [q'] at e
    cases e
    simp only [Run.note, update_self]
end
end Graupel.Adaptive.Keygen.Plays
