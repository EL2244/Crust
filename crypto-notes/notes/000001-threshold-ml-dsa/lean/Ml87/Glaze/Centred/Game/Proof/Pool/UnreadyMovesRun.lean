import Ml87.Glaze.Centred.Game.Proof.Pool.UnreadyMovesUp
import Ml87.Glaze.Game.Proof.Pool.UnreadyOrbit
-- A copy of `Glaze.Centred.Game.Proof.Pool.UnreadyMovesRun` at the constants of ML-DSA-87.
/-! # Shifts that fix the opened shares commute with all calls -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {C : Finset (Party Γ.ρ)}

/-! ## How a call changes the seats -/
/-- The seat `p'` follows the seat `p`. -/
structure Follows (o : Prop) (p p' : Seat Γ) : Prop where
  set : p'.set = p.set
  order : p'.order = p.order
  step : p.step ≤ p'.step
  kept : 5 ≤ p'.step → p'.lam = p.lam ∧ p'.links = p.links
  opened : 6 ≤ p'.step → 6 ≤ p.step ∨ o
structure After (Qr : ℕ) (x : Mid Γ) (u u' : Up Γ) : Prop where
  forth : ∀ i id, ∀ p ∈ u.seats i id, ∃ p' ∈ u'.seats i id, Follows (Opening x u i id) p p'
  new : (∀ i id, u.seats i id = none → u'.seats i id = none) ∧ u'.joins = u.joins ∨ ∃ i id, (∀ p ∈ u'.seats i id, p.step = 0) ∧
    (∀ l id', ¬ (id' = id ∧ l = i) → u.seats l id' = none → u'.seats l id' = none) ∧ u'.joins.length = u.joins.length + 1 ∧ u.joins.length < Qr
theorem Follows.refl (o : Prop) (p : Seat Γ) : Follows o p p := ⟨rfl, rfl, le_rfl, fun _ => ⟨rfl, rfl⟩, .inl⟩
theorem after_sit {Qr : ℕ} {x : Mid Γ} {u u' : Up Γ} {i : Party Γ.ρ} {id : B32} {p p' : Seat Γ} (hp : u.seats i id = some p)
    (a : Seats u u' (u.sit i id p').seats) (f : Follows (Opening x u i id) p p') : After Qr x u u' := by
  refine ⟨fun l id' q hq => ?_, .inl ⟨fun l id' e => ?_, a.joins⟩⟩ <;> rw [a.seats] <;> by_cases c : id' = id ∧ l = i
  · obtain ⟨rfl, rfl⟩ := c; cases hp.symm.trans hq; exact ⟨p', sit_self .., f⟩
  · exact ⟨q, (sit_ne _ _ c).trans hq, .refl ..⟩
  · obtain ⟨rfl, rfl⟩ := c; cases hp.symm.trans e
  · exact (sit_ne _ _ c).trans e
theorem Step.after {Qr : ℕ} {x : Mid Γ} {s s' : St Γ} (hs : Seated C s) (h : Step C Qr x s s') : After Qr x s.1 s'.1 := by
  cases h
  case idle a _ => exact ⟨fun i id p hp => ⟨p, a.seats ▸ hp, .refl ..⟩, .inl ⟨fun _ _ e => a.seats ▸ e, a.joins⟩⟩
  case make | take => exact ⟨fun i id p hp => ⟨p, hp, .refl ..⟩, .inl ⟨fun _ _ e => e, rfl⟩⟩
  case join u t id P i v known t' hi hP mem new hv few k pads =>
    refine ⟨fun l id' q hq => ⟨q, (sit_ne _ _ ?_).trans hq, .refl ..⟩, .inr ⟨i, id, fun p hp => ?_, fun l id' c e => (sit_ne _ _ c).trans e, rfl, few⟩⟩
    · rintro ⟨rfl, rfl⟩
      obtain ⟨P', hP', S⟩ := hs.seat _ _ q hq
      cases hP.symm.trans hP'; exact new S.taken
    · cases (sit_self ..).symm.trans hp; rfl
  case enter hp st a => exact after_sit hp a ⟨rfl, rfl, by simp [st], nofun, nofun⟩
  case pool2 hp st _ a => exact after_sit hp a ⟨rfl, rfl, by simp [st], nofun, nofun⟩
  case pool3 hp st _ a _ _ _ _ _ => exact after_sit hp a ⟨rfl, rfl, by simp [st], nofun, nofun⟩
  case pool4 hp st a => exact after_sit hp a ⟨rfl, rfl, by simp [st], nofun, nofun⟩
  case pool5 hp st a _ _ _ _ _ => exact after_sit hp a ⟨rfl, rfl, by simp [st], fun _ => ⟨rfl, rfl⟩, nofun⟩
  case pool6 hp st own a => exact after_sit hp a ⟨rfl, rfl, by simp [st], fun _ => ⟨rfl, rfl⟩, fun _ => .inr ⟨_, _, _, rfl, _, hp, st, own⟩⟩
  case pool7 hp st k a _ _ => exact after_sit hp a ⟨rfl, rfl, by dsimp only; omega, fun _ => ⟨rfl, rfl⟩, fun _ => .inl st.ge⟩
variable {Qa Qr : ℕ} {x : Mid Γ} {s : St Γ} {r : x.Ans × St Γ}
theorem late_after (hs : Seated C s) (hr : r ∈ (lateFlat C Qa Qr true true true x s).support) : After Qr x s.1 r.2.1 ∧ Grows s.2 r.2.2 := by
  obtain ⟨s₁, a, b⟩ := step_of_mem C hs hr
  refine ⟨?_, a.grows.trans b.grows⟩
  have := a.after hs
  generalize r.2 = s' at b
  cases b
  case met => exact ⟨this.forth, this.new⟩
  all_goals exact this
theorem After.back {u u' : Up Γ} (h : After Qr x u u') {i : Party Γ.ρ} {id : B32} {p' : Seat Γ} (hp : u'.seats i id = some p') (k : 1 ≤ p'.step) :
    ∃ p ∈ u.seats i id, Follows (Opening x u i id) p p' := by
  rcases e : u.seats i id with _ | p
  · rcases h.new with ⟨n, -⟩ | ⟨l, id', z, n, -⟩
    · cases (n i id e).symm.trans hp
    · by_cases c : id = id' ∧ i = l
      · obtain ⟨rfl, rfl⟩ := c; have := z p' hp; omega
      · cases (n i id c e).symm.trans hp
  · obtain ⟨q, hq, f⟩ := h.forth i id p e
    cases hp.symm.trans hq; exact ⟨p, rfl, f⟩
/-- The seats whose check share is open. -/
def Opened (u : Up Γ) : Set (Party Γ.ρ × B32) := {k | ∃ p ∈ u.seats k.1 k.2, 6 ≤ p.step}
theorem late_opened (hs : Seated C s) (hr : r ∈ (lateFlat C Qa Qr true true true x s).support) :
    Opened r.2.1 = Opened s.1 ∪ {k | Opening x s.1 k.1 k.2} := by
  have a := (late_after hs hr).1
  ext ⟨i, id⟩
  refine ⟨fun ⟨p', hp', k⟩ => ?_, ?_⟩
  · obtain ⟨p, hp, f⟩ := a.back hp' (by omega)
    exact (f.opened k).imp_left fun k => ⟨p, hp, k⟩
  rintro (⟨p, hp, k⟩ | ⟨tr, id', c, rfl, p, hp, h⟩)
  · obtain ⟨p', hp', f⟩ := a.forth i id p hp
    exact ⟨p', hp', k.trans f.step⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨P, -, S⟩ := hs.seat i id p hp
    simp only [upper, if_pos S.honest, show s.1.seats i id = some p from hp, Option.elim, pooling, if_pos h] at hy
    obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy
    exact ⟨_, sit_self .., le_rfl⟩
theorem late_gains (a : Moves Γ) (hs : Seated C s) (hr : r ∈ (lateFlat C Qa Qr true true true x s).support) {i : Party Γ.ρ} {id : B32}
    {p : Seat Γ} (hp : s.1.seats i id = some p) : gains a r.2.2.1 i id = gains a s.2.1 i id := by
  obtain ⟨P, hP, S⟩ := hs.seat i id p hp
  obtain ⟨P', hP', l⟩ := (late_after hs hr).2.coins id P hP
  funext n
  rw [gains, gains, hP, hP']
  exact congrFun₂ (gain_congr a id l.last l.order fun n => by rw [l.total S.dealt]; exact ⟨rfl, rfl⟩) n i
theorem late_drifts (a : Moves Γ) (hs : Seated C s) (hr : r ∈ (lateFlat C Qa Qr true true true x s).support) (g : Ghost Γ) {i : Party Γ.ρ}
    {id : B32} {p' : Seat Γ} (hp' : r.2.1.seats i id = some p') (k : 5 ≤ p'.step) : drifts C a r.2 g i id = drifts C a s g i id := by
  obtain ⟨p, hp, f⟩ := (late_after hs hr).1.back hp' (by omega)
  rw [drifts, drifts, late_gains a hs hr hp, hp, hp']
  obtain ⟨⟨S, n⟩⟩ := p; obtain ⟨⟨S', n'⟩⟩ := p'
  obtain rfl : S' = S := f.set
  obtain rfl : n' = n := f.order
  obtain ⟨rfl, rfl⟩ := f.kept k
  rfl

/-! ## The run without the record of hits -/
def clear (g : Ghost Γ) : Ghost Γ := { g with hit := False }
variable (C) in
def quiet (Qa Qr : ℕ) (x : Mid Γ) (s : St Γ × Ghost Γ) : PMF (x.Ans × St Γ × Ghost Γ) :=
  (lateFlat C Qa Qr true true true x s.1).map fun r => (r.1, r.2, clear (note C x s.1 (LowSt.toss r.2.2).table s.2))
variable (C) in
/-- The shifts that fix the check shares of the seats in `I`. -/
def fixing (s : St Γ × Ghost Γ) (I : Set (Party Γ.ρ × B32)) : AddSubgroup (Moves Γ) where
  carrier := {a | ∀ k ∈ I, drifts C a s.1 s.2 k.1 k.2 = 0}
  add_mem' {a b} ha hb k hk := by rw [drifts_add, Pi.add_apply, Pi.add_apply, ha k hk, hb k hk, add_zero]
  zero_mem' k _ := by simpa using congrFun₂ (drifts_add C 0 0 s.1 s.2) k.1 k.2
  neg_mem' {a} ha k hk := by
    have := congrFun₂ (drifts_add C a (-a) s.1 s.2) k.1 k.2
    have z := congrFun₂ (drifts_add C 0 0 s.1 s.2) k.1 k.2
    simp only [add_zero, Pi.add_apply, left_eq_add] at z
    rw [add_neg_cancel, z, Pi.add_apply, Pi.add_apply, ha k hk, zero_add] at this
    exact this.symm
theorem Seated.moved {s : St Γ × Ghost Γ} (hs : Seated C s.1) (a : Moves Γ) : Seated C (moved C a s).1 := by
  refine ⟨fun i id p' hp' => ?_, fun i id e => ?_, fun id P' hP' => ?_, hs.seen, hs.tags⟩
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hp'
    obtain ⟨P, hP, S⟩ := hs.seat i id p hp
    refine ⟨movedCoins a id P, congrArg (Option.map _) hP, { S with
      dealt := by simpa [movedCoins] using S.dealt
      pads := fun n hn l hl => by simpa [padAt, Links.moved, movedLow, movedBase, movedKeys, LowSt.keys] using S.pads n hn l hl
      made₀ := (congrArg (Option.map _) S.made₀).trans (by simp [onShare, movedSeat]; rfl)
      made₁ := (congrArg (Option.map _) S.made₁).trans (by simp [onShare, movedSeat]; rfl)
      made₂ := (congrArg (Option.map _) S.made₂).trans (by simp only [onShare, movedSeat]; split_ifs <;> simp)
      trip := fun k n hn => (S.trip k n hn).trans ?_ }⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 S.dealt
    have pad (l) : padAt (movedKeys a s.1.2.keys) id i n l = padAt s.1.2.keys id i n l := by
      simp only [padAt, movedKeys]; exact Option.map_id' ..
    simp only [movedCoins, hv, Option.map_some, Option.elim, Pi.add_apply, Links.moved, movedLow, movedBase, LowSt.keys, pad]
    rw [add_right_comm (v n i) (gain ..), add_right_comm _ (gain ..), link_add_gain]; rfl
  · obtain ⟨h₁, h₂⟩ := hs.empty i id (Option.map_eq_none_iff.1 e)
    exact ⟨fun k => ⟨congrArg (Option.map _) (h₁ k).1, (h₁ k).2⟩, h₂⟩
  · obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hP'
    have D := hs.coins id P hP
    refine { D with named := fun w hw n hn l hl => ?_ }
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hw
    rw [Pi.add_apply, Pi.add_apply, D.named v hv n hn l hl, gain, if_neg fun c => hl c.1, add_zero]; rfl
theorem note_moved (a : Moves Γ) (x : Mid Γ) (s : St Γ × Ghost Γ) (T) (g : Ghost Γ) :
    clear (note C x (moved C a s).1 T g) = clear (note C x s.1 T g) := by
  unfold note
  split
  · simp only [moved, movedUp]; cases s.1.1.seats _ _ <;> rfl
  all_goals rfl
theorem quiet_moved {s : St Γ × Ghost Γ} (hs : Seated C s.1) {a : Moves Γ} (ha : a ∈ fixing C s {k | Opening x s.1.1 k.1 k.2}) :
    quiet C Qa Qr x (moved C a s) = (quiet C Qa Qr x s).map fun r => (r.1, moved C a r.2) := by
  simp only [quiet, note_moved, lateFlat_eq, PMF.map_comp]
  refine (congrArg _ (maps_upper a (u := s.1.1) (t := s.1.2) hs s.2 x fun i id h => ha (i, id) h)).trans ?_
  rw [PMF.map_comp]
  refine bind_congr_support _ fun y hy => congrArg PMF.pure (Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) rfl))
  all_goals have hr : (y.1.1, y.1.2, y.2) ∈ (lateFlat C Qa Qr true true true x s.1).support := (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩
  · refine (movedUp_congr _ _ fun i id p' hp' => ⟨fun k => ?_, fun k => late_drifts a hs hr _ hp' k⟩).symm
    obtain ⟨p, hp, -⟩ := (late_after hs hr).1.back hp' (by omega)
    exact late_gains a hs hr hp
  · refine (movedLow_congr _ _ fun i id e => ?_).symm
    rcases hp' : y.1.2.seats i id with _ | p'
    · exact absurd (((hs.late hr).empty i id hp').1 2).1 e
    · obtain ⟨P, -, S⟩ := (hs.late hr).seat i id p' hp'
      exact late_drifts a hs hr _ hp' (by by_contra c; exact e (S.made₂.trans (if_neg c)))
theorem fixing_quiet {s : St Γ × Ghost Γ} (hs : Seated C s.1) {r : x.Ans × St Γ × Ghost Γ} (hr : r ∈ (quiet C Qa Qr x s).support) :
    fixing C r.2 (Opened r.2.1.1) = fixing C s (Opened s.1.1 ∪ {k | Opening x s.1.1 k.1 k.2}) := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rw [← late_opened hs hy]
  ext a
  refine forall₂_congr fun k ⟨p', hp', h⟩ => Eq.congr_left ((late_drifts a hs hy _ hp' (by omega)).trans ?_)
  refine drifts_note a _ _ _ fun _ _ _ e p hp c => ?_
  obtain ⟨q, hq, f⟩ := (late_after hs hy).1.back hp' (by omega)
  cases hp.symm.trans hq
  rcases f.opened h with h | ⟨_, _, _, e', -⟩
  · omega
  · cases e.symm.trans e'
theorem opened_moved (a : Moves Γ) (s : St Γ × Ghost Γ) : Opened (moved C a s).1.1 = Opened s.1.1 := Set.ext fun _ => mem_moved _ _
theorem opening_moved (a : Moves Γ) (s : St Γ × Ghost Γ) : Opening x (moved C a s).1.1 = Opening x s.1.1 :=
  funext₂ fun _ _ => propext (exists₃_congr fun _ _ _ => and_congr_right fun _ => mem_moved _ _)
theorem fixing_moved (a : Moves Γ) (s : St Γ × Ghost Γ) (I : Set (Party Γ.ρ × B32)) : fixing C (moved C a s) I = fixing C s I :=
  AddSubgroup.ext fun b => forall₂_congr fun _ _ => by rw [drifts_moved]; rfl
theorem quiet_commutes (x : Mid Γ) {s : St Γ × Ghost Γ} (hs : Seated C s.1) : ∃ G ≤ fixing C s (Opened s.1.1), ∀ a,
    (∀ r ∈ (quiet C Qa Qr x (moved C a s)).support, fixing C r.2 (Opened r.2.1.1) = G) ∧
      ∀ b ∈ G, quiet C Qa Qr x (moved C b (moved C a s)) = (quiet C Qa Qr x (moved C a s)).map fun r => (r.1, moved C b r.2) := by
  refine ⟨fixing C s (Opened s.1.1 ∪ {k | Opening x s.1.1 k.1 k.2}), fun a ha k hk => ha k (.inl hk), fun a => ⟨fun r hr => ?_, fun b hb => ?_⟩⟩
  · rw [fixing_quiet (hs.moved a) hr, fixing_moved, opened_moved, opening_moved]
  · refine quiet_moved (hs.moved a) ?_
    rw [fixing_moved, opening_moved]; exact fun k hk => hb k (.inr hk)

end Glaze.Game.Hybrid.Links
