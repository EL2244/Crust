import Graupel.Adaptive.Keygen.Proof.Plays.Store
/-! # The layer that plays all parties but h: a reply to a party other than h -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Draw Point View Reply Message Lists honest lead)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Release (Entry)
variable {T N : ℕ} {h : Party} {C : Finset Party} {loads : Table → Prop} {s : Run} {K : Party × Party → Key} {z : Solo}
  {y : Party → Point} {a pad : Moulin.F} {i : Party} (n : i ≠ h)
include n

/-- The message of a party other than h, and its state after the message. -/
theorem send_masked (l : h.val < T) {ι : ℕ} {v : View} (e : ι = 29 → v.list (y i) = v.list (s.given h i)) :
    (masked h s y K a).send T N C pad i ι v = ((s.send T N C pad i ι v).1, masked h (s.send T N C pad i ι v).2 y K a) := by
  refine Prod.ext ?_ ?_
  · unfold Run.send
    dsimp only
    rw [masked_draws, masked_held, masked_given, update_of_ne n, update_of_ne n, update_of_ne n]
    refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun m => ?_) fun _ => rfl
    rw [masked_list s y K a l (e m)]
  · have vow : ((masked h s y K a).send T N C pad i ι v).2.vow = update (s.send T N C pad i ι v).2.vow h a := by
      rw [send_vow, send_vow, masked_vow, masked_held, update_of_ne n]
      split_ifs
      exacts [update_comm n.symm .., rfl]
    show ({ masked h (s.send T N C pad i ι v).2 y K a with vow := ((masked h s y K a).send T N C pad i ι v).2.vow } : Run) = _
    rw [vow]; rfl
variable {t} {v' : View} {x : Reply} {O : Finset Party} (e : Takes t (s.view i) (s.round i) x v') (last : s.round i ≠ 31)
include e last
theorem note_masked : (masked h s y K a).note T N C i O x = masked h (s.note T N C i O x) y K a := by
  generalize s.round i = ι at e last
  cases e <;> first | rfl | omega | skip
  simp only [Run.note, masked, update_of_ne n, update_comm n]
omit last in
/-- The list of party i on its new view, once the layer has taken the list on the point from h. -/
theorem list_moved (safe : h ∈ honest N C) (p : s.Passes T N C loads i O (s.view i) v' (s.round i))
    (got : s.round i = 28 → ∀ v, s.sent h 28 = some v → v.list (y i) = v.list (s.given h i)) (m : s.round i + 1 = 29) :
    v'.list (y i) = v'.list ((s.note T N C i O x).given h i) := by
  have r : s.round i = 28 := by omega
  rw [note_given_other e s i O n.symm]
  rw [r] at e p
  rw [list_congr (v := v') (v' := s.view i) (by cases e; rfl)]
  exact got r _ (p.1 h safe)
omit last in
theorem Cover.moved (o : Cover h s y a) (safe : h ∈ honest N C) (p : s.Passes T N C loads i O (s.view i) v' (s.round i))
    (got : s.round i = 28 → ∀ v, s.sent h 28 = some v → v.list (y i) = v.list (s.given h i)) :
    Cover h (moved T N C pad s i O x v') y a := by
  refine ⟨o.share, fun m => o.early (by rwa [moved_sent n.symm] at m), fun j m => ?_, fun m => ?_, fun m => ?_⟩
  · by_cases q : j = i
    · subst q
      rw [send_view, send_given]
      exact list_moved n e safe p got (moved_round_self.symm.trans m)
    · rw [moved_view q, send_given, note_given_other e s i O n.symm]
      exact o.lists j ((moved_round q).symm.trans m)
  · rw [moved_vow (.inl n.symm)]
    exact o.vow (by rwa [moved_sent n.symm] at m)
  · rw [moved_vow (.inl n.symm), moved_view n.symm, send_held, note_held]
    exact o.vowed ((moved_round n.symm).symm.trans m)
theorem Sync.moved (o : Sync h s z) (order : Order N h s) : Sync h (moved T N C pad s i O x v') z := by
  refine ⟨?_, ?_, ?_, o.lift, ?_, fun ι m => ?_, ?_, fun v m => ?_⟩
  · rw [send_draws, note_draws]; exact o.draw
  · rw [send_held, note_held]; exact o.held
  · rw [send_given, note_given_other e s i O n.symm]; exact o.given
  · rw [send_handle, (note_handle e s i O last).1]; exact o.changed
  · rw [moved_sent n.symm]; exact o.sent ι m
  · rw [moved_round n.symm]; exact o.round
  · rw [moved_sent n.symm] at m
    obtain ⟨r, u, sent, vow, vals⟩ := o.last v m
    refine ⟨r, u, sent, by rw [moved_vow (.inl n.symm), send_held, note_held]; exact vow, fun j hj => (vals j hj).trans ?_⟩
    rw [send_own, note_own_other e s i O n.symm]
    refine ite_congr rfl (fun q => (moved_vow ?_).symm) fun _ => rfl
    by_contra bad
    obtain ⟨rfl, r'⟩ : j = i ∧ s.round i = 29 := by simpa using bad
    have := (order.closed v m).2 j q
    rw [order.unsent (by omega) (by omega)] at this
    cases this
omit n e last

theorem others : Others := by
  rintro T N h loads D E F c i x O pad fit n ⟨ω, s, g, l⟩ ⟨coins, own, C⟩ ⟨K, z, g', l'⟩ t o
  obtain ⟨y₀, K', a, run, cover₀⟩ := o.cover
  obtain rfl : C = fallen T N F g := o.fallen
  obtain rfl : own = masked h s y₀ K' a := run
  show Coupled (Alike (α := Option Message) T N h D F) 1 0 (lawWith (ro dist) (if i ∉ honest N (fallen T N F g) then
      pure (none, ω, s, g, l) else (fun y => (y.1.bind Sum.getLeft?, ω, y.2, stores g i y.1, l)) <$>
        s.step T N (fallen T N F g) loads i x O pad : Code (Option Message × Real T N D F)) t)
    (lawWith (ro dist) ((playing T N h F loads D (.reply i x O pad) ⟨coins, masked h s y₀ K' a, fallen T N F g⟩).serve
      (alone T N h F c) ((K, z, g', l') : Lone T N F)) t)
  rw [played_reply]
  dsimp only
  by_cases hi : i ∈ honest N (fallen T N F g)
  swap
  · rw [if_pos hi, if_pos hi]; exact Coupled.pure (.inr ⟨rfl, rfl, o⟩)
  obtain ⟨y, fetched, cover, got⟩ := fetch_eq (T := T) (N := N) (F := F) (c := c) (K := K') cover₀ o.sync i K g' l'
  rw [if_neg (not_not.2 hi), if_neg (not_not.2 hi), fetched, pure_bind, if_neg n]
  dsimp only at cover got ⊢
  have safe := lead_honest fit o.safe
  rcases e : (s.view i).take (s.round i) x with _ | p
  · rw [step_none O e, step_none (s := masked h s y K' a) O e, pure_bind]
    exact Coupled.pure (.inr ⟨rfl, rfl, o.covered cover⟩)
  rw [step_some O e, step_some (s := masked h s y K' a) O e, Functor.map_map, bind_map_left, lawWith_map, lawWith_seq,
    ← PMF.bind_pure_comp]
  refine Keygen.Whole.Mirror.bind_same _ fun r hr => ?_
  have takes := One.takes_of_mem e hr
  by_cases last : s.round i = 31
  · rw [last] at takes
    obtain ⟨same, handle, keys, rfl⟩ := takes.last
    obtain ⟨w, served, alike⟩ := store_alike (pad := pad) (loads := loads) (c := c) (K' := K') fit o hi cover last handle keys O r.2
    rw [comp_apply, same, served]
    exact Coupled.pure alike
  have iff := passes_iff (loads := loads) (K := K') fit o.safe cover O r.1 (i := i) (.inl n)
  by_cases p : s.Passes T N (fallen T N F g) loads i O (s.view i) r.1 (s.round i)
  · rw [comp_apply, after_send p last, after_send (s := masked h s y K' a) (iff.2 p) last, moved, moved, note_masked n takes last,
      masked_round, send_masked n fit.2.2 (list_moved n takes safe p got), finish, if_pos n]
    exact Coupled.pure (.inr ⟨rfl, rfl, o.safe, rfl, o.coins, o.record, o.order.moved takes last safe p,
      ⟨y, K', a, rfl, cover.moved n takes safe p got⟩, o.sync.moved n takes last o.order, o.games.moved takes last o.order hi⟩)
  · rw [comp_apply, after_fail p, after_fail (s := masked h s y K' a) (mt iff.1 p)]
    exact Coupled.pure (.inr ⟨rfl, rfl, tied_fail o cover takes.range (.inl rfl)⟩)
end Graupel.Adaptive.Keygen.Plays
