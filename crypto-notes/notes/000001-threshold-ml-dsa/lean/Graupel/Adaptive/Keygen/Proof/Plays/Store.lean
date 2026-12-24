import Graupel.Adaptive.Keygen.Proof.Plays.Base
/-! # The layer that plays all parties but h: a failed test, a message and a store of any honest party -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Draw Point View Reply Message Lists honest lead)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Release (Entry)
variable {T N : ℕ} {h : Party} {C : Finset Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}
  {pad : Moulin.F}

/-! ## A party stops or stores -/
/-- The state s with the round n for party i. -/
abbrev turned (s : Run) (i : Party) (n : ℕ) : Run := { s with round := update s.round i n }
section
variable {s : Run} {i : Party} {n : ℕ}
theorem turned_other {j : Party} (e : j ≠ i) : (turned s i n).round j = s.round j := update_of_ne e ..
theorem turned_ne {j : Party} {m : ℕ} (e : (turned s i n).round j = m) (l : m ≠ n) : j ≠ i := by
  rintro rfl; exact l (e.symm.trans (update_self ..))
theorem turned_view {j : Party} (e : j ≠ i) : (turned s i n).view j = s.view j := by
  unfold Run.view; rw [turned_other e]
variable (hn : n = 0 ∨ n = 32 ∧ i.val < N ∧ s.handle.isSome)
include hn
theorem Order.turned (o : Order N h s) : Order N h (turned s i n) := by
  have a : (29 : ℕ) ≠ n := by omega
  refine ⟨fun j ι v e => ?_, fun j e => o.listed j ((turned_other (turned_ne e a)).symm.trans e), o.closed, fun j e => ?_⟩
  · obtain ⟨r1, r2, r3⟩ := o.range j ι v e
    refine ⟨r1, r2, ?_⟩
    by_cases m : j = i
    · subst m; rw [show (Plays.turned s j n).round j = n from update_self ..]; omega
    · rwa [turned_other m]
  · by_cases m : j = i
    · subst m
      have : n = 32 := (update_self ..).symm.trans e
      exact (hn.resolve_left (by omega)).2
    · exact o.stored j ((turned_other m).symm.trans e)
theorem Cover.turned {y a} (o : Cover h s y a) : Cover h (turned s i n) y a := by
  refine ⟨o.share, o.early, fun j e => ?_, o.vow, fun e => ?_⟩ <;> have m := turned_ne e (by omega) <;> rw [turned_view m]
  exacts [o.lists j ((turned_other m).symm.trans e), o.vowed ((turned_other m).symm.trans e)]
theorem Sync.turned {z : Solo} (o : Sync h s z) : Sync h (turned s i n) z := by
  refine ⟨o.draw, o.held, o.given, o.lift, o.changed, o.sent, fun a b => ?_, o.last⟩
  have m : h ≠ i := by
    rintro rfl
    rw [show (Plays.turned s h n).round h = n from update_self ..] at a b
    omega
  rw [turned_other m] at a b ⊢
  exact o.round a b
end
variable {ω : Party → D.Ω} {s : Run} {g g' : Config (scheme F T N)} {l l' : List Entry} {k : Desk D} {K K' : Party × Party → Key}
  {z z' : Solo} {y : Party → Point} {a : Moulin.F} {i : Party}
theorem fallen_eq (e : g'.log = g.log) : fallen T N F g' = fallen T N F g := by unfold fallen; rw [e]
/-- The relation with other points in place of those of h. -/
theorem Tied.covered (o : Tied T N h D F (ω, s, g, l) k (K, z, g', l')) (cover : Cover h s y a) :
    Tied T N h D F (ω, s, g, l) { k with run := masked h s y K' a } (K, z, g', l') :=
  ⟨o.safe, o.fallen, o.coins, o.record, o.order, ⟨y, K', a, rfl, cover⟩, o.sync, o.games⟩
/-- A failed test. -/
theorem tied_fail (o : Tied T N h D F (ω, s, g, l) k (K, z, g', l')) (cover : Cover h s y a) (r : 22 ≤ s.round i ∧ s.round i ≤ 31)
    (e : z' = z ∨ i = h ∧ s.round h ≠ 31 ∧ z' = { z with round := 0 }) :
    Tied T N h D F (ω, turned s i 0, g, l) { k with run := turned (masked h s y K' a) i 0 } (K, z', g', l') := by
  have hn : (0 : ℕ) = 0 ∨ (0 : ℕ) = 32 ∧ i.val < N ∧ s.handle.isSome := .inl rfl
  have same (j) : (turned s i 0).round j = 32 ↔ s.round j = 32 := by
    by_cases m : j = i
    · subst m; rw [show (turned s j 0).round j = 0 from update_self ..]; omega
    · rw [turned_other m]
  refine ⟨o.safe, o.fallen, o.coins, o.record, o.order.turned hn, ⟨y, K', a, rfl, cover.turned hn⟩, ?_,
    o.games.log, fun j m => o.games.idle j (mt (same j).2 m), o.games.before, fun m => ?_⟩
  · rcases e with rfl | ⟨rfl, n, rfl⟩
    · exact o.sync.turned hn
    · have t := o.sync
      refine ⟨t.draw, t.held, t.given, t.lift, t.changed, t.sent, fun a _ => absurd (update_self ..) a, fun v e => ?_⟩
      have := (o.order.range i 31 v e).2.2
      dsimp only at this
      omega
  · obtain ⟨v, p, all⟩ := o.games.after m
    refine ⟨v, p, fun j hj => ⟨(all j hj).1, (all j hj).2.1, (all j hj).2.2.trans (if_congr (same j).symm rfl rfl)⟩⟩

/-! ## A party sends -/
/-- No party has stored while an honest party is before its last message. -/
theorem not_stored (o : Order N h s) (G : Games T N F s g K g') (hi : i ∈ honest N (fallen T N F g))
    (r : 22 ≤ s.round i ∧ s.round i ≤ 30) : s.handle = none := by
  by_contra e
  obtain ⟨v, -, all⟩ := G.after (Option.isSome_iff_ne_none.2 e)
  have := (o.range i 31 v (all i hi).1).2.2
  omega
section
variable {t} {v' : View} {x : Reply} {O : Finset Party}
/-- The state after party i has taken the reply x and sent on the view v'. -/
abbrev moved (T N : ℕ) (C : Finset Party) (pad : Moulin.F) (s : Run) (i : Party) (O : Finset Party) (x : Reply) (v' : View) : Run :=
  ((s.note T N C i O x).send T N C pad i (s.round i + 1) v').2
theorem moved_round_self : (moved T N C pad s i O x v').round i = s.round i + 1 := by simp
theorem moved_round {j : Party} (m : j ≠ i) : (moved T N C pad s i O x v').round j = s.round j := by simp [update_of_ne m]
theorem moved_sent {j : Party} (m : j ≠ i) : (moved T N C pad s i O x v').sent j = s.sent j := by simp [update_of_ne m]
theorem moved_sent_self (ι) : (moved T N C pad s i O x v').sent i ι = if ι = s.round i + 1 then some v' else s.sent i ι := by
  simp [update_apply]
theorem moved_view {j : Party} (m : j ≠ i) : (moved T N C pad s i O x v').view j = s.view j := by
  unfold Run.view; rw [moved_round m, moved_sent m]
theorem moved_vow {j : Party} (m : j ≠ i ∨ s.round i ≠ 29) : (moved T N C pad s i O x v').vow j = s.vow j := by
  rw [send_vow, note_vow]
  split_ifs with e
  · exact update_of_ne (m.resolve_right (by omega)) ..
  · rfl
theorem moved_isSome {j ι} (e : (s.sent j ι).isSome) : ((moved T N C pad s i O x v').sent j ι).isSome := by
  by_cases m : j = i
  · subst m; rw [moved_sent_self]; split_ifs; exacts [rfl, e]
  · rwa [moved_sent m]
/-- A party has not sent in a round that lies before it. -/
theorem Order.unsent (o : Order N h s) {ι : ℕ} (r : 22 ≤ s.round i) (r' : s.round i < ι) : s.sent i ι = none := by
  rcases e : s.sent i ι with _ | v
  · rfl
  · have := (o.range i ι v e).2.2; omega
variable (e : Takes t (s.view i) (s.round i) x v') (last : s.round i ≠ 31)
include e last
theorem Order.moved (o : Order N h s) (safe : h ∈ honest N C) (p : s.Passes T N C loads i O (s.view i) v' (s.round i)) :
    Order N h (moved T N C pad s i O x v') := by
  have r := e.range
  refine ⟨fun j ι v m => ?_, fun j m => ?_, fun v m => ?_, fun j m => ?_⟩
  · by_cases n : j = i
    · subst n
      rw [moved_sent_self] at m
      rw [moved_round_self]
      split_ifs at m with q
      · omega
      · have := o.range j ι v m; omega
    · rw [moved_sent n] at m; rw [moved_round n]; exact o.range j ι v m
  · refine moved_isSome ?_
    by_cases n : j = i
    · subst n
      rw [moved_round_self] at m
      rw [show s.round j = 28 by omega] at p
      rw [show s.sent h 28 = _ from p.1 h safe]; rfl
    · exact o.listed j ((moved_round n).symm.trans m)
  · by_cases n : h = i
    · subst n
      rw [moved_sent_self] at m
      split_ifs at m with q
      · have q : s.round h = 30 := by omega
        cases m
        rw [send_own]
        rw [q] at e p
        cases e
        rw [show (s.note T N C h O (.commits _)).own h = O from update_self ..]
        exact ⟨p.2.1, fun j hj => moved_isSome (p.2.2 j hj)⟩
      · rw [o.unsent r.1 (by omega)] at m; cases m
    · rw [moved_sent n] at m
      obtain ⟨a, b⟩ := o.closed v m
      rw [send_own, note_own_other e s i O n]
      exact ⟨a, fun j hj => moved_isSome (b j hj)⟩
  · have n : j ≠ i := by rintro rfl; rw [moved_round_self] at m; omega
    rw [send_handle, (note_handle e s i O last).1]
    exact o.stored j ((moved_round n).symm.trans m)
theorem Games.moved (o : Order N h s) (G : Games T N F s g K g') (hi : i ∈ honest N (fallen T N F g)) :
    Games T N F (moved T N C pad s i O x v') g K g' := by
  have r := e.range
  have none := not_stored o G hi ⟨r.1, by omega⟩
  refine ⟨G.log, fun j m => G.idle j ?_, fun _ => ?_, fun m => ?_⟩
  · by_cases n : j = i
    · subst n; omega
    · rwa [moved_round n] at m
  · rw [send_keys, (note_handle e s i O last).2]; exact G.before none
  · rw [send_handle, (note_handle e s i O last).1, none] at m; cases m
end

/-! ## The three results of a step -/
section
variable {x : Reply} {O : Finset Party} {v' : View}
theorem after_fail (p : ¬ s.Passes T N C loads i O (s.view i) v' (s.round i)) : after T N C loads pad s i x O v' = (none, turned s i 0) :=
  if_pos p
theorem after_store (p : s.Passes T N C loads i O (s.view i) v' (s.round i)) (r : s.round i = 31) : after T N C loads pad s i x O v' =
    (some (.inr ((s.note T N C i O x).secrets T N i v')), turned (s.note T N C i O x) i 32) := (if_neg (not_not.2 p)).trans (if_pos r)
theorem after_send (p : s.Passes T N C loads i O (s.view i) v' (s.round i)) (r : s.round i ≠ 31) : after T N C loads pad s i x O v' =
    (some (.inl ((s.note T N C i O x).send T N C pad i (s.round i + 1) v').1), moved T N C pad s i O x v') :=
  (if_neg (not_not.2 p)).trans (if_neg r)
end

/-! ## A party stores -/
theorem stores_self (p : Secrets) : (stores g i (some (.inr p))).state i = holding p := update_self ..
theorem stores_other {j : Party} (n : j ≠ i) (p : Secrets) : (stores g i (some (.inr p))).state j = g.state j := update_of_ne n ..
theorem turned_self (n : ℕ) : (turned s i n).round i = n := update_self ..
theorem pair_mem (j k : Party) : min j k ∈ C ∨ max j k ∈ C ↔ j ∈ C ∨ k ∈ C := by
  rcases le_total j k with e | e
  · rw [min_eq_left e, max_eq_right e]
  · rw [min_eq_right e, max_eq_left e, or_comm]
/-- Once a party passes its last test, the game with one party takes the change. -/
theorem ready (fit : Fit T N h) (safe : h ∉ C) (o : Order N h s) (t : Sync h s z) (none : s.handle = none) {O v}
    (p : s.Passes T N C loads i O v v 31) : z.Ready N h ∧ z.view.table = v.table := by
  obtain ⟨echo, own, sum⟩ := p
  have hh := lead_honest fit safe
  obtain ⟨r, x, sent, vow, vals⟩ := t.last v (echo h hh)
  obtain ⟨mine, -⟩ := o.closed v (echo h hh)
  have view : z.view = { v with commits := x } := by unfold Solo.view; rw [r, sent]; rfl
  refine ⟨⟨by rw [t.changed, none]; nofun, r, ?_⟩, by rw [view]⟩
  have m : h ∈ ({j | j.val < N} : Finset Party) := mem_filter.2 ⟨mem_univ _, (mem_honest.1 hh).1⟩
  rw [← own h hh, ← add_sum_erase _ _ m, if_pos mine, vow, add_assoc] at sum
  rw [view, t.held]
  refine Eq.trans (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (sum_congr ?_ fun j hj => vals j (ne_of_mem_erase hj)))) sum
  ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, and_comm]
/-- The reply to round 31, at any honest party. -/
theorem store_alike (fit : Fit T N h) (o : Tied T N h D F (ω, s, g, l) k (K, z, g', l')) (hi : i ∈ honest N (fallen T N F g))
    (cover : Cover h s y a) (r : s.round i = 31) (handle keys O) (t : Answers) :
    let u := after T N (fallen T N F g) loads pad s i (.store handle keys) O (s.view i)
    ∃ w, (finish T N h F (masked h s y K' a) i (.store handle keys) O
        (after T N (fallen T N F g) loads pad (masked h s y K' a) i (.store handle keys) O (s.view i))).serve (alone T N h F c) (K, z, g', l') =
          pure w ∧
      Alike T N h D F ((u.1.bind Sum.getLeft?, ω, u.2, stores g i u.1, l), t) (((w.1.1, { k with run := w.1.2 }), w.2), t) := by
  intro u
  have iff := passes_iff (loads := loads) (K := K') fit o.safe cover O (s.view i) (i := i) (.inr (by omega))
  by_cases p : s.Passes T N (fallen T N F g) loads i O (s.view i) (s.view i) (s.round i)
  swap
  · refine ⟨((none, turned (masked h s y K' a) i 0), K, z, g', l'), ?_, .inr ?_⟩
    · rw [after_fail (s := masked h s y K' a) (mt iff.1 p)]; rfl
    · rw [show u = _ from after_fail p]
      exact ⟨rfl, rfl, tied_fail o cover (by omega) (.inl rfl)⟩
  rw [after_store (s := masked h s y K' a) (iff.2 p) r, show u = _ from after_store p r, finish]
  have small := (mem_honest.1 hi).1
  rw [r] at p
  rcases e : s.handle with _ | d
  · obtain ⟨go, table⟩ := ready fit o.safe o.order o.sync e p
    let s₀ : Run := { s with
      handle := some handle, keys := fun q => if q.1 ∈ fallen T N F g ∨ q.2 ∈ fallen T N F g then keys q else s.keys q }
    let K₀ : Party × Party → Key := fun q => if q.1 ∈ fallen T N F g ∨ q.2 ∈ fallen T N F g then keys q else K' q
    have n₁ : s.note T N (fallen T N F g) i O (.store handle keys) = s₀ := if_neg (by rw [e]; nofun)
    have n₂ : (masked h s y K' a).note T N (fallen T N F g) i O (.store handle keys) = masked h s₀ y K₀ a :=
      if_neg (by rw [masked_handle, e]; nofun)
    have hn : (32 : ℕ) = 0 ∨ (32 : ℕ) = 32 ∧ i.val < N ∧ s₀.handle.isSome := .inr ⟨rfl, small, rfl⟩
    rw [n₁, n₂, if_neg (by rw [masked_handle, e]; nofun), serve_map, serve_change, if_pos go]
    refine ⟨_, rfl, .inr ⟨rfl, rfl, o.safe, o.fallen, o.coins, o.record, Order.turned hn ?_,
      ⟨y, K₀, a, rfl, Cover.turned hn ⟨cover.share, cover.early, cover.lists, cover.vow, cover.vowed⟩⟩, Sync.turned hn ?_, ?_, fun j m => ?_, nofun, fun _ => ?_⟩⟩
    · exact ⟨o.order.range, o.order.listed, o.order.closed, fun j m => ⟨(o.order.stored j m).1, rfl⟩⟩
    · have t := o.sync
      exact ⟨t.draw, t.held, t.given, t.lift, rfl, t.sent, t.round, t.last⟩
    · show ({ g'.log with pub := z.view.table } : Log _) = { g.log with pub := (s.view i).table }
      rw [table, show g'.log = g.log from o.games.log]
    · have n : j ≠ i := by rintro rfl; exact m (update_self ..)
      exact (update_of_ne n ..).trans (o.games.idle j (by rwa [turned_other n] at m))
    · refine ⟨s.view i, rfl, fun j hj => ?_⟩
      have seat : (z.seated T N F K ⟨handle, K₀, fun j => ((masked h s₀ y K₀ a).secrets T N j (s.view i)).share⟩ g').state j =
          holding (s₀.secrets T N j (s.view i)) := by
        refine congrArg holding ?_
        have share := masked_share (N := N) s₀ y K₀ a fit.2.2 (cover.share j) (s.view i)
        have point : z.point j = s.given h j := by rw [Solo.point, o.sync.lift, o.sync.given]; exact add_zero _
        rw [table, point, fallen_eq o.games.log]
        refine congr (congrArg _ share.symm) (funext fun k => ?_)
        show _ = if _ then _ else _
        rw [(o.games.before e).1]
        by_cases m : j ∈ fallen T N F g ∨ k ∈ fallen T N F g
        · rw [if_pos m, if_pos ((pair_mem j k).2 m)]; exact if_pos ((pair_mem j k).2 m)
        · rw [if_neg m, if_neg (mt (pair_mem j k).1 m)]
      refine ⟨p.1 j hj, congrArg (·.1.secrets) seat, seat.trans ?_⟩
      by_cases n : j = i
      · subst n; exact ((if_pos (turned_self (s := s₀) 32)).trans (stores_self _)).symm
      · refine (if_neg fun m => ?_).symm
        have := (o.order.stored j ((turned_other n).symm.trans m)).2
        rw [show s.handle = none from e] at this; cases this
  · have some : s.handle.isSome := by rw [e]; rfl
    have n₁ : s.note T N (fallen T N F g) i O (.store handle keys) = s := if_pos some
    have n₂ : (masked h s y K' a).note T N (fallen T N F g) i O (.store handle keys) = masked h s y K' a := if_pos some
    have hn : (32 : ℕ) = 0 ∨ (32 : ℕ) = 32 ∧ i.val < N ∧ s.handle.isSome := .inr ⟨rfl, small, some⟩
    obtain ⟨v, pub, all⟩ := o.games.after some
    obtain rfl : s.view i = v := Option.some.inj ((p.1 i hi).symm.trans (all i hi).1)
    rw [n₁, n₂, if_pos (show (masked h s y K' a).handle.isSome from some)]
    refine ⟨_, rfl, .inr ⟨rfl, rfl, o.safe, o.fallen, o.coins, o.record, o.order.turned hn,
      ⟨y, K', a, rfl, cover.turned hn⟩, o.sync.turned hn, ?_, fun j m => ?_, fun m => ?_, fun _ => ⟨s.view i, rfl, fun j hj => ?_⟩⟩⟩
    · show g'.log = { g.log with pub := (s.view i).table }
      rw [← pub]; exact o.games.log
    · have n : j ≠ i := by rintro rfl; exact m (update_self ..)
      exact (update_of_ne n ..).trans (o.games.idle j (by rwa [turned_other n] at m))
    · rw [show s.handle = none from m] at some; cases some
    · refine ⟨(all j hj).1, (all j hj).2.1, (all j hj).2.2.trans ?_⟩
      by_cases n : j = i
      · subst n
        exact (if_neg (show ¬ s.round j = 32 by omega)).trans ((if_pos (turned_self (s := s) 32)).trans (stores_self _)).symm
      · exact if_congr (by rw [turned_other n]) (update_of_ne n ..).symm rfl
end Graupel.Adaptive.Keygen.Plays
