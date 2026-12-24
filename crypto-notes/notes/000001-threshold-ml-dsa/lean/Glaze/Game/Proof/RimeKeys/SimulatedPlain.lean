import Glaze.Game.Proof.RimeKeys.SimulatedRel
/-! # The calls up to round 3 -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (Offer OnOffer moveAt offering shifting begun₃ begun early Drawn Early Unweighted)
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Simulating (Side reset Plain corrupts step_reset step_notes corrupt_eq started_iff allows_iff verdict_eq answer_step)
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j i : Party Γ.ρ} {n : Numbers} {Qr run : ℕ} {runs : Party Γ.ρ → ℕ}
  {X : Fin R → Made Γ.ρ} {m m' : Mach Γ R} {g : Plays Γ R} {κ : Keys Γ} {r : Fin R}

theorem turn_hash (z) : Turn test C j n Qr runs X (.hash z) := fun m κ g h k a => by
  rw [machine_of test a]; exact .ask z fun r => .ret (.inr ⟨rfl, ⟨κ, rfl, k⟩, h⟩)
theorem turn_ora (z) : Turn test C j n Qr runs X (.ora z) := fun m κ g h k a => by
  rw [machine_of test a]; exact of_low h (read_side none z k g)
theorem turn_ask (c) {x : Ask₇ Γ} (hx : ¬ x matches .coins ..) : Turn test C j n Qr runs X (.ask c x) := fun m κ g h k a => by
  rw [machine_of test a]
  cases x with
  | sign x => exact of_low h (sign_side c x k g)
  | check l x => exact of_low h (check_side c l x k g)
  | key salt l => exact of_low h (key_side a.1 salt l k g)
  | coins => exact (hx rfl).elim
theorem turn_read (z) : Turn test C j n Qr runs X (.act i run (.ora z)) := fun m κ g h k a => by
  rw [machine_of test a]
  simp only [feign, pretend₇, operate₇, ora₇, serve_map, serve_call, Functor.map_map, update_eq_self]
  have := of_low (n := n) (Qr := Qr) h (read_side (some i) z k g)
  rwa [serve_map] at this
theorem turn_sign (x) : Turn test C j n Qr runs X (.act i run (.sign x)) := fun m κ g h k a => by
  rw [machine_of test a]
  simp only [feign, pretend₇, operate₇, ask₇, serve_map, serve_call, Functor.map_map, update_eq_self]
  have := of_low (n := n) (Qr := Qr) h (sign_side (some i) x k g)
  rwa [serve_map] at this
theorem turn_check (l x) : Turn test C j n Qr runs X (.act i run (.check l x)) := fun m κ g h k a => by
  rw [machine_of test a]
  simp only [feign, pretend₇, operate₇, ask₇, serve_map, serve_call, Functor.map_map, update_eq_self]
  have := of_low (n := n) (Qr := Qr) h (check_side (some i) l x k g)
  rwa [serve_map] at this

/-! ## Coins -/
theorem secs_put (p) (c op : B32) : update (secs m) p { coin := c, op } = fun q => { coin := update m.coin p c q, op := update m.op p op q } :=
  funext fun q => by simp only [update_apply]; split <;> rfl
theorem Ties.toss (h : Ties C j X m g) (free : m.sent (i, run) = none) (c t d) :
    Ties C j X { m with coin := c, tosses := t, sent := update m.sent (i, run) (some d) } g :=
  { h with
    owner := fun v l k e => ⟨by simp only [update_apply]; split; exacts [nofun, (h.owner v l k e).1], (h.owner v l k e).2⟩
    fresh := fun p e => h.fresh p (by simp only [update_apply] at e; split at e; exacts [(nomatch e), e])
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }
theorem turn_toss : Turn test C j n Qr runs X (.act i run .toss) := fun m κ g h k a => by
  rw [machine_of test a]
  simp only [answer, Mach.before, feign, pretend₇, show 2 ≤ 4 by decide, true_and]
  split
  · exact .both _ fun d _ => .ret (.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, k⟩, h.toss a.2.2 ..⟩)
  · simp only [operate₇, ora₇, serve_seq, serve_sample, serve_map, serve_call, _root_.map_bind, _root_.bind_map_left, Functor.map_map]
    refine .both _ fun c _ => (read_side (m := { m with coin := update m.coin (i, run) c }) (some i) (.coin i c) k g).map ?_
    rintro ⟨d, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, ⟨κ', rfl, k'⟩, rfl, T, s, b, rfl, f⟩
    refine .inr ⟨rfl, ⟨κ', Prod.ext ((secs_put ..).trans ?_) rfl, k'⟩, (h.frame ⟨T, s, b, rfl, f⟩).toss a.2.2 ..⟩
    rw [← h.fresh _ a.2.2, update_eq_self]; rfl
theorem Ties.owned (h : Ties C j X m g) {v} (sent : m.sent (i, run) ≠ none) (new : ∀ v', m.owner (v', i) ≠ some run) (free : m.owner (v, i) = none) :
    Ties C j X { m with owner := update m.owner (v, i) (some run) } g := by
  have old {p k} (e : m.owner p = some k) : update m.owner (v, i) (some run) p = some k :=
    (update_of_ne (by rintro rfl; exact nomatch e.symm.trans free) ..).trans e
  exact { h with
    number := fun v' r e => let ⟨x, y, z, w⟩ := h.number v' r e
      ⟨x, y, by obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 z; simp [old e], w⟩
    owner := fun v' l k e => by
      simp only [update_apply] at e ⊢
      split at e
      · next c =>
        cases c; cases e
        exact ⟨sent, fun w e => by split at e; exacts [by simp_all, (new w e).elim]⟩
      · refine ⟨(h.owner v' l k e).1, fun w e' => ?_⟩
        split at e'
        · next c => cases c; cases e'; exact (new _ e).elim
        · exact (h.owner v' l k e).2 w e'
    made := fun v' l t y e => let ⟨r, k, x, z, w⟩ := h.made v' l t y e; ⟨r, k, x, old z, w⟩
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }
theorem Ties.numbered (h : Ties C j X m g) {v} (free : m.number v = none) (own : m.owner (v, j) ≠ none) (hr : r = m.count) {coins salt}
    (c : Clean m v coins (X r).1.1 salt) : Ties C j X { m with
      count := m.count + 1, number := update m.number v (some r), coins := update m.coins v coins
      table := update (update m.table (.salt v coins) (some (salt, (X r).1.1))) (.matrix (X r).1.1) (some (X r).1.2)
      board := { m.board with keys := fun z => if z.1 = salt ∧ z.2.1 ≤ z.2.2 then some ((X r).2.2 z.2.1 z.2.2) else m.board.keys z } } g := by
  have ne {v' r'} (e : m.number v' = some r') : v' ≠ v := by rintro rfl; exact nomatch e.symm.trans free
  have old {v' r'} (e : m.number v' = some r') : update m.number v (some r) v' = some r' := (update_of_ne (ne e) ..).trans e
  have back {v' r' r''} (e : m.number v' = some r') (e' : update m.number v (some r) v' = some r'') : m.number v' = some r'' :=
    (update_of_ne (ne e) ..).symm.trans e'
  have l := Lasts.put (T := m.table) (.inl c.1) (some (salt, (X r).1.1))
  have l' := Lasts.put (T := update m.table (.salt v coins) (some (salt, (X r).1.1))) (z := .matrix (X r).1.1)
    (.inl (by rw [update_of_ne (by simp)]; exact c.2.1)) (some (X r).1.2)
  have keep {v' r' x s} (e : m.number v' = some r') (p : Planted m v' x s) : Planted { m with
      count := m.count + 1, number := update m.number v (some r), coins := update m.coins v coins
      table := update (update m.table (.salt v coins) (some (salt, (X r).1.1))) (.matrix (X r).1.1) (some (X r).1.2)
      board := { m.board with keys := fun z => if z.1 = salt ∧ z.2.1 ≤ z.2.2 then some ((X r).2.2 z.2.1 z.2.2) else m.board.keys z } } v' x s := by
    refine ⟨?_, l'.2 _ _ (l.2 _ _ p.2.1), fun a b le => (if_neg ?_).trans (p.2.2 a b le)⟩
    · show update _ _ _ (Ora₇.salt v' (update m.coins v coins v')) = _
      rw [update_of_ne (ne e)]; exact l'.1 _ _ _ (l.1 _ _ _ p.1)
    · rintro ⟨rfl, -⟩; exact nomatch (p.2.2 a b le).symm.trans (c.2.2 a b)
  exact { h with
    number := fun v' r' e => by
      by_cases a : v' = v
      · subst a; cases (update_self ..).symm.trans e
        refine ⟨by simp only [hr]; omega, fun w e => by_contra fun ne => ?_, own, salt, ?_, by dsimp only; exact update_self .., fun a b le => if_pos ⟨rfl, le⟩⟩
        · have := (h.number w _ ((update_of_ne ne ..).symm.trans e)).1; omega
        · show update _ _ _ (Ora₇.salt v' (update m.coins v' coins v')) = _
          rw [update_self, update_of_ne (by simp), update_self]
      · replace e := (update_of_ne a ..).symm.trans e
        obtain ⟨x, y, z, s, w⟩ := h.number v' r' e
        refine ⟨Nat.lt_succ_of_lt x, fun w e => y w ?_, z, s, keep e w⟩
        simp only [update_apply] at e; split at e
        · cases e; omega
        · exact e
    made := fun v' l t y e => let ⟨r', k, a, b, c, d, f⟩ := h.made v' l t y e; ⟨r', k, old a, b, c, keep a d, f⟩
    boxes := fun l x s e => let ⟨a, r', b, c, d⟩ := h.boxes l x s e; ⟨a, r', old b, c, keep b d⟩
    free := fun r' e => let ⟨v', y, z⟩ := h.free r' e; ⟨v', old y, z⟩
    opened := fun v' r' a e b => by
      obtain ⟨t, y, d⟩ := h.shown _ _ a
      obtain ⟨_, _, d, -⟩ := h.made _ _ _ _ d
      exact h.opened v' r' a (back d e) b
    tied := fun x r' e e' => by
      obtain ⟨_, _, a, -⟩ := h.game e
      obtain ⟨c, y, z⟩ := h.tied x r' e (back a e')
      exact ⟨c, y, { z with }⟩ }
theorem turn_coin (v) : Turn test C j n Qr runs X (.act i run (.coin v)) := fun m κ g h k a => by
  have sent : m.sent (i, run) ≠ none := by rw [a.2.1]; nofun
  rw [machine_of test a]
  by_cases e : i = j
  · subst e
    have lt := a.2.2.2.2 rfl
    simp only [Mach.before, answer_coin, show 2 ≤ 4 by decide, if_true, feign, pretend₇, serve_map, serve_seq, serve_sample, _root_.map_bind,
      _root_.bind_map_left]
    refine .both _ fun c _ => ?_
    rw [numbering, dif_pos (by exact lt), dif_pos (by exact lt)]
    refine .both _ fun salt _ => .ret ?_
    by_cases cl : Clean (m.write (.coin i c) (v i).digest) v (coinsOf i (m.write (.coin i c) (v i).digest).table v c) (X ⟨m.count, lt⟩).1.1 salt
    swap; · exact .inl (.inr cl)
    have free : m.number v = none := by
      cases b : m.number v; exacts [rfl, ((h.number _ _ b).2.2.1 a.2.2.2.1).elim]
    have := ((h.write (z := .coin i c) rfl (v i).digest).owned sent a.2.2.1 a.2.2.2.1).numbered (r := ⟨m.count, lt⟩) free (by simp) rfl cl
    refine .inr ⟨rfl, ⟨_, Prod.ext (update_eq_self ..) rfl, fun s y z le w => ?_⟩, { this with tied := fun x r e e' => let ⟨c, y, z⟩ := this.tied x r e e'; ⟨c, y, { z with }⟩ }⟩
    show (if s = salt then _ else _) = if s = salt ∧ y ≤ z then _ else _
    by_cases b : s = salt
    · rw [if_pos b, if_pos ⟨b, le⟩]
      by_cases d : y ∈ C
      · simp [shown, early, d, le, Made.drawn]; rfl
      · simp [shown, early, d, w.resolve_left d, le, Made.drawn]; rfl
    · rw [if_neg b, if_neg fun d => b d.1]; exact k s y z le w
  · simp only [answer, Mach.before, feign, pretend₇, if_neg e]
    exact .ret (.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, k⟩, h.owned sent a.2.2.1 a.2.2.2.1⟩)

/-! ## Round 3 -/
theorem front_hit {t x s} (p : Planted m (t.step 1) x s) (salt A) : front t salt A m =
    pure ({ m with seed := update m.seed (t.step 1) (s, x.1) }.halt (salt ≠ s ∨ A ≠ x.1.2)) := by
  simp only [front, Mach.read, p.1, p.2.1, Option.elim_some, pure_bind, map_pure]
theorem Ties.hid (h : Ties C j X m g) {t : Trail Γ.ρ} (own : m.owner (t.step 1, i) = some run) (free : m.made (t.step 1, i) = none)
    (hr : m.number (t.step 1) = some r) {s} (pl : Planted m (t.step 1) (X r) s) (p op) {y} (hp : y ≠ none → (X r).2.1 i = some p) (b) :
    Ties C j X { m with
      seed := update m.seed (t.step 1) (s, (X r).1), piece := update m.piece (i, run) p, op := update m.op (i, run) op
      made := update m.made (t.step 1, i) (some (t, y)), stop := b } g :=
  { h with
    fresh := fun q e => (update_of_ne (by rintro rfl; exact (h.owner _ _ _ own).1 e) ..).trans (h.fresh q e)
    made := fun v l t' y' e => by
      by_cases c : (v, l) = (t.step 1, i)
      · cases c; cases (update_self ..).symm.trans e
        exact ⟨r, run, hr, own, by simp only [update_self], by simp only [update_self]; exact pl, by simpa only [update_self] using hp⟩
      · obtain ⟨r', k, a, o, d, f, u⟩ := h.made v l t' y' ((update_of_ne c ..).symm.trans e)
        have : (l, k) ≠ (i, run) := by rintro ⟨⟩; exact c (by rw [(h.owner _ _ _ own).2 v o])
        refine ⟨r', k, a, o, ?_, ?_, by simpa only [update_of_ne this] using u⟩ <;> simp only [update_apply] <;> split
        · next b => subst b; cases hr.symm.trans a; rfl
        · exact d
        · next b => subst b; cases hr.symm.trans a; exact pl
        · exact f
    shown := fun v l e => let ⟨t', y', z⟩ := h.shown v l e
      ⟨t', y', (update_of_ne (by rintro ⟨⟩; exact nomatch z.symm.trans free) ..).trans z⟩
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }
theorem turn_hide (t salt A) : Turn test C j n Qr runs X (.act i run (.hide t salt A)) := fun m κ g h k a => by
  obtain ⟨-, own, hn, free, -⟩ := id a
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨-, -, -, s, pl⟩ := h.number _ r hr
  rw [machine_of test a]
  simp only [Mach.before, answer_hide, front_hit pl, pure_bind, show 3 ≤ 4 by decide, if_true, Mach.halt, feign, pretend₇,
    show (lab m κ).number = m.number from rfl, hr, Option.bind_some, shown]
  by_cases e : i = j
  · subst e
    rw [update_self]
    cases hp : (X r).2.1 i with
    | none => exact .ret (.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, k⟩, by
        simpa only [update_eq_self, Mach.after] using h.hid own free hr pl (m.piece (i, run)) (m.op (i, run)) (y := none) (fun e => (e rfl).elim) _⟩)
    | some p =>
      simp only [Option.map_some, Option.elim_some, cover, show 2 ≤ 4 by decide, and_self, if_true]
      exact .both _ fun y _ => .ret (.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, k⟩, by
        simpa only [update_eq_self, Mach.after] using h.hid own free hr pl p (m.op (i, run)) (y := some y) (fun _ => hp) _⟩)
  · rw [update_of_ne e]
    cases hp : (X r).2.1 i with
    | none => exact .ret (.inr ⟨rfl, ⟨κ, Prod.ext (update_eq_self ..) rfl, k⟩, by
        simpa only [update_eq_self, Mach.after] using h.hid own free hr pl (m.piece (i, run)) (m.op (i, run)) (y := none) (fun e => (e rfl).elim) _⟩)
    | some p =>
      simp only [Option.elim_some, cover, e, and_false, if_false, serve_seq, serve_sample, serve_map, _root_.map_bind, _root_.bind_map_left,
        Functor.map_map]
      refine .both _ fun op _ => (read_side (κ := κ) (some i) (.pad t i op) (by exact k) g).map ?_
      rintro ⟨d, _⟩ ⟨⟨_, _⟩, _⟩ ⟨rfl, ⟨κ', rfl, k'⟩, rfl, T, s', b, rfl, f⟩
      refine .inr ⟨rfl, ⟨κ', Prod.ext ((secs_put ..).trans ?_) rfl, k'⟩, (h.hid own free hr pl p op (fun _ => hp) _).frame ⟨T, s', b, rfl, f⟩⟩
      rw [show (secs m (i, run)).coin = m.coin (i, run) from rfl, update_eq_self]; rfl

end Glaze.Game.RimeKeys.Plant.Simulating
