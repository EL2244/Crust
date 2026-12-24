import Glaze.Finer.Game.Proof.Generated.PlantSimulatedViews
-- A copy of `Glaze.Game.Proof.Generated.PlantSimulatedKeys` for cells of 11 bits and more signers.
/-! # Openings, and moves under a named key -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Simulating
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Writing
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ}
  {m m' : Mach Γ R} {g : Plays Γ R} {i : Party Γ.ρ} {run : ℕ} {r : Fin R}

/-! ## Moves under a named key -/
theorem move_serve {c} (e : g r = some c) (y : Move (scheme₃ Γ)) : (moveAt r (.inl y)).serve (offers test C n Qr X) g =
    (fun a => (a.1, update g r (some a.2))) <$> (model₃ Γ n.Qa n.Qs Qr).answer y c := by
  rw [moveAt, serve_call]
  show (fun a => (a.1, update g r a.2)) <$> shifting (model₃ Γ n.Qa n.Qs Qr) C (begun₃ (X r).1) (.inl y) (g r) = _
  rw [e]; exact Functor.map_map ..
theorem Ties.moved (h : Ties test C X m g) {x} (nm : Named C m x) (hr : m.number x.first = some r) {B K L}
    (off : ∀ y ≠ x, B y = m.board.coins y ∧ L y = m.logs y ∧ ∀ l, K l y = m.keys l y) (dom : ∀ l, K l x ≠ none ↔ m.keys l x ≠ none)
    (plain : Plain (L x)) {c} (fit : Match C { m with board := { m.board with coins := B }, keys := K, logs := L } x (X r).1 c) :
    Ties test C X { m with board := { m.board with coins := B }, keys := K, logs := L } (update g r (some c)) :=
  { h with
    idle := fun y e => by
      have : y ≠ x := by rintro rfl; obtain ⟨p, b, -⟩ := nm; exact nomatch b.symm.trans e
      exact ⟨(off y this).2.1.trans (h.idle y e).1, (off y this).1.trans (h.idle y e).2⟩
    keys := fun l y => by
      have : K l y ≠ none ↔ m.keys l y ≠ none := by
        by_cases b : y = x; exacts [b ▸ dom l, by rw [(off y b).2.2]]
      exact ⟨(h.keys l y).1.trans this.symm, fun e => (h.keys l y).2 (this.1 e)⟩
    plain := fun y => by
      by_cases b : y = x; exacts [b ▸ plain, by simpa only [(off y b).2.1] using h.plain y]
    free := fun r' e => by
      by_cases b : r' = r
      · obtain ⟨p, a, -⟩ := nm; exact ⟨_, b ▸ hr, by rw [a]; nofun⟩
      · exact h.free r' (by rwa [update_of_ne b] at e)
    tied := fun y r' e e' => by
      by_cases b : r' = r
      · subst b; cases nm.unique e ((h.number _ _ hr).2.1 _ e'); exact ⟨c, update_self .., fit⟩
      · have : y ≠ x := by rintro rfl; exact b (Option.some.inj (e'.symm.trans hr))
        obtain ⟨c', a, z⟩ := h.tied y r' e e'
        exact ⟨c', (update_of_ne b ..).trans a, z.pub, z.events.trans (by simp only [(off y this).2.1]), z.shared.trans (off y this).1.symm,
          fun l hl => by simpa only [(off y this).2.2] using z.state l hl⟩ }
theorem ask_coins {x} (k : m.board.Certified x) (c y) : m.ask C c (.coins x y) = (fun r => (r.1, { m with board :=
    { m.board with coins := update m.board.coins x r.2 } })) <$> sample (ideal₂ (· ∈ C) c y.1 (m.board.coins x)) := by
  rw [Mach.ask, board, if_pos k]; rfl
theorem turn_coins (hi : i ∉ C) (c x y) : Turn test C n Qr R₀ X (.ask c (.coins x y)) := fun m g h a => by
  rw [machine_of test a]
  by_cases k : m.board.Certified x
  · have nm := h.named hi (a.2 k)
    obtain ⟨r, w, hr, e, z⟩ := h.game hi nm
    have bad := corrupt_eq (h.plain x) z.events
    simp only [feign, below₅, if_pos (show (lab m).board.Certified x from k), show (lab m).number x.first = some r from hr, serve_map, serve_seq,
      move_serve e, Model.answer, bad, if_pos a.1, answer, Mach.before, ask_coins k, z.shared]
    refine .both _ fun b _ => .ret (.inr ⟨rfl, rfl, ?_⟩)
    exact h.moved nm hr (K := m.keys) (L := m.logs) (fun y e => ⟨update_of_ne e .., rfl, fun _ => rfl⟩) (fun _ => .rfl) (h.plain x)
      ⟨z.pub, z.events, (update_self x b.2 m.board.coins).symm, z.state⟩
  · simp only [feign, below₅, if_neg (show ¬ (lab m).board.Certified x from k), board]
    show Side _ (_ <$> m.ask C c (.coins x y)) _
    rw [Mach.ask, board, if_neg k]
    exact .both _ fun b _ => .ret (.inr ⟨rfl, rfl, h⟩)
theorem answer_step (u : Unweighted Γ.Δ) {w : Config (scheme₃ Γ)} {y d s} (bad : w.log.Corrupt = (· ∈ C)) (st : w.state i = reset d s)
    (go : i ∉ C ∧ (model₃ Γ n.Qa n.Qs Qr).allows w.log i run y ∧ (y.isLeft → ∀ t, ¬ w.log.Started i run t)) :
    (model₃ Γ n.Qa n.Qs Qr).answer (.step i run y) w = sample (pure ()) >>= fun _ => (fun r => (some (r.1.1.1, []),
      ⟨w.log.add (.step i run y r.1.1.1 []), update w.state i (reset d r.1.2), r.2⟩)) <$>
      ((scheme₃ Γ).step i run y () s).serve ((scheme₃ Γ).link (· ∈ C) i) w.shared := by
  rw [Model.answer, bad, if_pos go, st]
  refine congrArg _ (funext fun _ => ?_)
  rw [step_reset u, step_notes, serve_map, serve_map, _root_.bind_map_left, _root_.bind_map_left, Functor.map_map, ← bind_pure_comp]
  refine congrArg _ (funext fun a => congrArg Prog.ret ?_)
  congr!
theorem session_side {α : Type} {x} (k : m.board.Certified x) (p : Calls₃ Γ α) (v) :
    Side (fun a b => a.1 = b.1 ∧ a.2 = { m with board := { m.board with coins := update m.board.coins x b.2 } })
      ((p.via fun | .inl y => call (R := Two (Hashes₅ Γ) Ask₅.Ans) (.inl (.inl y)) | .inr y => ask₅ (.coins x y)).serve (low C 5 i v) m)
      (p.serve ((scheme₃ Γ).link (· ∈ C) i) (m.board.coins x)) := by
  rw [serve_via]
  refine .serve (I := fun m' z => m' = { m with board := { m.board with coins := update m.board.coins x z } }) ?_ (.none p 0) (by rw [update_eq_self])
  rintro (y | y) _ z - rfl
  · exact .ask y fun _ => .ret ⟨rfl, rfl⟩
  · simp only [ask₅, serve_call, low]
    rw [ask_coins (by exact k)]
    simp only [update_self, update_idem]
    exact .both _ fun _ _ => .ret ⟨rfl, rfl⟩
theorem turn_session (u : Unweighted Γ.Δ) (x y) : Turn test C n Qr R₀ X (.act i run (.session x y)) := fun m g h a => by
  rw [machine_of test a]
  simp only [answer, byCode, Mach.before, operate₅, feign, pretend₅]
  cases e : m.keys i x with
  | none =>
    rw [if_neg (show (i, x) ∉ (lab m).loaded from fun k => (h.keys i x).1.1 k e)]
    refine .ret (.inr ⟨rfl, Prod.ext ((update_eq_self ..).trans (secs_put rfl)) rfl, ?_⟩)
    simp only [Mach.after, Option.elim, update_eq_self]
    exact h
  | some s =>
    have ne : m.keys i x ≠ none := by rw [e]; nofun
    obtain ⟨k, nm⟩ := (h.keys i x).2 ne
    obtain ⟨r, w, hr, hw, z⟩ := h.game a.1 nm
    have bad := corrupt_eq (h.plain x) z.events
    obtain ⟨d, st⟩ := z.state i a.1
    have go : i ∉ C ∧ (model₃ Γ n.Qa n.Qs Qr).allows w.log i run y ∧ (y.isLeft → ∀ t, ¬ w.log.Started i run t) :=
      ⟨a.1, (allows_iff (w' := m.log x) z.events).2 (a.2 ne).1, fun l t b => ((a.2 ne).2 l).1 t ((started_iff (w' := m.log x) z.events).1 b)⟩
    rw [if_pos (show (i, x) ∈ (lab m).loaded from (h.keys i x).1.2 ne)]
    rw [show (lab m).number x.first = some r from hr]
    dsimp only [Option.elim]
    rw [serve_map, serve_map, serve_map, move_serve hw, answer_step (s := s) u bad (st.trans (by rw [e]; rfl)) go, z.shared]
    simp only [_root_.map_bind, Functor.map_map]
    refine .right _ fun _ => (session_side k _ _).map ?_
    rintro ⟨⟨⟨o, _⟩, s'⟩, _⟩ ⟨_, b⟩ ⟨⟨⟩, ⟨⟩⟩
    refine .inr ⟨rfl, Prod.ext ((update_eq_self ..).trans (secs_put rfl)) rfl, ?_⟩
    simp only [Mach.after, Option.elim, update_eq_self]
    refine h.moved nm hr (fun y f => ⟨update_of_ne f .., update_of_ne f .., fun l => ?_⟩) (fun l => ?_) ?_
      ⟨z.pub, by simp only [Log.add, update_self, z.events, List.cons_append], (update_self x b m.board.coins).symm, fun l hl => ?_⟩
    · rw [update_apply]; split
      · next c => subst c; exact update_of_ne f ..
      · rfl
    · rw [update_apply]; split
      · next c => subst c; simp [e]
      · rfl
    · rw [update_self]; rintro _ (_ | ⟨_, b⟩)
      exacts [⟨_, _, _, _, rfl, fun l => ((a.2 ne).2 l).2⟩, h.plain x _ b]
    · by_cases c : l = i
      · subst c; exact ⟨d, by simp only [update_self, Option.getD]⟩
      · simpa only [update_of_ne c] using z.state l hl

/-! ## Openings -/
theorem Ties.opened (h : Ties test C X m g) {v} (empty : m.parts v = none) (hr : m.number v = some r) (all : ∀ l ∉ C, m.made (v, l) ≠ none)
    (e) (p) (w) (key : (target C { m with echo := update m.echo v (some e) } v p).k = (begun₃ (X r).1 w).1.1) :
    Ties test C X { m with echo := update m.echo v (some e), parts := update m.parts v (some p) }
      (update g r (some ⟨⟨(begun₃ (X r).1 w).1, corrupts C⟩, (begun₃ (X r).1 w).2.1, {}⟩)) := by
  have named {x} (ne : x.first ≠ v) : Named C { m with echo := update m.echo v (some e), parts := update m.parts v (some p) } x ↔ Named C m x := by
    simp only [Named, target, update_of_ne ne]
  have apart {x} (nm : Named C m x) : x.first ≠ v := by rintro rfl; obtain ⟨_, a, -⟩ := nm; exact nomatch a.symm.trans empty
  have other {v'} (a : update m.parts v (some p) v' = none) : v' ≠ v := by rintro rfl; simp at a
  exact { h with
    early := fun v' a => by simp only [update_of_ne (other a)] at a ⊢; exact h.early v' a
    late := fun v' q a => by
      by_cases c : v' = v
      · subst c; exact ⟨by simp, all, fun l _ b => nomatch b.symm.trans ((h.early _ empty).2 l)⟩
      · simp only [update_of_ne c] at a ⊢; exact h.late v' q a
    idle := fun x a => h.idle x (by simpa only [update_of_ne (other a)] using a)
    keys := fun l x => ⟨(h.keys l x).1, fun a => let ⟨b, c⟩ := (h.keys l x).2 a; ⟨b, (named (apart c)).2 c⟩⟩
    free := fun r' a => by
      by_cases c : r' = r
      · exact ⟨v, c ▸ hr, by simp⟩
      · obtain ⟨v', b, d⟩ := h.free r' (by rwa [update_of_ne c] at a)
        exact ⟨v', b, fun k => d (by simpa only [update_of_ne (other k)] using k)⟩
    tied := fun x r' nm a => by
      by_cases c : x.first = v
      · subst c; cases hr.symm.trans a
        obtain ⟨q, b, d⟩ := nm
        cases (update_self ..).symm.trans b
        have k : x.k = (begun₃ (X r).1 w).1.1 := (congrArg Ident.k d).trans key
        refine ⟨_, update_self .., k.symm, by simp only [(h.idle x empty).1, List.nil_append], (h.idle x empty).2.symm, fun l hl => ?_⟩
        have : m.keys l x = none := by_contra fun f => apart ((h.keys l x).2 f).2 rfl
        refine ⟨((X r).1.2.1.heldBy l).estimate ∅ + w, ?_⟩
        simp only [this, k, Option.getD, begun₃, begun, dealt, reset, Pick.heldBy_shift]; rfl
      · obtain ⟨c', b, z⟩ := h.tied x r' ((named c).1 nm) a
        exact ⟨c', (update_of_ne (by rintro rfl; exact c ((h.number _ _ hr).2.1 _ a)) ..).trans b, { z with }⟩ }
theorem Ties.shown (h : Ties test C X m g) {v p} (e : m.parts v = some p) :
    Ties test C X { m with shown := update m.shown (v, i) (some (p i)) } g :=
  { h with
    early := fun v' a => ⟨(h.early v' a).1, fun l => (update_of_ne (by rintro ⟨⟩; exact nomatch a.symm.trans e) ..).trans ((h.early v' a).2 l)⟩
    late := fun v' q a => ⟨(h.late v' q a).1, (h.late v' q a).2.1, fun l y b => by
      simp only [update_apply] at b; split at b
      · next c => cases c; cases b; cases a.symm.trans e; rfl
      · exact (h.late v' q a).2.2 l y b⟩
    tied := fun x r e e' => let ⟨c, y, z⟩ := h.tied x r e e'; ⟨c, y, { z with }⟩ }
theorem masks_serve {α : Type} (p : Prog (Party Γ.ρ × Party Γ.ρ) (fun _ => Part) α) (v) (b : Board Γ) (g) :
    (p.serve (fun q => board (· ∈ C) (some q.1) (.mask v q.2)) (blank b)).serve (offers test C n Qr X) g =
      (fun r => ((r.1, blank r.2), g)) <$> p.serve (fun q => board (· ∈ C) (some q.1) (.mask v q.2)) b := by
  rw [serve_serve_pair, ← serve_abs (fun b => (blank b, g)) (h := fun q => board (· ∈ C) (some q.1) (.mask v q.2)) fun q s => ?_, Functor.map_map]
  rw [board_serve, board_blank (x := .mask v q.2) _ _ Bool.false_ne_true]
  simp only [Functor.map_map]
theorem shift_serve (e : g r = none) (w) : (moveAt r (.inr w)).serve (offers test C n Qr X) g =
    pure (some ((begun₃ (X r).1 w).1, fun i => if i ∈ C then some ((begun₃ (X r).1 w).2.1 i) else none),
      update g r (some ⟨⟨(begun₃ (X r).1 w).1, corrupts C⟩, (begun₃ (X r).1 w).2.1, {}⟩)) := by
  rw [moveAt, serve_call]
  show (fun a => (a.1, update g r a.2)) <$> shifting (model₃ Γ n.Qa n.Qs Qr) C (begun₃ (X r).1) (.inr w) (g r) = _
  rw [e]; refine congrArg Prog.ret ?_; congr!
theorem openings_side (lt : Γ.ρ.T < Γ.ρ.N) (fm : Formed C (X r)) (hi : i ∉ C) (h : Ties test C X m g) {t : Trail Γ.ρ}
    (empty : m.parts (t.step 1) = none) (hr : m.number (t.step 1) = some r) (all : ∀ l ∉ C, m.made (t.step 1, l) ≠ none) :
    Side (fun a b => a.1 = b.1.1 ∧ b.1.2 = lab a.2 ∧ Ties test C X a.2 b.2 ∧ a.2.parts (t.step 1) = some a.1 ∧ secs a.2 = secs m)
      (drawParts C (X r) (t.step 1) (m.before C (.act i run (.open t))))
      ((openings C t r (Generated.early C (X r).1) (lab m)).serve (offers test C n Qr X) g) := by
  have free : g r = none := by_contra fun f => by
    obtain ⟨v, a, b⟩ := h.free r f
    exact b ((h.number _ _ hr).2.1 v a ▸ empty)
  obtain ⟨_, _, a, seed, -⟩ := h.made _ i (all i hi)
  cases hr.symm.trans a
  simp only [drawParts, openings, serve_seq, Mach.before, (h.early _ empty).1, Option.none_or]
  rw [show (lab m).board = blank m.board from rfl, masks_serve, _root_.bind_map_left]
  refine (Side.same (leaves_serve (I := fun b => Frame m { m with board := b }) (fun q b f => leaves_mono (board_leaves (x := .mask _ q.2) _ _ Bool.false_ne_true b) ?_)
    (leaves_all (P := fun _ => True) _ fun _ => trivial) (.refl m))).bind ?_
  · rintro ⟨_, _⟩ ⟨s, ml, mk, rfl, e⟩
    exact f.trans ⟨_, s, ml, mk, _, rfl, .refl _, e⟩
  rintro ⟨k, b⟩ _ ⟨rfl, -, f⟩
  simp only [show (lab m).table = m.table from rfl, shift_serve free, pure_bind, Option.elim_some]
  generalize hy : ∑ l ∈ C, (anyOf fun x : Part × B32 => m.table (.commit l (t.take 4) x.1 x.2) = some (t.step 5 l).digest).elim 0 (trim Γ.ρ ·.1) = y
  have ty : trim Γ.ρ y = y := by
    rw [← hy, trim_sum]; refine sum_congr rfl fun l _ => ?_
    generalize anyOf _ = o; cases o; exacts [by unfold trim; split <;> rfl, trim_trim _]
  have sum := sums fm lt ty (∑ i ∈ Cᶜ, signed C i fun l => k (i, l))
  have key (p) (e : ∑ l ∈ Cᶜ, trim Γ.ρ (p l) = goal C (X r) (∑ i ∈ Cᶜ, signed C i fun l => k (i, l))) :
      (target C { m with board := b, echo := update m.echo (t.step 1) (some (t.take 5, y)) } (t.step 1) p).k =
      (begun₃ (X r).1 (named C (Generated.early C (X r).1) (y + trim Γ.ρ (∑ i ∈ Cᶜ, signed C i fun l => k (i, l))))).1.1 := by
    simp only [target, update_self, Option.elim_some, e, add_comm y, ← sum, seed]
    exact Prod.ext rfl (add_sub_cancel_right ..)
  simp only [first, named, rest₀, goal] at sum key
  simp only [sum, add_left_inj]
  refine .both _ fun p hp => .ret ⟨rfl, rfl, ?_, update_self .., rfl⟩
  have := given_sum hi _ hp
  exact (h.frame f).opened empty hr all _ p _ (key p (by simp only [this.1, this.2]))
theorem turn_open (lt : Γ.ρ.T < Γ.ρ.N) (fm : ∀ r, Formed C (X r)) (t) : Turn test C n Qr R₀ X (.act i run (.open t)) := fun m g h a => by
  have all (l) (hl : l ∉ C) : m.made (t.step 1, l) ≠ none := by rw [a.2.2.2.2.1 l hl]; nofun
  obtain ⟨r, -, hr, -⟩ := h.made _ i (all i a.1)
  have key : Side (fun a b => a.1 = b.1.1 ∧ b.1.2 = lab a.2 ∧ Ties test C X a.2 b.2 ∧ a.2.parts (t.step 1) = some a.1 ∧ secs a.2 = secs m)
      ((m.parts (t.step 1)).elim (drawParts C (X r) (t.step 1) (m.before C (.act i run (.open t)))) fun p => pure (p, m.before C (.act i run (.open t))))
      (((m.parts (t.step 1)).elim (openings C t r (Generated.early C (X r).1) (lab m)) fun p => pure (p, lab m)).serve (offers test C n Qr X) g) := by
    cases e : m.parts (t.step 1) with
    | none => exact openings_side lt (fm r) a.1 h e hr all
    | some p =>
      obtain ⟨y, c⟩ := Option.ne_none_iff_exists'.1 (h.late _ p e).1
      have : m.before C (.act i run (.open t)) = m := by simp only [Mach.before, c, Option.some_or]; rw [← c, update_eq_self]
      rw [this]; exact .ret ⟨rfl, rfl, h, e, rfl⟩
  rw [machine_of test a, answer_open, show (m.before C (.act i run (.open t))).number (t.step 1) = some r from hr]
  simp only [feign, pretend₅, show (lab m).number (t.step 1) = some r from hr, Option.elim_some, serve_map, serve_seq, _root_.map_bind, _root_.bind_map_left]
  refine key.bind ?_
  rintro ⟨p, m'⟩ ⟨⟨_, _⟩, g'⟩ ⟨⟨⟩, ⟨⟩, h', e, s⟩
  refine .both _ fun f _ => .ret (.inr ⟨rfl, Prod.ext ((update_eq_self ..).trans s.symm) rfl, ?_⟩)
  exact (h'.write (z := .commit i (t.take 4) (p i) f) rfl _).shown e

end Glaze.Game.Generated.Plant.Simulating
