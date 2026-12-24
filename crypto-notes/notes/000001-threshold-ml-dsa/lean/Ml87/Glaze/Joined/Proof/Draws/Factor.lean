import Ml87.Glaze.Common.Tools.CoupledDist
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Joined.Proof.Draws.Ops
import Ml87.Glaze.Joined.Proof.Draws.Control
import Ml87.Glaze.Joined.Proof.Draws.Logs
import Ml87.Glaze.Joined.Proof.Trials.Steps
-- A copy of `Glaze.Joined.Proof.Draws.Factor` at the constants of ML-DSA-87.
/-! # All games with other draws are one program over units -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
open Glaze.Game.Fixed.Factor (drawing Sim wp_only wp_call wp_map wp_via)
open Trials (control_leaves)
variable {Γ : Setting} {S : Session Γ} {D : Draws Γ.R} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {os : Party Γ.ρ → Option Evidence}
  {C : Finset (Party Γ.ρ)} {J : Finset (Sid × Order Γ)} {U : Finset Sid} {N Qa Qs run : ℕ} {A : Mat} {c₀ : Cells D}

/-! ## Steps -/
theorem law_serve {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ))
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith g (p.serve k s) t = (lawWith (under g k) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve ..
variable (D i run) in
def passing : (y : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ) → D.Store → Calls₂ Γ (Steps.Ans Γ y × D.Store)
  | .inl y, t => (·, t) <$> call y | .inr y, t => D.inner i run y t
theorem step_eq (x s t) : D.step₂ i run x s t = (outer i x s).serve (passing D i run) t :=
  congrArg ((outer i x s).serve · t) (funext fun y => by cases y <;> rfl)
variable (i J U N A c₀) in
/-- What holds between the calls of a step, where `c` is the state over the check. -/
def Near (c : (scheme Γ).State) (s : D.Store × Low S) (s' : (Seen × Low S) × Units D) : Prop :=
  s'.1 = (see s.1, s.2) ∧ c.1.1.2 = A ∧ Keyed i c.2.2.key ∧ Trials.Kept J c.2.1 ∧ Inv U N i c.2.2.key c₀ (claims c.2.1, orders c.2.1) s.1 s'.2
theorem near_call (hU : ∀ id, id ∈ U) (y c) (s : D.Store × Low S) (s') (ready : Begins J U N y c) (h : Near i J U N A c₀ c s s') :
    Tied (fun r r' => r.1 = r'.1 ∧ ∃ c', Ends y c r.1 c' ∧ Near i J U N A c₀ c' r.2 r'.2)
      (under (low D.test bad i os) (passing D i run) y s) (under (units D A) (outside D.test bad i os run) y s') := by
  obtain ⟨t, l⟩ := s; obtain ⟨_, u⟩ := s'; obtain ⟨rfl, rfl, keyed, kept, inv⟩ := h
  rcases y with y | ⟨sent, x, s⟩
  · simp only [under, passing, outside, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp]
    exact Tied.maps _ fun r hr => ⟨rfl, c, rfl, rfl, rfl, keyed, kept, inv⟩
  obtain ⟨rfl, room, asked⟩ := ready
  have run := ((wp_control (i := i) (run := run) (k := s.1.1) (l := s.1.2.1) room).tied
    (h := under (mid D.test bad i os s.1.2.2.pair sent) (D.operate s.1.1 i))
    (h' := under (under (units D s.1.1.1.2) (drawing (mid D.test bad i os s.1.2.2.pair sent))) (operating i s.1.1))
    (Rel := fun G a b => b.1 = (a.1.1, see a.1.2) ∧ b.2.1 = a.2 ∧ a.1.1.key = s.1.2.2.key ∧
      Inv U N i s.1.2.2.key c₀ G a.1.2 b.2.2) (s := ((s.1.2.2, t), s.2, l)) (t := ((s.1.2.2, see t), (s.2, l), u))
    (fun x G ⟨⟨v, t⟩, m⟩ ⟨_, _, u⟩ ready ⟨e₁, e₂, key, inv⟩ => by
      cases e₁; cases e₂
      refine Coupled.map ((runs hU (key ▸ keyed) x ready m u (key ▸ inv)).imp fun r r' ⟨e, e', key', inv⟩ => ?_)
      exact ⟨by rw [e'], _, rfl, by rw [e'], e, key'.trans key, key ▸ inv⟩) ⟨rfl, rfl, rfl, inv⟩).left
  rw [under, under]
  simp only [passing, outside, inside, Draws.inner, lawWith_map, law_serve, PMF.map_comp]
  refine Coupled.map (run.imp ?_)
  rintro ⟨r, ⟨v, t⟩, m⟩ ⟨_, _, _, u⟩ ⟨⟨e₁, G, post, e₂, e₃, key, inv⟩, mem⟩
  cases e₁; cases e₂; cases e₃
  exact ⟨rfl, _, rfl, rfl, rfl, key ▸ keyed, (lawWith_leaves (control_leaves hU kept asked) _ _ mem).1,
    key ▸ ⟨post.2 ▸ inv.fresh, post.2 ▸ inv.left, fun _ _ _ _ q => inv.holds _ _ _ _ (post.1 _ _ _ _ q), inv.others⟩⟩

/-! ## Moves -/
def asked (w : Log (argued Γ S).scheme) : Finset (Sid × Order Γ) := (Below.joins (P := argued Γ S) w).toFinset
theorem asked_add (w : Log (argued Γ S).scheme) (i run x) (cap : ∑ p ∈ asked w, p.2.size ≤ Qa) (may : ((argued Γ S).model Qa Qs).allows w i run x) :
    ∃ J, asked w ⊆ J ∧ (∀ y n, asked (w.add (.step i run x y n)) = J) ∧ ∑ p ∈ J, p.2.size ≤ Qa ∧ ∀ id T B, x.map _root_.id (·.1) = .inr (.list id T B) → (id, B) ∈ J := by
  rcases x with x | ⟨x, os⟩
  · exact ⟨_, Subset.rfl, fun _ _ => rfl, cap, nofun⟩
  cases x with
  | list id T B => exact ⟨_, subset_insert .., fun _ _ => List.toFinset_cons, (may.1 _ rfl).1, fun _ _ _ e => by cases e; exact mem_insert_self ..⟩
  | _ => exact ⟨_, Subset.rfl, fun _ _ => rfl, cap, nofun⟩
theorem used_le {o : Orders Γ} (h : ∀ id B, o id = some B → (id, B) ∈ J) : used U o ≤ ∑ p ∈ J, p.2.size :=
  calc _ ≤ ∑ id ∈ U, ∑ p ∈ J with p.1 = id, p.2.size := sum_le_sum fun id _ => by
        cases e : o id with
        | none => exact Nat.zero_le _
        | some B => exact single_le_sum (f := fun p : Sid × Order Γ => p.2.size) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨h id B e, by rfl⟩)
    _ ≤ _ := by rw [sum_fiberwise_eq_sum_filter]; exact sum_le_sum_of_subset (filter_subset ..)
theorem kept_orders {l : Ledger Γ} (h : Trials.Kept J l) (id B) (e : orders l id = some B) : (id, B) ∈ J := by
  obtain ⟨p, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact (h id p e').1
theorem kept_mono {J' : Finset (Sid × Order Γ)} {l : Ledger Γ} (h : Trials.Kept J l) (s : J ⊆ J') : Trials.Kept J' l := fun id p e => ⟨s (h id p e).1, (h id p e).2⟩
variable (C U Qa A) in
/-- What holds between moves. -/
structure Whole (s : Config (D.argued S).scheme × Table S) (s' : Scene S × Units D) : Prop where
  run : s'.1 = ⟨relog s.1.log, fun i => ((s.1.state i).1, see (s.1.state i).2), s.1.shared, s.2⟩
  corrupt : ∀ l ∈ C, s.1.log.Corrupt l
  cap : ∑ p ∈ asked (relog s.1.log), p.2.size ≤ Qa
  left : Qa * (Γ.ρ.N - #C) ≤ s'.2.1 + ∑ l ∈ univ \ C, used U (orders (s.1.state l).1.1.1.2.1)
  own : ∀ i ∉ C, let c := (s.1.state i).1.1.1
    c.1.1.2 = A ∧ Keyed i c.2.2.key ∧ Trials.Kept (asked (relog s.1.log)) c.2.1 ∧ Fresh i (orders c.2.1) s'.2.2 ∧ Holds i c.2.2.key (claims c.2.1) (s.1.state i).2 s'.2.2
theorem whole_move (hU : ∀ id, id ∈ U) (x) (s : Config (D.argued S).scheme × Table S) (s') (h : Whole C U Qa A s s') : Tied (fun r r' => r.1 = r'.1 ∧ Whole C U Qa A r.2 r'.2)
    (under hashes ((D.argued S).model Qa Qs).answer x s) (lawWith (under (units D A) (hosting D.test Qa Qs)) (moved D x) s') := by
  obtain ⟨g, T⟩ := s; obtain ⟨w, u⟩ := s'; obtain rfl := h.run
  have bad := corrupt_eq g.log
  cases x with
  | oracle x =>
    simp only [under, Model.answer, moved, hosting, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, rfl, h.corrupt, h.cap, h.left, h.own⟩
  | corrupt i =>
    rw [under, Model.answer, if_neg fun m => m.1, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
  | ideal c x =>
    simp only [under, Model.answer, moved, hosting, lawWith_call, ← bad]
    split
    · simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      exact Tied.maps _ fun r hr => ⟨rfl, rfl, h.corrupt, h.cap, h.left, h.own⟩
    · exact Coupled.map (Coupled.pure ⟨rfl, h⟩)
  | step i run x =>
    have link : (D.argued S).scheme.link g.log.Corrupt i = (argued Γ S).scheme.link g.log.Corrupt i := funext fun y => by cases y <;> rfl
    have same : (¬ g.log.Corrupt i ∧ ((D.argued S).model Qa Qs).allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) ↔
        ¬ (relog g.log).Corrupt i ∧ ((argued Γ S).model Qa Qs).allows (relog g.log) i run x ∧ (x.isLeft → ∀ t, ¬ (relog g.log).Started i run t) := by
      rw [allows_eq, corrupt_eq g.log, started_eq g.log]
    rw [under, Model.answer, moved, lawWith_call, under, hosting]
    by_cases may : ¬ g.log.Corrupt i ∧ ((D.argued S).model Qa Qs).allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
    swap
    · rw [if_neg may, if_neg (mt same.2 may)]; exact Coupled.map (Coupled.pure ⟨rfl, h⟩)
    rw [if_pos may, if_pos (same.1 may), link, ← bad]
    have hi : i ∉ C := fun m => may.1 (h.corrupt i m)
    have mem : i ∈ univ \ C := mem_sdiff.2 ⟨mem_univ _, hi⟩
    obtain ⟨J, sub, new, cap, ins⟩ := asked_add (relog g.log) i run x h.cap (same.1 may).2.1
    have corrupt (e) (l) (hl : l ∈ C) : (g.log.add e).Corrupt l := List.mem_cons_of_mem _ (h.corrupt l hl)
    rw [lawWith_sample_seq, show (D.argued S).scheme.coins = .pure () from rfl, PMF.pure_bind]
    dsimp only
    obtain ⟨mat, keyed, kept, fresh, holds⟩ := h.own i hi
    set rest := ∑ l ∈ (univ \ C).erase i, used U (orders (g.state l).1.1.1.2.1)
    have few : rest + Qa ≤ Qa * (Γ.ρ.N - #C) := by
      have a := sum_le_card_nsmul ((univ \ C).erase i) _ Qa fun l hl => (used_le (U := U) (kept_orders (h.own l (mem_sdiff.1 (mem_of_mem_erase hl)).2).2.2.1)).trans h.cap
      have b := card_erase_add_one mem
      rw [card_univ_diff, Fintype.card_fin] at b
      rw [← b, mul_add, mul_one, mul_comm]; exact Nat.add_le_add_right a _
    have left := h.left
    rw [← add_sum_erase _ _ mem] at left
    have step := (wp_outer (i := i) (U := U) (N := Qa * (Γ.ρ.N - #C) - rest) (J := J) (x := x.map _root_.id (·.1)) (s := (g.state i).1.1) fun id T B e => ⟨ins id T B e, fun n => by
      have := (used_le (U := U) (o := update (orders (g.state i).1.1.1.2.1) id (some B)) (J := J) fun id' B' e' => by
        by_cases q : id' = id
        · subst q; cases (update_self id' _ _).symm.trans e'; exact ins _ _ _ e
        · exact sub (kept_orders kept _ _ ((update_of_ne q ..).symm.trans e'))).trans cap
      rw [used_update hU (by simp only [orders, n, Option.map_none])] at this
      omega⟩).tied (near_call (bad := g.log.Corrupt) (os := x.elim (fun _ _ => none) (·.2)) (run := run) (A := A) (c₀ := u.2) hU)
      (s := ((g.state i).2, ((g.state i).1.2, none), g.shared, T)) (t := ((see (g.state i).2, ((g.state i).1.2, none), g.shared, T), u))
      ⟨rfl, mat, keyed, kept_mono kept sub, fresh, by dsimp only at left ⊢; omega, holds, fun _ _ => rfl⟩
    have via (p : Calls₃ Γ _) : (p.via fun | .inl y => call (R := Two (Hashes₃ Γ) S.Ans₃) (.inl y) | .inr y => call (R := Two (Hashes₃ Γ) S.Ans₃) (.inr (.inr y))) =
        (p.via (lifted S) : Prog _ _ (Said₃ Γ × (State₂ Γ × Joined.Kept) × D.Store)) := congrArg p.via (funext fun y => by cases y <;> rfl)
    simp only [bind_pure_comp, via, Draws.step₃, step_eq, serve_map, via_map, lawWith_map, law_serve, lawWith_via, PMF.map_comp]
    refine Coupled.map (step.imp ?_)
    rintro ⟨⟨y, s⟩, t, ⟨kept', o⟩, z, T⟩ ⟨_, _, u'⟩ ⟨e₁, _, rfl, e₂, mat', keyed', held, inv⟩
    cases e₁; cases e₂
    have off {l} (e : l ≠ i) {_ : DecidableEq (types Γ).Id} (s) : update g.state i s l = g.state l := update_of_ne e ..
    refine ⟨rfl, ?_, corrupt _, (new _ _).symm ▸ cap, ?_, fun l hl => ?_⟩
    · refine congrArg (Scene.mk _ · _ _) (funext fun l => ?_)
      by_cases e : l = i
      · subst e; simp only [Function.comp, update_self]
      · simp only [Function.comp, update_of_ne e, off e]
    · have := inv.left
      rw [← add_sum_erase _ _ mem, sum_congr rfl fun l hl => by simp only [Function.comp]; rw [off (ne_of_mem_erase hl)]]
      simp only [Function.comp, update_self] at this ⊢
      omega
    · by_cases e : l = i
      · subst e; simp only [Function.comp, update_self]; exact ⟨mat', keyed', (new _ _).symm ▸ held, inv.fresh, inv.holds⟩
      · simp only [Function.comp, off e]
        obtain ⟨a, b, c, d, f⟩ := h.own l hl
        refine ⟨a, b, ?_, fun y m n => (inv.others y (m ▸ e)).trans (d y m n), fun _ _ _ _ q => (f _ _ _ _ q).congr rfl rfl (inv.others _ e)⟩
        exact (new _ _).symm ▸ kept_mono c sub

theorem keyed_first {R : ℝ} (sound : Γ.Sound R) {d} (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) (i) : Keyed i (d.heldBy i) := by
  have pass : Γ.Δ.pass d := given_passes (fun e => by simpa [e] using sound.rate) hd
  have : (d.heldBy i).heldBy i = d.heldBy i := by
    simp only [Deal.heldBy, Deal.mk.injEq]; constructor <;> funext U <;> split <;> rfl
  intro S r size ls mem
  rw [show Γ.Δ.rest (d.heldBy i) S i = Γ.Δ.rest d S i by simp only [Dealer.rest, this]]
  exact sound.check d pass S r size ls i mem
theorem tied_true {p q : PMF Prop} (c : Tied Eq p q) : p True = q True := by
  have a := c.event_le _root_.id; have b := c.event_le Not
  have s := mean_ind_add_not p _root_.id; have t := mean_ind_add_not q _root_.id
  simp only [add_zero, id_eq, mean_ind_true] at a b s t
  refine le_antisymm a (ENNReal.le_of_add_le_add_right (mean_ne_top q fun a => ind_le_one (¬ a)) ?_)
  exact t.trans_le (s.symm.trans_le (add_le_add_right b _))
theorem play_tied (hU : ∀ id, id ∈ U) (p : Prog (Move (D.argued S).scheme) Move.Reply (Forgery (types Γ))) {s s'} (h : Whole C U Qa A s s') :
    Tied Eq ((lawWith hashes (p.serve ((D.argued S).model Qa Qs).answer s.1 >>= fun r => ((D.argued S).model Qa Qs).unapproved 0 r.1 r.2) s.2).map Prod.fst)
      ((lawWith (units D A) (play D.test Qa Qs (p.via (moved D)) s'.1) s'.2).map Prod.fst) := by
  simp only [play, lawWith_seq, law_serve, lawWith_via, PMF.map_bind, PMF.bind_map, lawWith_sample]
  refine Tied.seq (Tied.run (whole_move (Qs := Qs) hU) p h) ?_
  rintro ⟨f, g, T⟩ ⟨_, w, u⟩ ⟨e, h⟩
  cases e; obtain rfl := h.run
  simp only [Function.comp, goal_eq Qa Qs f g fun i => (g.state i).1, PMF.map_comp, verdict]
  exact Coupled.of_eq rfl
theorem whole_tied {R : ℝ} (sound : Γ.Sound R) (B : Adversary (D.argued S).scheme (Forgery (types Γ))) :
    Tied Eq ((D.argued S).world.env.law (((D.argued S).model Qa Qs).game C (((D.argued S).model Qa Qs).unapproved 0) B))
      ((Common.unif (Rho × Mat)).bind fun a => (lawWith (joined D a.2) (env D.test C Qa Qs (D.recast B) a) fun _ => .fresh).map Prod.fst) := by
  obtain ⟨U, hU⟩ : ∃ U : Finset Sid, ∀ id, id ∈ U := ⟨univ, mem_univ⟩
  simp only [Env.law, Model.game, Model.play, env, whole, dealing, lawWith_map, law_serve, PMF.map_comp, LawfulMonad.bind_assoc,
    _root_.map_bind, map_pure, pure_bind, lawWith_sample_seq, PMF.map_bind]
  rw [PMF.bind_comm (Common.unif (Rho × Mat))]
  refine Tied.both _ fun T _ => ?_
  change Tied Eq ((lawWith (hashes (S := S)) _ T).map Prod.fst) _
  simp only [lawWith_sample_seq, PMF.map_bind]
  refine Tied.both _ fun a _ => Tied.both _ fun d hd => Tied.both _ fun K _ => Tied.both _ fun z _ => ?_
  have hand : (fun i => (if i ∈ C then some (first a d K i) else none).map (·, ({} : D.Store))) =
      fun i => if i ∈ C then some (first a d K i, {}) else none := funext fun i => by split <;> rfl
  simp only [recast_eq, hand]
  have run := play_tied (C := C) (Qa := Qa) (Qs := Qs) (A := a.2) hU
    (B (((a, image a.2 d.secret), d.estimate ∅), fun i => if i ∈ C then some (first a d K i, {}) else none))
    (s := (⟨⟨((a, image a.2 d.secret), d.estimate ∅), C.toList.map .corrupt⟩, fun i => (first a d K i, {}), z⟩, T))
    (s' := (⟨⟨((a, image a.2 d.secret), d.estimate ∅), C.toList.map .corrupt⟩, fun i => (first a d K i, {}), z, T⟩, Qa * (Γ.ρ.N - #C), fun _ => .fresh))
    ⟨by simp only [relog, List.map_map]; rfl, fun l hl => List.mem_map_of_mem (mem_toList.2 hl), by simp [asked, Below.joins, relog], le_self_add,
      fun i _ => ⟨rfl, keyed_first sound hd i, fun _ _ e => (nomatch e), fun _ _ _ => rfl, fun _ _ _ _ ⟨_, _, _, e, _⟩ => nomatch e⟩⟩
  convert run using 5 <;> rfl
/-- **All games with other draws are one program over units.** -/
theorem factors {n : Numbers} (sound : Γ.Sound n.R) (B : Adversary (D.argued S).scheme (Forgery (types Γ))) : (D.argued S).advantage n C B =
    (mean (Common.unif (Rho × Mat)) fun a => (kit D a.2).odds (Serves Γ) (env D.test C n.Qa n.Qs (D.recast B) a)).toReal := by
  refine congrArg ENNReal.toReal ((tied_true (whole_tied sound B)).trans ?_)
  simp only [← mean_ind_true, mean_bind, mean_map, Kit.odds, ← mean_ind]
  rfl

end Glaze.Game.Joined.Redraw
