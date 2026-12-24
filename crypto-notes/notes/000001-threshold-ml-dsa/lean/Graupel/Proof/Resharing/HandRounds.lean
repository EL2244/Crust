import Graupel.Proof.Resharing.HandBelow
import Graupel.Proof.Resharing.HandDone
/-! # Graupel across resharing: each round that does not sign keeps the ties -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
open Graupel.Proof.Two.Whole.Wide.Wait (Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
namespace Tables.Ties
variable {g : Tables F C} {κ : Proof.Up.Keys engine} {k : Setting L kem} {P : Past L} {core : Seat L → Core E L} {l : Trace E L}
  {v : Vault L kem.CT} {u : Ghost L} {d : Deep E C} {n n' : ℕ} {s : Seat L} {r : ℕ} {o : Role L} {rid : Digest}
  {Begun Begun' : Seat L → ℕ → Prop} {site : Digest → ℕ × Digest × ℕ} {w : Under E (L.t 0) (L.n 0) (bad C 0)}
  (h : g.Ties κ k.2 P core l v u d site w Begun n) (le : n ≤ n') (hs : s ∉ C)
variable (g κ k P core l v u d site w s r Begun Begun' n') in
abbrev Round (x : Msg kem.CT) : Prop := g.Sim κ k s (advance (core s) r x)
  (lean F C ((core s).veil k.2) (v.ring s) u r x) l v d w (g.Done κ k.2
    (fun y => k.2.after C (core s) r (.inr (.inr x)) (.inr y.1, y.2)) P core l v d n' s r Begun Begun' site w)
attribute [local irreducible] Tables.up Tables.rightAsk Tables.leftAsk hand
include h
theorem live {x} (j : P.joined s r = some x) : P.nonce s r ≠ none := h.book.started (a := ⟨l, v, []⟩) j
theorem bare_seat (s) : ((core s).veil k.2).seat = s := (h.book.seat s).1
/-- Both committees of a live run are tolerated, and its old signers hold live shares. -/
theorem admits (j : P.joined s r = some (o, rid)) (alive : rid ∈ k.2.lives) :
    (Tolerated C o.q.old ∧ Tolerated C o.q.new) ∧ (o.me.val < 128 → k.2.Holds s) := by
  obtain ⟨⟨hs, -, seat, role⟩, ⟨y, ran, -⟩, -⟩ := h.book.joined _ _ _ _ j
  obtain ⟨a, b, c⟩ := (h.alive.lives _ _ _ _ y j ran).1 alive
  refine ⟨⟨a, c⟩, fun lt => ?_⟩
  rw [seat_old _ lt] at seat
  obtain ⟨x, -, m⟩ := b _ (role.resolve_right fun z => absurd z.1 (by omega)).2 (seat ▸ hs)
  exact seat ▸ (h.alive.olds _ _ _ m).2.1
include le hs
theorem join {tid x} (e : (core s).runs r = .greeted o tid x) (y caps) :
    Round g κ k P core l v u d n' s r Begun Begun' site w (.greetings y caps) := by
  have e' : ((core s).veil k.2).runs r = .greeted o tid x := (congrArg (Stage.veil _) e).trans (if_neg id)
  have tie := h.book.stage s r; have pr := h.handed.process s r
  rw [e] at tie pr
  have began : P.nonce s r ≠ none := by rw [tie.2.2.2.1]; nofun
  simp only [Round, advance, lean, e, e', h.bare_seat s, apply_ite own, own_bind, own_map]
  refine .mapRight (.ite (fun ok => ?_) fun _ => .pure (h.stop le began (.inr tie.2.2.2.2.1)))
  refine (Sim.both hs h.book.hid plain_hash (paths_hash _)).bind ?_
  rintro rid l₁ v₁ _ _ ⟨⟨rfl, rfl⟩, ⟨hd, e₁⟩, hid⟩
  cases e₁
  refine (Sim.both hs hid (plain_each fun j => by cases caps j; exacts [trivial, plain_call trivial])
    (paths_links ok.2.2 tie.2.2.2.2.2)).bind ?_
  rintro _ l₂ v₂ _ _ ⟨⟨rfl, rfl⟩, ⟨keyed, -⟩, hid⟩
  cases keyed.trace
  refine (Sim.both hs hid plain_tags paths_tags).map ?_
  rintro t l₃ v₃ _ _ ⟨⟨rfl, rfl⟩, tagged, -⟩
  cases tagged.1
  refine h.round le (x := .joined o rid) nofun began rfl rfl rfl _ rfl (fun _ _ => rfl) h.handed.lists fun P' _ t =>
    ⟨(ite_self _).symm, .inr ⟨tie.2.2.2.2.1, fun o' rid' j y' ran => ?_⟩, by
      simp only [Process, update_self]
      exact fun z => pr fun m => let ⟨_, a, _⟩ := tie.2.1 m; (t.steady.holds _ (Option.isSome_iff_exists.2 ⟨_, a⟩)).1 (z m), fun _ _ => .inl, fun _ => .inl⟩
  have now := t.book.stage s r
  rw [update_self, show ((core s).put r (.joined o rid)).runs r = .joined o rid from update_self ..] at now
  cases now.1.symm.trans j
  obtain ⟨_, -, z, -⟩ := ran
  cases z.inj t.both.1 ⟨List.mem_cons_self, hd⟩
  rfl
theorem deal (fits : Fits C) (e : (core s).runs r = .joined o rid) (alive : rid ∈ k.2.lives) (t) :
    Round g κ k P core l v u d n' s r Begun Begun' site w (.tags t) := by
  have e' : ((core s).veil k.2).runs r = .joined o rid := (congrArg (Stage.veil _) e).trans (ite_self _)
  have tie := h.book.stage s r; have pr := h.handed.process s r
  rw [e] at tie pr
  simp only [Round, advance, lean, e, e']
  rw [h.bare_seat s]
  refine .ite (fun _ => .pure (h.stop' le (h.live tie.1))) fun me => ?_
  refine (Sim.both hs h.book.hid plain_heard (paths_heard fun _ => False)).bind ?_
  rintro y l₁ v₁ _ _ ⟨⟨rfl, rfl⟩, ⟨⟨a, b, -⟩, -⟩, -⟩
  obtain rfl : l = l₁ := a.symm; obtain rfl : v = v₁ := b.symm
  refine .ite (fun _ X Y z le' => ?_) fun _ => .pure (h.stop' le (h.live tie.1))
  have lt : o.me.val < 128 := Nat.not_le.1 me
  obtain ⟨ok, holds⟩ := h.admits tie.1 alive
  obtain ⟨rd, new, below⟩ := val_deal (g := g) (κ := κ) (k := k) (s := s) (v := v) (key := fun _ => keyNumber rid)
    (old := u.named s r ∘ oldNo)
    (new := u.named s r ∘ newNo) h.global.e ((pr holds).trans (if_pos lt)) (by
      rw [comp_apply, old_party lt]; exact h.handed.own h.book tie.1)
  refine ((val_bind ..).trans (left_blinds hs h.book.hid ..)).trans_le (le_of_le_of_eq ?_ ((val_bind ..).trans (below _ _)).symm)
  rw [← blinds_law, Hyb.avg_map]
  refine Hop.avg_le_avg fun b _ => ((val_bind ..).trans (left_points alive _)).trans_le ?_
  refine (Sim.both hs h.book.hid plain_tags paths_tags).map ?_ X Y z le'
  rintro tg l₃ v₃ _ _ ⟨⟨rfl, rfl⟩, -, -⟩
  have str (i : Party) (m : i.val < L.n o.q.new) := h.flow_eq tie.1 (peer := newNo i) (a := o.me.party) (b := i)
    ⟨fun z => by have := new_ge i; have := congrArg Fin.val z; omega, .inl ⟨new_ge i, by rwa [party_new]⟩⟩
    (by rw [old_party lt]; exact min_eq_left (by have := new_ge i; exact Fin.le_def.2 (by omega)))
    (max_eq_right (by have := new_ge i; exact Fin.le_def.2 (by omega))) (near := i ∈ low (L.t o.q.new)) inferInstance
    (hid := (rosters E C).targets.Honest o.q.new i) (by
      rw [seat_new _ (new_ge i), party_new, ← mem_kept (s := (o.q.new, i)) ok.2 m]; exact and_iff_right m)
    (boxName F s (g.at' κ d site).table u r o.q)
  refine (h.round le (x := .idle) (x' := .idle) (out := .points _ tg) nofun (h.live tie.1) (d' := ⟨(d.store.1, d.store.2.put _ .gone), rd⟩) rfl rfl rfl
    _ keep (fun _ n => update_of_ne n ..) ((Nat.add_le_add_left (waiting_put _ _ _ _ False.elim) _).trans h.handed.lists)
    fun P' _ t => ⟨(if_neg id).symm, .inl ⟨(t.after.later.joined _ _ _ tie.1).1.trans tie.1.symm, rfl⟩, trivial, fun _ _ => .inl, fun x m =>
      (new x m).imp id fun ⟨i, z⟩ => ⟨o, rid, _, _, i, (t.after.later.joined _ _ _ tie.1).1, z⟩⟩).out
      (congrArg (Reply.points · tg) (funext fun i => ?_))
  beta_reduce
  by_cases a : i ∈ low (L.t o.q.new)
  · rw [if_pos (.inl a), if_pos a]
  by_cases m : i.val < L.n o.q.new
  swap
  · rw [if_pos (.inr (Nat.not_lt.1 m)), if_neg a, if_neg m]; rfl
  rw [if_neg (not_or.2 ⟨a, Nat.not_le.2 m⟩), if_neg a, if_pos m]
  refine congrArg some ((if_pos ⟨m, a⟩).trans (congrArg₂ _ (sum_congr rfl fun j mem => ?_) (str i m).symm))
  cases j with
  | none => rfl
  | some j =>
    have lt : j.val < L.n o.q.new := by
      have := (mem_filter.1 (some_mem_insertNone.1 mem)).2; have := (fits.2 o.q.new).2.1; omega
    refine congrArg _ ((str j lt).symm.trans ?_)
    simp only [Option.elim, if_pos lt, Option.getD_some]
theorem add (e : (core s).runs r = .joined o rid) (alive : rid ∈ k.2.lives) (x t) :
    Round g κ k P core l v u d n' s r Begun Begun' site w (.points x t) := by
  have e' : ((core s).veil k.2).runs r = .joined o rid := (congrArg (Stage.veil _) e).trans (ite_self _)
  have tie := h.book.stage s r; have pr := h.handed.process s r
  rw [e] at tie pr
  simp only [Round, advance, lean, e, e']
  rw [h.bare_seat s]
  refine .ite (fun ok => ?_) fun _ => .pure (h.stop' le (h.live tie.1))
  refine (Sim.both hs h.book.hid plain_heard (paths_heard fun _ => False)).bind ?_
  rintro y l₁ v₁ _ _ ⟨⟨rfl, rfl⟩, ⟨⟨a, b, -⟩, -⟩, -⟩
  obtain rfl : l = l₁ := a.symm; obtain rfl : v = v₁ := b.symm
  refine .ite (fun _ => ?_) fun _ => .pure (h.stop' le (h.live tie.1))
  have pr := (pr fun m => absurd ok.1 (Nat.not_le.2 m)).trans (if_neg (Nat.not_lt.2 ok.1))
  obtain ⟨rd, new, below⟩ := val_add (g := g) (κ := κ) (k := k) (s := s) (v := v) (key := fun _ => keyNumber rid)
    (old := u.named s r ∘ oldNo) (new := u.named s r ∘ newNo) h.global.e pr (by
      rw [comp_apply, new_party ok.1]; exact h.handed.own h.book tie.1)
  refine .left (left_points alive) (.right (below _ _) fun X Y z le' => ?_)
  refine (Sim.both hs h.book.hid (plain_call (x := .key (.draw o.me o.fresh .bytes rid)) trivial)
    (paths_draw (d := .bytes) nofun fun _ => False)).map (f := fun b => (Reply.bytes b, _)) ?_ X Y z le'
  rintro b l₁ v₁ _ _ ⟨⟨rfl, rfl⟩, ⟨a, c, -⟩, -⟩
  obtain rfl : l = l₁ := a.symm; obtain rfl : v = v₁ := c.symm
  refine h.round le (x := .added o rid _ b) nofun (h.live tie.1) rfl rfl rfl _ keep (fun _ n => update_of_ne n ..)
    ((Nat.add_le_add_left (waiting_put _ _ _ _ fun _ => pr ▸ trivial) _).trans h.handed.lists) fun P' _ t =>
    ⟨(if_pos ((t.steady.lives _ _ _ _ tie.1).2 alive)).symm,
      .inl ⟨(t.after.later.joined _ _ _ tie.1).1.trans tie.1.symm, rfl⟩, fun _ => (update_self ..).trans (congrArg _ (sum_congr rfl
      fun j mem => ?_)), fun _ _ => .inl, fun x m => (new x m).imp id fun ⟨j, z⟩ =>
        ⟨o, rid, _, j, _, (t.after.later.joined _ _ _ tie.1).1, z⟩⟩
  have str (inst) := h.flow_eq tie.1 (peer := oldNo j) (a := j) (b := o.me.party)
    ⟨fun z => by have := old_lt j; have := ok.1; have := congrArg Fin.val z; omega, .inr ⟨⟨old_lt j, by rwa [party_old]⟩, ok.1⟩⟩
    (min_eq_right (by have := old_lt j; have := ok.1; exact Fin.le_def.2 (by omega)))
    (by rw [new_party ok.1]; exact max_eq_left (by have := old_lt j; have := ok.1; exact Fin.le_def.2 (by omega)))
    (near := o.me.party ∈ low (L.t o.q.new)) inst (hid := j ∈ o.q.signers ∧ (rosters E C).targets.Honest o.q.old j) (by
      have lt := (h.book.joined _ _ _ _ tie.1).1.2.1.1 j mem
      rw [seat_old _ (old_lt j), party_old, ← mem_kept (s := (o.q.old, j)) (h.admits tie.1 alive).1.1 lt]
      exact ⟨fun z => z.2.2, fun z => ⟨mem, lt, z⟩⟩)
    (boxName F s (g.at' κ d site).table u r o.q)
  beta_reduce
  rw [if_pos (show j ∈ o.q.signers from mem), Option.getD_some, str]
  rfl
theorem weigh {p b} (e : (core s).runs r = .added o rid p b) (alive : rid ∈ k.2.lives) (x) :
    Round g κ k P core l v u d n' s r Begun Begun' site w (.bytes x) := by
  have e' : ((core s).veil k.2).runs r = .added o rid 0 b := (congrArg (Stage.veil _) e).trans (if_pos alive)
  have tie := h.book.stage s r; have pr := h.handed.process s r
  rw [e] at tie pr
  simp only [Round, advance, lean, e, e', h.bare_seat s, apply_ite own, own_bind, own_map]
  refine .mapRight (.ite (fun ok => ?_) fun _ => .pure (h.stop' le (h.live tie.1)))
  refine (Sim.both hs h.book.hid plain_hash (paths_hash _)).bind ?_
  rintro view l₁ v₁ _ _ ⟨⟨rfl, rfl⟩, ⟨hd, e₁⟩, hid⟩
  cases e₁
  refine .left (left_weights _) (.right (right_weights _ _) ?_)
  refine (Sim.both hs hid plain_tags paths_tags).map ?_
  rintro t l₃ v₃ _ _ ⟨⟨rfl, rfl⟩, tagged, -⟩
  cases tagged.1
  exact h.round le (x := .weighed o rid view p _) nofun (h.live tie.1) rfl rfl rfl _ keep (fun _ _ => rfl) h.handed.lists fun P' _ t =>
    ⟨(if_pos ((t.steady.lives _ _ _ _ tie.1).2 alive)).symm,
      .inl ⟨(t.after.later.joined _ _ _ tie.1).1.trans tie.1.symm, rfl⟩, fun _ => ⟨pr alive, x, ⟨List.mem_cons_self, hd⟩, rfl⟩, fun _ _ => .inl,
      fun _ => .inl⟩
theorem list (cap : n ≤ 2 ^ 32) {view p ws} (e : (core s).runs r = .weighed o rid view p ws) (alive : rid ∈ k.2.lives) (t) :
    Round g κ k P core l v u d n' s r Begun Begun' site w (.tags t) := by
  have e' : ((core s).veil k.2).runs r = .weighed o rid view 0 ws := (congrArg (Stage.veil _) e).trans (if_pos alive)
  have tie := h.book.stage s r; have pr := h.handed.process s r
  rw [e] at tie pr
  replace pr := pr alive
  obtain ⟨pr, b, listed, rfl⟩ := pr
  simp only [Round, advance, lean, e, e']
  rw [h.bare_seat s]
  refine .assume fun both => (Sim.both hs h.book.hid plain_heard (paths_heard fun _ => False)).bind ?_
  rintro y l₁ v₁ _ _ ⟨⟨rfl, rfl⟩, ⟨⟨a, c, -⟩, heard⟩, -⟩
  obtain rfl : l = l₁ := a.symm; obtain rfl : v = v₁ := c.symm
  refine .ite (fun ok X Y z le' => ?_) fun _ => .pure (h.stop' le (h.live tie.1))
  have echo : d.store.2.echo (boxName F s (g.at' κ d site).table u r o.q) = none ∨ d.store.2.echo (boxName F s
      (g.at' κ d site).table u r o.q) = some ((rosters E C).weights (g.at' κ d 0).low.T (g.weights rid b)) := by
    cases q : d.store.2.echo (boxName F s (g.at' κ d site).table u r o.q) with
    | none => exact .inl rfl
    | some W =>
      obtain ⟨s', r', o', rid', view', b', j, vw, ls, same, rfl⟩ := h.handed.echo _ _ q
      obtain rfl := h.handed.boxName_inj h.book cap tie.1 j same
      obtain rfl : view' = view := by
        by_cases c : o'.me = o.me
        · obtain ⟨rfl, rfl⟩ := h.book.unique both.1 j tie.1 c
          exact Option.some.inj (vw.symm.trans tie.2)
        obtain ⟨_, _, _, i, me, -⟩ := h.book.view _ _ _ vw
        cases i.symm.trans j
        obtain ⟨good, -, seat, role⟩ := (h.book.joined _ _ _ _ j).1
        rw [← h.book.request both.1 tie.1 j] at seat role
        obtain ⟨r₂, o₂, i, m, z, -⟩ := h.book.heard (a := ⟨l, v, []⟩) both.1 tie.1 (heard ok) o'.me
          (role.resolve_left fun z => absurd z.1 (by omega)) c (seat ▸ good)
        obtain ⟨a, rfl⟩ := h.book.unique both.1 j i m.symm
        exact Option.some.inj (vw.symm.trans (a ▸ z))
      cases ls.inj both.1 listed
      exact .inr rfl
  refine (val_pure ..).trans_le (le_of_le_of_eq (le' _ _ _ _ _ ?_) ((val_map ..).trans (val_list h.global.e pr
    (fun i j => by have := (g.side (.inl (.inr (rid, b))) i j).2; unfold weights; omega) echo _)).symm)
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (h.live tie.1)
  have fewer := waiting_lt d.store.2.proc (x := .listed (boxName F s (g.at' κ d site).table u r o.q) o.me.party p.1)
    (h.handed.drawn _ _ (h.handed.drew _ _ _ hx)).2.1 (pr ▸ trivial) id
  simp only [Option.join_some, Option.elim, listOf_eq, (h.book.seat s).2]
  refine h.round le (x := .listed o rid view p.1 _) nofun (h.live tie.1) rfl rfl rfl _ keep (fun _ n => update_of_ne n ..)
    (((Nat.add_assoc ..).trans_le (Nat.add_le_add_left ((Nat.add_le_add_right (Bool.toNat_le _) _).trans
      ((Nat.add_comm ..).trans_le fewer)) _)).trans h.handed.lists) fun P' _ t =>
    ⟨(if_pos ((t.steady.lives _ _ _ _ tie.1).2 alive)).symm,
      .inl ⟨(t.after.later.joined _ _ _ tie.1).1.trans tie.1.symm, rfl⟩, fun _ => update_self .., fun ρ W q => ?_, fun _ => .inl⟩
  by_cases c : ρ = boxName F s (g.at' κ d site).table u r o.q
  · subst c
    dsimp only at q
    rw [update_self] at q
    exact .inr ⟨o, rid, view, b, (t.after.later.joined _ _ _ tie.1).1, t.after.later.view _ _ _ tie.2, listed, rfl,
      (Option.some.inj q).symm⟩
  · exact .inl ((update_of_ne c ..).symm.trans q)
end Tables.Ties
end Graupel.Reshare.Mirror
