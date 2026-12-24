import Graupel.Proof.Resharing.HandRounds
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the first and the last round, and all steps that do not sign -/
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
theorem after_stored (f : Flags L) (c c' : Core E L) (r ls t) : f.after (kem := kem) C c r (.inr (.inr (.lists ls)))
    (.inr (.stored t), c') = if (c.runs r).Live f.lives then { f with holders := c.seat :: f.holders } else f := by
  unfold Flags.after; split <;> simp_all
namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine} {k : Setting L kem} {f f' : Flags L} {P P' : Past L} {core : Seat L → Core E L} {l l' : Trace E L}
  {v v' : Vault L kem.CT} {u : Ghost L} {d : Deep E C} {n n' : ℕ} {s : Seat L} {r : ℕ} {o : Role L} {rid : Digest}
  {Begun Begun' : Seat L → ℕ → Prop} {site : Digest → ℕ × Digest × ℕ} {w : Under E (L.t 0) (L.n 0) (bad C 0)} {table : Table}
attribute [local irreducible] Tables.up Tables.rightAsk Tables.leftAsk hand
/-- A run begins: its nonce is new, and it gets the next process. -/
theorem Handed.start (H : g.Handed κ table f P core l u d n) (B : Book F C P core l v table Begun) {x tid} {y : RunInput L} {z : Stage L}
    (B' : Book F C P' (update core s ((core s).put r z)) l' v' table Begun') (both : Both F l')
    (runs : l'.runs = .inr x :: .inl y :: l.runs) (after : After P core v P' (update core s ((core s).put r z)) v')
    (near : Runs.Near s r P P') (steady : Steady f P core f') (none : P.nonce s r = none) (hz : z = .greeted o tid x) (le : n + 1 ≤ n') {p}
    (hp : (o.me.val < 128 → f'.Holds s) → p = if o.me.val < 128 then .old (o.q.below F table) o.me.party ((core s).held.elim 0 (·.secrets.share))
      else .new (o.q.below F table) o.me.party) :
    g.Handed κ table f' P' (update core s ((core s).put r z)) l' { u with
      process := update u.process s (update (u.process s) r d.store.2.next), drew := (x, d.store.2.next) :: u.drew }
      ⟨(d.store.1, d.store.2.start p), d.reads⟩ n' := by
  have sub : l.runs ⊆ l'.runs := runs ▸ List.subset_cons_of_subset _ (List.subset_cons_self ..)
  have all := both.2
  rw [Novel, runs] at all
  have novel (e) (m : e ∈ l.runs) := List.rel_of_pairwise_cons all (List.mem_cons_of_mem _ m) x rfl
  have put : ((core s).put r z).runs r = z := update_self ..
  have now := B'.stage s r
  rw [update_self, put, hz] at now
  have look {t} (ne : t ≠ x) : ((x, d.store.2.next) :: u.drew).lookup t = u.drew.lookup t := by
    rw [List.lookup_cons, beq_false_of_ne ne]
  have old {s' r' j} (a : P'.joined s' r' = some j) : P.joined s' r' = some j := by
    by_cases c : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := c; exact absurd (now.2.2.2.2.1.symm.trans a) nofun
    · exact (near _ _ c).2.1 ▸ a
  refine ⟨(Nat.succ_le_succ H.next).trans le, fun s' r' t a => ?_, fun t q a => ?_, fun s' r' o' rid j y' ran => ?_, fun s' r' => ?_,
    fun ρ W a => ?_, ?_, fun e m => ?_, fun s' hs held => H.disk s' hs ?_⟩
  · by_cases c : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := c
      cases now.2.2.2.1.symm.trans a
      simp
    · rw [(near _ _ c).1] at a
      exact (look fun e => (novel _ (B.begun _ _ _ a).2).1 (congrArg _ e)).trans ((H.drew _ _ _ a).trans (congrArg _ (set_ne _ _ c).symm))
  · have back {t q} (a : ((x, d.store.2.next) :: u.drew).lookup t = some q) : t = x ∧ q = d.store.2.next ∨ u.drew.lookup t = some q := by
      by_cases e : t = x
      · subst e; exact .inl ⟨rfl, by simpa using a.symm⟩
      · exact .inr (look e ▸ a)
    rcases back a with ⟨rfl, rfl⟩ | b
    · exact ⟨runs ▸ List.mem_cons_self, Nat.lt_succ_self _, fun t' c => (back c).elim (·.1) fun z => absurd (H.drawn _ _ z).2.1 (lt_irrefl _)⟩
    · exact ⟨sub (H.drawn _ _ b).1, (H.drawn _ _ b).2.1.trans (Nat.lt_succ_self _), fun t' c => (back c).elim
        (fun z => absurd (z.2 ▸ (H.drawn _ _ b).2.1) (lt_irrefl _)) ((H.drawn _ _ b).2.2 _)⟩
  · obtain ⟨-, ⟨y₀, a, -⟩, -⟩ := B.joined _ _ _ _ (old j)
    rw [← ((a.mono sub).inj both.1 ran).2]
    refine (H.named _ _ _ _ (old j) y₀ a).trans (funext fun k => ?_)
    obtain ⟨_, -, b, -⟩ := a
    cases e : y₀ k with
    | none => rfl
    | some t => simp only [Ghost.code, Option.elim, look fun z => (novel _ b.1).2 _ _ k rfl (z ▸ e)]
  · by_cases c : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := c
      rw [update_self, put, hz]
      simp only [Process, update_self]
      exact fun z => (update_self ..).trans (hp z)
    · have run : (update core s ((core s).put r z) s').runs r' = (core s').runs r' := by
        by_cases i : s' = s
        · subst i; rw [update_self]; exact update_of_ne (fun z => c ⟨rfl, z⟩) ..
        · rw [update_of_ne i]
      rw [run]
      refine Handed.other (B.stage s' r') (H.process s' r') steady after.stay sub rfl fun live => ?_
      obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.1 fun i => live (B.idle _ _ i).1
      exact (congrArg _ (set_ne _ _ c)).trans (update_of_ne (H.drawn _ _ (H.drew _ _ _ e)).2.1.ne ..)
  · obtain ⟨s', r', o, rid, view, b, j, x, y, z⟩ := H.echo ρ W a
    exact ⟨s', r', o, rid, view, b, (after.later.joined _ _ _ j).1, after.later.view _ _ _ x, y.mono sub, z⟩
  · refine le_trans (Nat.add_le_add_left (m := #{q ∈ range d.store.2.next | Waiting (d.store.2.proc q)} + 1) ?_ _)
      (Nat.succ_le_succ H.lists)
    refine le_trans (card_le_card fun q m => ?_) (card_insert_le d.store.2.next _)
    obtain ⟨a, b⟩ := mem_filter.1 m
    by_cases e : q = d.store.2.next
    · exact mem_insert.2 (.inl e)
    · exact mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 ((Nat.lt_succ_iff.1 (mem_range.1 a)).lt_of_ne e), (congrArg Waiting (update_of_ne e ..)).mp b⟩)
  · obtain ⟨s', r', o, rid, near, j, i, a, z⟩ := H.reads e m
    exact ⟨s', r', o, rid, near, j, i, (after.later.joined _ _ _ a).1, z⟩
  · by_cases i : s' = s
    · subst i; rwa [update_self] at held
    · rwa [update_of_ne i] at held
namespace Ties
variable (h : g.Ties κ k.2 P core l v u d site w Begun n) (hs : s ∉ C)
include h hs
theorem store (le : n ≤ n') {view x z} (e : (core s).runs r = .listed o rid view x z) (alive : rid ∈ k.2.lives) (ls) :
    Round g κ k P core l v u d n' s r Begun Begun' site w (.lists ls) := by
  have e' : ((core s).veil k.2).runs r = .listed o rid view 0 z := (congrArg (Stage.veil _) e).trans (if_pos alive)
  have tie := h.book.stage s r; have pr := h.handed.process s r
  rw [e] at tie pr
  replace pr := pr alive
  have none : ((core s).veil k.2).held.isNone = (core s).held.isNone := Option.isNone_map ..
  obtain ⟨_, _, _, j, me, -⟩ := h.book.view _ _ _ tie.2.1
  cases j.symm.trans tie.1
  have seat : s = (o.q.new, o.me.party) := (h.book.joined _ _ _ _ j).1.2.2.1.trans (seat_new _ me)
  simp only [Round, advance, lean, e, e', apply_ite own, own_bind, own_map, none]
  rw [h.bare_seat s]
  refine .after (Q₀ := fun y _ _ y' d' => d = d' ∧ (y = (.dropped, (core s).put r .idle) ∧
      y' = (.dropped, ((core s).veil k.2).put r .idle, u) ∨ (core s).held = Option.none ∧ ∃ t name, y = (.stored t, { (core s).put r .idle with
        held := some ⟨⟨o.me.party, L.t o.q.new, L.n o.q.new, (core s).table, name, x, 0⟩, fun _ => .idle, fun _ => Option.none⟩ }) ∧
      y' = (y.1, { ((core s).veil k.2).put r .idle with held := y.2.held.map State.bare }, u))) (.mapRight (.ite (fun ok => ?_) fun _ => .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩)) ?_
  · iterate 3
      first | refine (Sim.keep hs).bind ?_ | refine (Sim.same (by exact plain_call trivial)).bind ?_
      rintro _ _ _ a b ⟨rfl, rfl⟩
    refine (Sim.same plain_tags).map ?_
    rintro t _ _ a b ⟨rfl, rfl⟩
    exact ⟨rfl, .inr ⟨Option.isNone_iff_eq_none.1 ok.2.2.2, _, _, rfl, rfl⟩⟩
  rintro _ l' v' _ _ - ⟨rfl, ⟨rfl, rfl⟩ | ⟨free, t, name, rfl, rfl⟩⟩
  · exact ⟨_, _, fun _ => val_pure .., h.stop' le (h.live j)⟩
  have target : (boxName F s (g.at' κ d site).table u r o.q).task.target = s.1 := by rw [seat]; rfl
  have party : o.me.party = s.2 := by rw [seat]
  refine ⟨_, _, fun Y => (val_map ..).trans (val_write h.global.e pr (target ▸ party ▸ h.handed.disk s hs free _) _),
    rfl, fun _ _ => ?_, rfl, fun P' t => ?_⟩
  · obtain ⟨y, q⟩ := Option.ne_none_iff_exists'.1 (h.live j)
    exact (h.book.begun _ _ _ q).1
  obtain rfl := t.same (.inr (update_self ..))
  have tb : ((core s).veil k.2).table = (g.at' κ d site).table := (h.book.seat s).2
  dsimp only at t ⊢
  generalize hf : k.2.after C (core s) r _ _ = f' at t ⊢
  have mine : f'.Holds s := by
    rw [← hf, after_stored, e, if_pos (by exact alive), (h.book.seat s).1]
    exact .inr List.mem_cons_self
  refine ⟨?_, ?_⟩
  · have := (veil_put f' (core s) r .idle).trans (congrArg (fun c : Core E L => c.put r (Stage.veil f'.lives .idle))
      (veil_steady h.book t.steady s))
    refine congrArg₂ (Core.mk _ _ _) ?_ ((congrArg Core.runs this).trans (congrArg (update _ r) (if_neg id))).symm
    exact congrArg some (if_pos ((h.book.seat s).1.symm ▸ mine)).symm
  rw [party] at t
  rw [target, party, tb]
  have fresh {r' : ℕ} {a j'} (c : ¬ (r' = s.1 ∧ j' = s.2)) : (if r' = s.1 ∧ a = code (first F (g.at' κ d site).table) name ∧ j' = s.2
      then some x else d.store.2.disk r' a j') = d.store.2.disk r' a j' := if_neg fun z => c ⟨z.1, z.2.2⟩
  refine ⟨update site name (s.1.val, (v'.ring s).rid, code (first F (g.at' κ d site).table) name), h.turn t.grown t.book t.after t.alive t.steady rfl
    (fun r' a j' m => fresh fun c => by simp [c.1, c.2, h.handed.disk s hs free] at m) rfl (fun s' hs' st m => ?_)
    (.inr ⟨free, fun st m _ => ?_⟩) (h.handed.turn h.book t.both t.grown t.after t.near t.steady rfl (fun _ n => update_of_ne n ..) le rfl rfl rfl
      rfl (fun _ _ _ => rfl) (.inl ⟨rfl, rfl⟩) (fun p n => update_of_ne (n (h.live j)) ..)
      (by rw [show (_ : Core E L).runs r = .idle from update_self ..]; trivial) (fun _ _ => .inl)
      ((Nat.add_le_add_left (waiting_put _ _ _ _ False.elim) _).trans h.handed.lists) (fun _ => .inl) fun s' hs' held a => ?_)⟩
  · by_cases c : st.secrets.handle = name
    · obtain ⟨st', m', same⟩ := t.after.stay s' st m
      obtain ⟨a, b⟩ := same_site t.book t.both.1 hs' hs m' (by rw [update_self]; rfl) (same ▸ c)
      have holds := (t.steady.holds s' (Option.isSome_iff_exists.2 ⟨_, m⟩)).1 ((t.alive.same hs' hs
        (Option.isSome_iff_exists.2 ⟨_, m'⟩) (by rw [update_self]; rfl) a b).2 mine)
      rw [(h.members s' hs' st m holds).1, c, update_self, a, ← b, (t.after.kept s' (Option.isSome_iff_exists.2 ⟨_, m⟩)).2]
    · exact update_of_ne c ..
  · cases m
    refine ⟨update_self .., by simp [Ground.Sound, Ground.target, Ground.number, State.bare]; rfl, ?_⟩
    convert Ground.Member.start using 2
    simp only [Ground.secrets, Ground.target, Ground.number, update_self, State.bare, and_self, if_true, Option.getD_some]
    rw [(h.book.seat s).2, show s.1 = o.q.new by rw [seat]]
    rfl
  · have ne : s' ≠ s := by rintro rfl; rw [update_self] at held; cases held
    rw [update_of_ne ne] at held
    exact (fresh fun c => ne (Prod.ext (Fin.ext c.1) c.2)).trans (h.handed.disk s' hs' held a)
theorem round' (fits : Fits C) (le : n ≤ n') (cap : n ≤ 2 ^ 32) (x : Msg kem.CT)
    (boxed : (∃ o t z, (core s).runs r = .greeted o t z) ∨ ((core s).runs r).Live k.2.lives) :
    Round g κ k P core l v u d n' s r Begun Begun' site w x := by
  have e' : ((core s).veil k.2).runs r = ((core s).runs r).veil k.2.lives := rfl
  cases e : (core s).runs r <;> rw [e] at boxed e' <;> cases x
  case greeted.greetings => exact h.join le hs e _ _
  case joined.tags => exact h.deal le hs fits e (boxed.resolve_left nofun) _
  case joined.points => exact h.add le hs e (boxed.resolve_left nofun) _ _
  case added.bytes => exact h.weigh le hs e (boxed.resolve_left nofun) _
  case weighed.tags => exact h.list le hs cap e (boxed.resolve_left nofun) _
  case listed.lists => exact h.store hs le e (boxed.resolve_left nofun) _
  all_goals
    unfold Stage.veil at e'
    split_ifs at e' <;> simp only [Round, advance, lean, e, e', Stage.bare] <;> exact .mapRight (.pure (h.refuse le))
omit hs in
/-- A round of a run that is not live. -/
theorem quietly (le : n ≤ n') {φ out} {x : Stage L} (j : P.joined s r = some (o, rid)) (dead : rid ∉ k.2.lives)
    (no : ∀ t, out ≠ .stored t) (a : ∀ lives, x.Live lives → rid ∈ lives) (b : ∀ f' : Flags L, rid ∉ f'.lives →
      g.Process s (g.at' κ d site).table f' (update core s ((core s).put r x)) l' u d r x) :
    g.Done κ k.2 φ P core l v d n' s r Begun Begun' site w (out, (core s).put r x) l' v' (out, ((core s).veil k.2).put r x, u) d :=
  h.round le no (h.live j) rfl rfl rfl _ keep (fun _ _ => rfl) h.handed.lists fun _ f' t =>
    have dead' : rid ∉ f'.lives := mt (t.steady.lives _ _ _ _ j).1 dead
    ⟨(if_neg fun z => dead' (a _ z)).symm, .inl ⟨(t.after.later.joined _ _ _ j).1.trans j.symm, rfl⟩, b f' dead', fun _ _ => .inl,
      fun _ => .inl⟩
theorem loose (fits : Fits C) (safe : ∀ q y, q.Admits → Tolerated C q.old → k.2.Present C q y → Tolerated C q.new) (le : n ≤ n')
    (x : Msg kem.CT) (dead : ¬ ((core s).runs r).Live k.2.lives) (late : ∀ o t z, (core s).runs r ≠ .greeted o t z) :
    g.Sim κ k s (advance (core s) r x) ((fun y => (y.1, y.2, u)) <$> own (advance ((core s).veil k.2) r x)) l v d w (g.Done κ k.2
      (fun y => k.2.after C (core s) r (.inr (.inr x)) (.inr y.1, y.2)) P core l v d n' s r Begun Begun' site w) := by
  have e' : ((core s).veil k.2).runs r = (core s).runs r := if_neg dead
  have tie := h.book.stage s r
  have none : ((core s).veil k.2).held.isNone = (core s).held.isNone := Option.isNone_map ..
  refine .mapRight ?_
  cases e : (core s).runs r <;> rw [e] at dead e' tie <;> cases x <;>
    simp only [advance, e, e', apply_ite own, own_bind, own_map, none]
  case greeted.greetings => exact (late _ _ _ e).elim
  case joined.tags o rid t =>
    refine .ite (fun _ => .pure (h.stop' le (h.live tie.1))) fun me => .assume fun both => ?_
    refine (Sim.both hs h.book.hid plain_heard (paths_heard fun _ => False)).bind ?_
    rintro y l₁ v₁ _ _ ⟨⟨rfl, rfl⟩, ⟨-, heard⟩, -⟩
    refine .ite (fun ok => ?_) fun _ => .pure (h.stop' le (h.live tie.1))
    have junk : ¬ k.2.Holds (core s).seat := fun z =>
      h.absent fits safe both.1 tie.1 (Nat.not_le.1 me) ((h.book.seat s).1 ▸ z) dead (heard ok)
    rw [show ((core s).veil k.2).held = (core s).held by simp [Core.veil, junk]]
    refine (Sim.same (by exact plain_call trivial)).bind ?_
    rintro _ _ _ a b ⟨rfl, rfl⟩
    refine (Sim.same (by exact plain_whenever fun _ => plain_call dead)).bind ?_
    rintro _ _ _ a b ⟨rfl, rfl⟩
    refine (Sim.same plain_tags).map ?_
    rintro _ _ _ a b ⟨rfl, rfl⟩
    exact h.quietly le tie.1 dead nofun nofun fun _ _ => trivial
  case joined.points o rid x t =>
    refine .ite (fun _ => ?_) fun _ => .pure (h.stop' le (h.live tie.1))
    refine (Sim.same plain_heard).bind ?_
    rintro _ _ _ a b ⟨rfl, rfl⟩
    refine .ite (fun _ => ?_) fun _ => .pure (h.stop' le (h.live tie.1))
    refine (Sim.same (by exact plain_whenever fun _ => plain_call dead)).bind ?_
    rintro _ _ _ a b ⟨rfl, rfl⟩
    refine (Sim.same (by exact plain_call trivial)).bind ?_
    rintro _ _ _ a b ⟨rfl, rfl⟩
    exact .pure (h.quietly le tie.1 dead nofun (fun _ => id) fun _ z y => (z y).elim)
  case added.bytes o rid p b x =>
    refine .ite (fun _ => ?_) fun _ => .pure (h.stop' le (h.live tie.1))
    iterate 2
      refine (Sim.same (by exact plain_call trivial)).bind ?_
      rintro _ _ _ a b ⟨rfl, rfl⟩
    refine (Sim.same plain_tags).map ?_
    rintro _ _ _ a b ⟨rfl, rfl⟩
    exact h.quietly le tie.1 dead nofun (fun _ => id) fun _ z y => (z y).elim
  case weighed.tags o rid view p ws t =>
    refine (Sim.same plain_heard).bind ?_
    rintro _ _ _ a b ⟨rfl, rfl⟩
    exact .ite (fun _ => .pure (h.quietly le tie.1 dead nofun (fun _ => id) fun _ z y => (z y).elim))
      fun _ => .pure (h.stop' le (h.live tie.1))
  case listed.lists o rid view x z ls =>
    refine .ite (fun ok => ?_) fun _ => .pure (h.stop' le (h.live tie.1))
    iterate 3
      refine (Sim.same (by exact plain_call trivial)).bind ?_
      rintro _ _ _ a b ⟨rfl, rfl⟩
    refine (Sim.same plain_tags).map ?_
    rintro _ l' v' a b ⟨rfl, rfl⟩
    have free := Option.isNone_iff_eq_none.1 ok.2.2.2
    refine ⟨rfl, fun _ _ => ?_, rfl, fun P' t => ?_⟩
    · obtain ⟨y, q⟩ := Option.ne_none_iff_exists'.1 (h.live tie.1)
      exact (h.book.begun _ _ _ q).1
    obtain rfl := t.same (.inr (update_self ..))
    have same : ∀ c, k.2.after (kem := kem) C (core s) r (.inr (.inr (.lists ls))) (.inr (.stored a), c) = k.2 := fun c => by
      rw [after_stored, e, if_neg dead]
    simp only [same] at t ⊢
    have junk : ¬ k.2.Holds s := fun z => by
      obtain ⟨_, _, _, j, me, -⟩ := h.book.view _ _ _ tie.2.1
      cases j.symm.trans tie.1
      obtain ⟨-, ok, seat, -⟩ := (h.book.joined _ _ _ _ j).1
      rcases z with z | z
      · rw [seat, seat_new _ me] at z
        exact absurd ((show o.q.new = 0 from z) ▸ ok.2.2) (Fin.not_lt_zero _)
      · simpa [free] using ((h.alive.holders s).1 z).2.2.1
    refine ⟨?_, site, h.turn t.grown t.book t.after t.alive t.steady rfl .rfl rfl (fun _ _ _ _ => rfl)
      (.inr ⟨free, fun _ _ z => (junk z).elim⟩) (h.handed.turn h.book t.both t.grown t.after t.near t.steady rfl
        (fun _ n => update_of_ne n ..) le rfl rfl rfl rfl (fun _ _ _ => rfl) (.inl ⟨rfl, rfl⟩) (fun _ _ => rfl)
        (by rw [show (_ : Core E L).runs r = .idle from update_self ..]; trivial) (fun _ _ => .inl) h.handed.lists (fun _ => .inl)
        fun s' hs' held => ?_)⟩
    · refine congrArg₂ (Core.mk _ _ _) ?_ ((congrArg Core.runs (veil_put k.2 (core s) r .idle)).trans
        (congrArg (update _ r) (if_neg id))).symm
      exact congrArg some (if_neg ((h.book.seat s).1.symm ▸ junk)).symm
    · have ne : s' ≠ s := by rintro rfl; rw [update_self] at held; cases held
      rw [update_of_ne ne] at held
      exact h.handed.disk s' hs' held
  all_goals exact .pure (h.refuse le)
/-- The process of a run that begins. -/
theorem opens {q : Request L} {me} (ok : q.Admits) (e : (core s).role q = some me) {β : Type} (c : Option ℕ → Mixed L kem C β) (Y) :
    let U := q.below F (g.at' κ d site).table
    Hop.val (g.rightAsk κ k s) Y (if me.val < 128 ∧ k.2.Holds s then Option.join <$> hand (.startOld U me.party) >>= c
      else Option.join <$> hand (.startNew { U with target := s.1 } me.party) >>= c) (v', g.up κ d w) =
    Hop.val (g.rightAsk κ k s) Y (c (some d.store.2.next)) (v', g.up κ ⟨(d.store.1, d.store.2.start (if me.val < 128 ∧ k.2.Holds s then
      .old U me.party ((core s).held.elim 0 (·.secrets.share)) else .new { U with target := s.1 } me.party)), d.reads⟩ w) := by
  obtain ⟨⟨-, -, seat, role⟩, owns, -⟩ := h.book.role (a := ⟨l, v, []⟩) (fresh := 0) hs ok e
  dsimp only at seat role ⊢
  split_ifs with lt
  · obtain ⟨lt, holds⟩ := lt
    rw [seat_old _ lt] at seat
    have mem := (role.resolve_right fun z => absurd z.1 (by omega)).2
    obtain ⟨st, m, name⟩ := owns lt
    obtain ⟨a, b | b⟩ := h.members s hs st m holds
    swap
    · have := ok.1 _ mem; have := b.2.1
      rw [seat] at b this
      rw [show q.old = 0 from b.1] at *
      exact absurd ‹_ < _› (Nat.not_lt.2 this)
    have share := congrArg Secrets.share b.2.secrets
    obtain ⟨y, disk⟩ := Option.isSome_iff_exists.1 b.1
    simp only [Ground.secrets, Ground.target, Ground.number, a] at share disk
    rw [disk] at share
    refine (val_bind ..).trans <| (val_map ..).trans (val_startOld (U := q.below F _) h.global.e ?_
      ⟨⟨ok.1, ok.2.1⟩, mem, ok.1 _ mem, fun z => hs ?_⟩ _)
    · rw [show (core s).held = some st from m]
      rw [name, seat] at disk
      exact disk.trans (congrArg some share.symm)
    · rw [seat]; exact kept_sub z
  · have party : me.party = s.2 ∧ s.2.val < L.n s.1 := by
      rcases role with z | z
      · rw [seat, seat_old _ z.1]; exact ⟨rfl, ok.1 _ z.2⟩
      · rw [seat, seat_new _ z.1]; exact ⟨rfl, z.2⟩
    rw [party.1]
    exact (val_bind ..).trans <| (val_map ..).trans (val_startNew (U := { q.below F _ with target := s.1 }) h.global.e
      ⟨⟨ok.1, ok.2.1⟩, party.2, fun z => hs (kept_sub z)⟩ _)
end Ties
end Tables
theorem hands : Hands := by
  intro E L kem F C g κ k s r x P core l v u d site w Begun Begun' n n' fits h hs safe quiet begun once le cap
  have le' : n ≤ n' := (Nat.le_add_right ..).trans le
  have ends := (h.book.step (a := ⟨l, v, []⟩) begun hs x once).and (living E L kem F C k.2 P core ⟨l, v, []⟩ _ Begun Begun' s r x
    h.book h.alive hs fun a b c e => (once a b c e).1)
  refine (Tables.Sim.paths hs h.book.hid ends (P := fun y l' v' y' d' => ∃ z z', y = (.inr z, y.2) ∧ y' = (.inr z', y'.2) ∧
    g.Done κ k.2 (fun y => k.2.after C (core s) r x (.inr y.1, y.2)) P core l v d n' s r Begun Begun' site w (z, y.2) l' v'
      (z', y'.2) d') ?_).mono ?_
  swap
  · rintro ⟨_, c⟩ l' v' ⟨_, c'⟩ d' both ⟨⟨z, z', a, b, out, stored, e, rest⟩, ⟨⟨grown, p⟩, q⟩, -⟩
    cases a; cases b; cases out
    obtain ⟨P', book, after, near, nonce, -⟩ := p both
    obtain ⟨alive, steady⟩ := q both P' book after near nonce.2
    obtain ⟨veil, site', ties, sites⟩ := rest P' ⟨book, after, near, nonce.1, nonce.2, grown, both, alive, steady⟩
    exact ⟨rfl, veil, rfl, fun t m => stored t (Sum.inr.inj m), grown.1, e, fun s' _ => veil_steady h.book steady s', P', site', ties,
      after, near, steady, sites⟩
  have refuse := Tables.Sim.pure (g := g) (κ := κ) (k := k) (s := s) (w := w) (l := l) (v := v) (d := d) (x := (.inr .refused, core s))
    (y := (.inr .refused, (core s).veil k.2, u)) (P := fun (y : (Output ⊕ Reply kem.CT) × Core E L) l' v' (y' : (Output ⊕ Reply kem.CT) × Core E L × Ghost L) d' =>
      ∃ z z', y = (.inr z, y.2) ∧ y' = (.inr z', y'.2) ∧ g.Done κ k.2 (fun y => k.2.after C (core s) r x (.inr y.1, y.2)) P core l v d
        n' s r Begun Begun' site w (z, y.2) l' v' (z', y'.2) d') ⟨_, _, rfl, rfl, h.refuse le'⟩
  have role (q : Request L) : ((core s).veil k.2).role q = (core s).role q := by
    have : (Option.map (·.secrets.handle) ((core s).veil k.2).held) = (core s).held.map (·.secrets.handle) := by
      simp only [Core.veil, Option.map_map]
      exact congrArg (Option.map · _) (funext fun st => by dsimp only [comp]; split_ifs <;> rfl)
    simp only [Core.role, this]
    simp only [Core.veil, Option.isNone_map]
  have act : action ((core s).veil k.2) x = action (core s) x := rfl
  unfold steer Boxed Core.step slim
  dsimp only
  rw [act]
  cases e : action (core s) x with
  | none => rw [if_pos trivial]; exact refuse
  | some y => cases y with
    | sign y => exact (quiet y e).elim
    | msg y =>
      obtain rfl := action_msg e
      by_cases boxed : (∃ o t z, (core s).runs r = .greeted o t z) ∨ ((core s).runs r).Live k.2.lives
      · rw [if_pos]
        · exact (h.round' hs fits le' (le'.trans cap) y boxed).map fun _ _ _ _ _ z => ⟨_, _, rfl, rfl, z⟩
        · rw [show ((core s).veil k.2).runs r = ((core s).runs r).veil k.2.lives from rfl]
          rcases boxed with ⟨_, _, _, z⟩ | z
          · rw [z, Stage.veil, if_neg (by exact id)]; trivial
          · rw [Stage.veil, if_pos z]
            revert z
            cases (core s).runs r <;> first | exact id | exact fun _ => trivial
      · rw [if_neg, own_map, Text.map_twice]
        · have := h.loose (Begun' := Begun') hs fits safe le' y (fun z => boxed (.inr z)) fun o t z a => boxed (.inl ⟨o, t, z, a⟩)
          intro X Y lost ends
          rw [val_map, val_map]
          exact (this _ (fun b t => Y (.inr b.1, b.2) t) (fun _ _ _ => lost _ _ _)
            fun _ _ _ _ _ z => ends _ _ _ _ _ ⟨_, _, rfl, rfl, z⟩).trans_eq (val_map ..)
        · rw [show ((core s).veil k.2).runs r = ((core s).runs r).veil k.2.lives from rfl, Stage.veil, if_neg fun z => boxed (.inr z)]
          revert boxed
          cases (core s).runs r <;> first | exact fun b _ => b (.inl ⟨_, _, _, rfl⟩) | exact fun b z => b (.inr z)
    | start q =>
      obtain ⟨_, _, _, rfl⟩ := Book.start_left e
      obtain ⟨new, now⟩ := once _ _ _ rfl
      rw [if_pos trivial]
      refine .ite (fun ok => ?_) fun _ => refuse
      rw [role]
      cases z : (core s).role q with
      | none => exact refuse
      | some me =>
        have greets := h.book.greet (a := ⟨l, v, []⟩) begun hs new now ok z
        have same : greet (CT := kem.CT) ((core s).veil k.2) r q me = Prod.map id (Core.veil k.2) <$> greet (core s) r q me := by
          simp only [greet, Text.then_map, Text.map_done, Prod.map, veil_put, id, Stage.veil, Stage.bare, ite_self]
          rfl
        have plain : Plain k.2 (greet (CT := kem.CT) (core s) r q me) := fun _ => plain_hash.bind fun _ =>
          Plain.bind (plain_call trivial) fun _ => Plain.bind (plain_whenever fun _ => plain_call trivial) fun _ => trivial
        intro X Y lost ends
        simp only [Option.elim, same, own_map]
        rw [val_map, Text.map_then, h.bare_seat s, show ((core s).veil k.2).table = (g.at' κ d site).table from (h.book.seat s).2]
        refine Tables.Sim.after (Tables.Sim.both hs h.book.hid plain greets) ?_ _ Y (fun _ _ _ => lost _ _ _)
          fun _ _ _ _ _ => ends _ _ _ _ _
        rintro _ l' v' _ _ both ⟨⟨rfl, rfl⟩, ⟨-, fresh, tid, x, caps, rfl, runs⟩, -⟩
        refine ⟨_, _, fun Y => (h.opens hs ok z _ _).trans (val_pure ..), ?_⟩
        refine ⟨_, _, rfl, rfl, rfl, nofun, rfl, fun P' t => ⟨?_, site, ?_⟩⟩
        · refine (veil_put ..).trans (Eq.trans ?_ (veil_put ..).symm)
          rw [veil_steady h.book t.steady]
          simp only [Stage.veil, Stage.bare, ite_self]
        obtain ⟨⟨-, -, seat, part⟩, owns, -⟩ := h.book.role (a := ⟨l, v, []⟩) (fresh := fresh) hs ok z
        refine h.turn t.grown t.book t.after t.alive t.steady rfl .rfl rfl (fun _ _ _ _ => rfl) (.inl rfl)
          (h.handed.start h.book t.book both runs t.after t.near t.steady ?_ rfl le fun holds => ?_)
        · cases n : P.nonce s r with
          | none => rfl
          | some y => exact (new (h.book.begun _ _ _ n).1).elim
        by_cases lt : me.val < 128
        · obtain ⟨_, m, -⟩ := owns lt
          rw [if_pos ⟨lt, (t.steady.holds _ (Option.isSome_iff_exists.2 ⟨_, m⟩)).1 (holds lt)⟩, if_pos lt]
        · rw [if_neg fun a => lt a.1, if_neg lt, show s.1 = q.new by rw [seat, seat_new _ (Nat.not_lt.1 lt)]]
          rfl
end Graupel.Reshare.Mirror
