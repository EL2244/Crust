import Graupel.Proof.Top.MirRel
/-! # Graupel: what a step leaves unchanged -/
noncomputable section
namespace Graupel
open Classical Function
variable {E : Evaluator}
theorem bare_put (s : State E) (r x) : (s.put r x).bare = s.bare.put r x.bare := by
  unfold State.put State.bare; congr 1; exact (comp_update Run.bare ..)
theorem bare_store (s : State E) (rid b) : (s.store rid b).bare = s.bare.store rid b.bare := by
  unfold State.store State.bare; congr 1; exact (comp_update (Option.map Batch.bare) ..)
theorem bare_alive (s : State E) (rid) : s.bare.Alive rid ↔ s.Alive rid := by
  unfold State.Alive State.bare
  rcases h : s.batch rid with _ | _ | _ | _ <;> simp [h, Batch.bare]
/-- The batch on which a run signs. -/
def Run.rid : Run E → Option Digest | .opened _ rid .. | .told _ rid .. => some rid | _ => none
/-- The attempts that a batch still holds. -/
def Batch.Holds : Batch E → Attempt → Prop
  | .committed _ kept, a => (kept a).isSome | .ready _ _ _ kept, a => (kept a).isSome | .dropped, _ => False
/-- The batch stands and was not dropped. -/
def State.Live (s : State E) (rid : Digest) : Prop := ∃ b ∈ s.batch rid, b ≠ .dropped
theorem State.Alive.live {s : State E} {rid} (h : s.Alive rid) : s.Live rid := let ⟨_, _, _, _, e⟩ := h; ⟨_, e, nofun⟩
end Graupel
end
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {w w' w'' : Under E T N C} {n m : ℕ} {l l' : Seen E} {i : Party}

/-- The changes from w to w' lie within the run n below, apart from the list of inputs and the list of signing runs. -/
structure Touch (w w' : Under E T N C) (n : ℕ) : Prop where
  (e : w'.mem.e = w.mem.e) (next : w'.mem.next = w.mem.next)
  other : ∀ m, m ≠ n → w'.mem.run m = w.mem.run m ∧ w'.mem.toward m = w.mem.toward m ∧ w'.mem.tries m = w.mem.tries m ∧
    ∀ a u, w'.drawn (m, a, u) = w.drawn (m, a, u)
  task : (w'.mem.run n).task = (w.mem.run n).task
  lots : ∀ U ∈ (w.mem.run n).task, ∀ h, h.2.val < n ∨ n + U.nb < h.2.val → w'.lots h = w.lots h
theorem Touch.refl (w : Under E T N C) (n : ℕ) : Touch w w n :=
  ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, rfl, fun _ _ _ _ => rfl⟩
theorem Touch.trans (a : Touch w w' n) (b : Touch w' w'' n) : Touch w w'' n :=
  ⟨b.e.trans a.e, b.next.trans a.next, fun m h => let x := a.other m h; let y := b.other m h
    ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, fun _ _ => (y.2.2.2 ..).trans (x.2.2.2 ..)⟩,
    b.task.trans a.task, fun U u h o => (b.lots U (a.task ▸ u) h o).trans (a.lots U u h o)⟩
theorem Touch.tasks (a : Touch w w' n) (m : ℕ) : (w'.mem.run m).task = (w.mem.run m).task := by
  by_cases h : m = n
  exacts [h ▸ a.task, by rw [(a.other m h).1]]
theorem Agree.refl (w : Under E T N C) (n : ℕ) : Agree w w n := ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
/-- Attempt a of the run n reads the same in both states. -/
def Same (w w' : Under E T N C) (n : ℕ) (a : Attempt) : Prop :=
  w'.mem.tries n a = w.mem.tries n a ∧ ∀ u, w'.drawn (n, a, u) = w.drawn (n, a, u)
theorem Agree.same (h : Agree w w' n) (a : Attempt) : Same w w' n a := ⟨congrFun h.tries a, h.drawn a⟩
theorem task_of_seat (h : seat (w.mem.run n) = some i) : (w.mem.run n).task.isSome := by
  cases e : w.mem.run n <;> first | rfl | (rw [e] at h; cases h)
theorem handle_snd {k r h} (e : h ∈ handle (C := caps) (E := engine) k r) : h.1 = k ∧ h.2.val = r := by
  unfold handle at e; split_ifs at e; cases e; exact ⟨rfl, rfl⟩; cases e
theorem handle_some (k) {r : ℕ} (h : r < 2 ^ 64) : ∃ x, handle (C := caps) (E := engine) k r = some x := ⟨_, dif_pos h⟩
theorem has_le {t : Task} {a : Attempt} (h : t.Has a) : a.val / 7 ≤ t.extra := by unfold Task.Has at h; omega
/-- Two attempts of one run have two handles. -/
theorem handle_ne {a a' : Attempt} {h h'} (e : h ∈ handle (C := caps) (E := engine) (some (position a)) (n + a / 7))
    (e' : h' ∈ handle (C := caps) (E := engine) (some (position a')) (n + a' / 7)) (ne : a ≠ a') : h ≠ h' := by
  rintro rfl
  have x := (handle_snd e).2.symm.trans (handle_snd e').2
  have y := congrArg Fin.val (Option.some.inj ((handle_snd e).1.symm.trans (handle_snd e').1))
  simp only [position, Fin.ofNat] at y
  exact ne (Fin.ext (by omega))
namespace Ground
variable {G : Ground F T N C} {t : Task} {s s' : State E} {g g' : Numbers} {r : ℕ} {rid : Digest}

/-! ## The state as a whole -/
theorem Global.agree (h : G.Global l w) (a : Touch w w' n) (has : (w.mem.run n).task.isSome) (ne : m ≠ n) : Agree w w' m := by
  obtain ⟨U, u⟩ := Option.isSome_iff_exists.1 has
  have o := a.other m ne
  refine ⟨o.1, o.2.1, o.2.2.1, o.2.2.2, fun U' u' x lo hi => a.lots U u x ?_⟩
  rcases lt_or_gt_of_ne ne with c | c
  · exact .inl (hi.trans_lt ((h.spaced m U' u').2 n c has))
  · exact .inr (((h.spaced n U u).2 m c (by rw [u']; rfl)).trans_le lo)
theorem Global.frame (h : G.Global l w) (a : Touch w w' n) (own : seat (w.mem.run n) = some i) : Frame w w' i :=
  fun _ _ e ne => h.agree a (task_of_seat own) fun c => ne (by subst c; exact Option.some.inj (e.symm.trans own))
theorem Fit.mono {x} (h : G.Fit l x) (sub : l ⊆ l') : G.Fit l' x := ⟨h.1, fun y m => sub (h.2 y m)⟩
theorem Global.touch (h : G.Global l w) (a : Touch w w' n) (has : (w.mem.run n).task.isSome) (sub : l ⊆ l')
    (new : ∀ x ∈ w'.inputs, x ∈ w.inputs ∨ G.Fit l' x) : G.Global l' w' := by
  obtain ⟨U, u⟩ := Option.isSome_iff_exists.1 has
  have lt := (h.spaced n U u).1
  refine ⟨a.e ▸ h.e, a.next ▸ h.cap, fun m b => ?_, fun x b => ?_, fun m V v => ?_, fun m V v => ?_,
    fun x b => (new x b).elim (fun c => (h.inputs x c).mono sub) id⟩
  · rw [a.next] at b
    have o := a.other m (by omega); have f := h.fresh m b
    exact ⟨o.1.trans f.1, o.2.2.1 ▸ f.2.1, fun _ _ => (o.2.2.2 ..).trans (f.2.2 ..)⟩
  · rw [a.next] at b; exact (a.lots U u x (.inr (by omega))).trans (h.lots x b)
  · rw [a.tasks] at v; rw [a.next]
    exact ⟨(h.spaced m V v).1, fun k c d => (h.spaced m V v).2 k c (a.tasks k ▸ d)⟩
  · rw [a.tasks] at v; obtain ⟨t, e, c⟩ := h.tasks m V v; exact ⟨t, e, sub c⟩

/-! ## Ties -/
theorem Batched.mono {B} (h : G.Batched l t rid B) (sub : l ⊆ l') : G.Batched l' t rid B :=
  ⟨h.1, h.2.1, sub h.2.2.1, sub h.2.2.2.1, sub h.2.2.2.2⟩
theorem Batched.task {B} (h : G.Batched l t rid B) : B.task = G.task t := by obtain ⟨⟨_, _, rfl⟩, -⟩ := h; rfl
theorem Waved.mono {W} (h : G.Waved l i t rid W) (sub : l ⊆ l') : G.Waved l' i t rid W :=
  ⟨h.1, h.2.1.mono sub, h.2.2.1, sub h.2.2.2.1, sub h.2.2.2.2⟩
theorem Started.keep (h : G.Started l w i t n) (sub : l ⊆ l') (e : w'.mem.toward n = w.mem.toward n) : G.Started l' w' i t n :=
  ⟨e.trans h.1, h.2.1, h.2.2.1, sub h.2.2.2⟩
theorem Dithered.keep {a k b} (h : G.Dithered w i t n a k b) (e : Same w w' n a) : G.Dithered w' i t n a k b := by
  simpa only [Dithered, e.2] using h
theorem Waits.keep {a k c} (h : G.Waits w i t n a k c) (e : Same w w' n a)
    (lot : ∀ x ∈ handle (C := caps) (E := engine) (some (position a)) (n + a / 7), w'.lots x = w.lots x) : G.Waits w' i t n a k c :=
  ⟨e.1.trans h.1, h.2.1.keep e, h.2.2.1, let ⟨x, m, u⟩ := h.2.2.2; ⟨x, m, (lot x m).trans u⟩⟩
theorem _root_.Graupel.Mirror.Agree.lot (h : Agree w w' n) (e : (w.mem.run n).task = some (G.task t)) {a : Attempt} (has : t.Has a) :
    ∀ x ∈ handle (C := caps) (E := engine) (some (position a)) (n + a / 7), w'.lots x = w.lots x := fun x m =>
  h.lots _ e x (by rw [(handle_snd m).2]; omega) (by rw [(handle_snd m).2]; exact Nat.add_le_add_left (has_le has) _)
theorem _root_.Graupel.Mirror.Unused.keep (h : Unused w t n) (a : Agree w w' n) (e : (w.mem.run n).task = some (G.task t)) :
    Unused w' t n := ⟨a.tries ▸ h.1, fun _ _ => (a.drawn ..).trans (h.2.1 ..), fun b c x m => (a.lot e c x m).trans (h.2.2 b c x m)⟩
theorem TieBatch.keep {b} (h : G.TieBatch l w i n rid b) (sub : l ⊆ l') (run : w'.mem.run n = w.mem.run n)
    (tw : w'.mem.toward n = w.mem.toward n) (same : ∀ a, b.Holds a → Same w w' n a ∧
      ∀ x ∈ handle (C := caps) (E := engine) (some (position a)) (n + a / 7), w'.lots x = w.lots x) : G.TieBatch l' w' i n rid b := by
  cases b with
  | committed t kept =>
    obtain ⟨a, B, b, c, d, e⟩ := h
    exact ⟨a.keep sub tw, B, run.trans b, c.mono sub, d, fun k v m =>
      let y := same k (by show (kept k).isSome; rw [m]; rfl); (e k v m).keep y.1 y.2⟩
  | ready t view x kept =>
    obtain ⟨a, B, b, c, d, e, f, u⟩ := h
    exact ⟨a.keep sub tw, B, run.trans b, c.mono sub, d, e, sub f, fun k v m =>
      let y := same k (by show (kept k).isSome; rw [m]; rfl); let ⟨z, q⟩ := u k v m; ⟨z, q.keep y.1 y.2⟩⟩
  | dropped => trivial
theorem TieBatch.agree {b} (h : G.TieBatch l w i n rid b) (sub : l ⊆ l') (a : b ≠ .dropped → Agree w w' n) :
    G.TieBatch l' w' i n rid b := by
  cases b with
  | committed t kept =>
    refine h.keep sub (a nofun).run (a nofun).toward fun k m => ⟨(a nofun).same k, ?_⟩
    obtain ⟨-, B, b, c, d, -⟩ := h
    exact (a nofun).lot (by rw [b, ← c.task]; rfl) ((d k).1 m)
  | ready t view x kept =>
    refine h.keep sub (a nofun).run (a nofun).toward fun k m => ⟨(a nofun).same k, ?_⟩
    obtain ⟨-, B, b, c, -, -, -, u⟩ := h
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 m
    obtain ⟨_, q⟩ := u k v e
    exact (a nofun).lot (by rw [b, ← c.task]; rfl) q.2.2.1
  | dropped => trivial
theorem TieRun.keep {x} (h : G.TieRun l w i s g r x) (sub : l ⊆ l')
    (early : x.Early → g'.run r = g.run r ∧ Agree w w' (g.run r))
    (gone : ∀ rid ∈ x.rid, s.batch rid = some .dropped → s'.batch rid = some .dropped)
    (live : ∀ rid ∈ x.rid, s.Alive rid → s'.batch rid = some .dropped ∨
      s'.Alive rid ∧ g'.batch rid = g.batch rid ∧ ∀ a, x.Holds rid a → Same w w' (g.batch rid) a) : G.TieRun l' w' i s' g' r x := by
  cases x with
  | coinCommitted t _ tid o c =>
    obtain ⟨e, a⟩ := early trivial
    obtain ⟨h1, h2, h3, h4, x, m, u⟩ := h
    refine ⟨e ▸ h1.keep sub a.toward, h2, e ▸ a.run.trans h3, e ▸ h4.keep a (by rw [h3]; rfl), x, e ▸ m, Eq.trans ?_ u⟩
    exact a.lots _ (by rw [h3]; rfl) x (handle_snd m).2.ge ((handle_snd m).2.trans_le (Nat.le_add_right ..))
  | coinOpened t _ tid o L =>
    obtain ⟨e, a⟩ := early trivial
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨e ▸ h1.keep sub a.toward, h2, e ▸ a.run.trans h3, e ▸ h4.keep a (by rw [h3]; rfl), h5⟩
  | opened t rid view μ x kept =>
    rcases h with h | ⟨al, W, h1, h2, h3, h4, h5⟩
    · exact .inl (gone rid rfl h)
    refine (live rid rfl al).imp_right fun ⟨al', e, a⟩ => ⟨al', W, h1.mono sub, h2, h3, h4, fun k v m => ?_⟩
    have y := a k ⟨rfl, by rw [m]; rfl⟩
    rw [e]; exact ⟨(h5 k v m).1, y.1.trans (h5 k v m).2.1, (h5 k v m).2.2.keep y⟩
  | told t rid view kept =>
    rcases h with h | ⟨al, W, o, h1, h2, h3, h5⟩
    · exact .inl (gone rid rfl h)
    refine (live rid rfl al).imp_right fun ⟨al', e, a⟩ => ⟨al', W, o, h1.mono sub, h2, sub h3, fun k v m => ?_⟩
    have y := a k ⟨rfl, by rw [m]; rfl⟩
    rw [e]; exact ⟨y.1.trans (h5 k v m).1, (h5 k v m).2.keep y⟩
  | _ => trivial

/-! ## Different runs and batches of a party have different runs below -/
theorem Member.ofEarly (h : G.Member l w i s g) (e : (s.run r).Early) :
    ∃ U, (∃ c, w.mem.run (g.run r) = .sealed i U c) ∨ ∃ L, w.mem.run (g.run r) = .listed i U L := by
  have := h.runs r
  cases x : s.run r <;> rw [x] at e this <;> first | exact e.elim | skip
  exacts [⟨_, .inl ⟨_, this.2.2.1⟩⟩, ⟨_, .inr ⟨_, this.2.2.1⟩⟩]
theorem Member.ofLive (h : G.Member l w i s g) (e : s.Live rid) : ∃ B, rid = B.rid (links F T N C) ∧
    (w.mem.run (g.batch rid) = .fixed i B ∨ ∃ x, w.mem.run (g.batch rid) = .ready i B x) := by
  obtain ⟨b, m, ne⟩ := e
  have := h.batches rid b m
  cases b with
  | committed => obtain ⟨-, B, a, c, -⟩ := this; exact ⟨B, c.2.1, .inl a⟩
  | ready => obtain ⟨-, B, a, c, -⟩ := this; exact ⟨B, c.2.1, .inr ⟨_, a⟩⟩
  | dropped => exact (ne rfl).elim
theorem Member.seat_early (h : G.Member l w i s g) (e : (s.run r).Early) : seat (w.mem.run (g.run r)) = some i := by
  obtain ⟨_, ⟨_, a⟩ | ⟨_, a⟩⟩ := h.ofEarly e <;> rw [a] <;> rfl
theorem Member.seat_live (h : G.Member l w i s g) (e : s.Live rid) : seat (w.mem.run (g.batch rid)) = some i := by
  obtain ⟨_, -, a | ⟨_, a⟩⟩ := h.ofLive e <;> rw [a] <;> rfl
theorem Member.early_ne (h : G.Member l w i s g) (e : (s.run r).Early) (e' : s.Live rid) : g.run r ≠ g.batch rid := fun c => by
  obtain ⟨_, ⟨_, a⟩ | ⟨_, a⟩⟩ := h.ofEarly e <;> obtain ⟨_, -, b | ⟨_, b⟩⟩ := h.ofLive e' <;> rw [c, b] at a <;> cases a
theorem Member.live_ne {rid'} (h : G.Member l w i s g) (e : s.Live rid) (e' : s.Live rid') (ne : rid ≠ rid') :
    g.batch rid ≠ g.batch rid' := fun c => by
  obtain ⟨_, x, a | ⟨_, a⟩⟩ := h.ofLive e <;> obtain ⟨_, y, b | ⟨_, b⟩⟩ := h.ofLive e' <;> rw [c, b] at a <;> cases a <;>
    exact ne (x.trans y.symm)
/-- A party's ties stay if the runs below at that party are unchanged. -/
theorem Member.frame (h : G.Member l w i s g) (sub : l ⊆ l') (a : ∀ n, seat (w.mem.run n) = some i → Agree w w' n) :
    G.Member l' w' i s g :=
  ⟨h.secrets, fun r => (h.runs r).keep sub (fun e => ⟨rfl, a _ (h.seat_early e)⟩) (fun _ _ => id)
    fun _ _ al => .inr ⟨al, rfl, fun k _ => (a _ (h.seat_live al.live)).same k⟩,
    fun rid b m => (h.batches rid b m).agree sub fun ne => a _ (h.seat_live ⟨b, m, ne⟩), h.early, h.apart⟩
theorem TieRun.move {x} (h : G.TieRun l w i s g r x) (early : x.Early → g'.run r = g.run r)
    (late : ∀ rid ∈ x.rid, s'.batch rid = s.batch rid ∧ g'.batch rid = g.batch rid) : G.TieRun l w i s' g' r x :=
  h.keep (List.Subset.refl _) (fun e => ⟨early e, .refl ..⟩) (fun rid m e => (late rid m).1.trans e)
    fun rid m al => .inr ⟨by unfold State.Alive at *; rwa [(late rid m).1], (late rid m).2, fun k _ => (Agree.refl ..).same k⟩
/-- A change within the run below of an early run r keeps all other ties of the party. -/
theorem Member.offRun (h : G.Member l w i s g) (all : G.Global l w) (e : (s.run r).Early) (a : Touch w w' (g.run r)) (sub : l ⊆ l') :
    (∀ r', r' ≠ r → G.TieRun l' w' i s g r' (s.run r')) ∧ ∀ rid, ∀ b ∈ s.batch rid, G.TieBatch l' w' i (g.batch rid) rid b := by
  have has := task_of_seat (h.seat_early e)
  exact ⟨fun r' ne => (h.runs r').keep sub (fun e' => ⟨rfl, all.agree a has fun c => ne (h.early _ _ e' e c)⟩) (fun _ _ => id)
    fun _ _ al => .inr ⟨al, rfl, fun k _ => (all.agree a has (h.early_ne e al.live).symm).same k⟩,
    fun rid b m => (h.batches rid b m).agree sub fun ne => all.agree a has (h.early_ne e ⟨b, m, ne⟩).symm⟩
/-- A change within the run below of a batch keeps the ties of the other batches, and of the runs that sign on them. -/
theorem Member.offBatch (h : G.Member l w i s g) (all : G.Global l w) (e : s.Live rid) (a : Touch w w' (g.batch rid)) (sub : l ⊆ l') :
    (∀ r, (s.run r).rid ≠ some rid → G.TieRun l' w' i s g r (s.run r)) ∧
    ∀ rid', rid' ≠ rid → ∀ b ∈ s.batch rid', G.TieBatch l' w' i (g.batch rid') rid' b := by
  have has := task_of_seat (h.seat_live e)
  exact ⟨fun r ne => (h.runs r).keep sub (fun e' => ⟨rfl, all.agree a has (h.early_ne e' e)⟩) (fun _ _ => id)
    fun _ m al => .inr ⟨al, rfl, fun k _ => (all.agree a has (h.live_ne al.live e fun c => ne (c ▸ m))).same k⟩,
    fun rid' ne b m => (h.batches rid' b m).agree sub fun ne' => all.agree a has (h.live_ne ⟨b, m, ne'⟩ e ne)⟩

/-! ## Steps that refuse, stop or drop -/
theorem Logs.same {x out} (e : w'.mem.log = w.mem.log) : G.Logs w w' i x out l := fun _ m => .inl (e ▸ m)
theorem Post.refuse {x out} (all : G.Global l w) (h : G.Member l w i s g) : G.Post i x w (out, s) l (out, s.bare, g) w :=
  ⟨rfl, rfl, all, h, fun _ _ _ _ => .refl .., Nat.le_add_right .., .same rfl⟩
theorem early_idle {r' : ℕ} (e : ((s.put r .idle).run r').Early) : r' ≠ r ∧ (s.run r').Early := by
  by_cases c : r' = r
  · subst c; simp [State.put, Run.Early] at e
  · exact ⟨c, by simpa [State.put, c] using e⟩
theorem holds_idle {r' : ℕ} {a} (e : ((s.put r .idle).run r').Holds rid a) : r' ≠ r ∧ (s.run r').Holds rid a := by
  by_cases c : r' = r
  · subst c; simp [State.put, Run.Holds] at e
  · exact ⟨c, by simpa [State.put, c] using e⟩
theorem Post.stop {x out} (all : G.Global l w) (h : G.Member l w i s g) (e : (s.run r).Early) (a : Touch w w' (g.run r))
    (sub : l ⊆ l') (inputs : w'.inputs = w.inputs) (log : w'.mem.log = w.mem.log) :
    G.Post i x w (out, s.put r .idle) l' (out, s.bare.put r .idle, g) w' := by
  have o := h.offRun all e a sub
  refine ⟨rfl, (bare_put s r .idle).symm, all.touch a (task_of_seat (h.seat_early e)) sub fun x m => .inl (inputs ▸ m),
    ⟨h.secrets, fun r' => ?_, o.2, fun _ _ b c => h.early _ _ (early_idle b).2 (early_idle c).2,
      fun _ _ _ _ b c => h.apart _ _ _ _ (holds_idle b).2 (holds_idle c).2⟩,
    all.frame a (h.seat_early e), a.next.trans_le (Nat.le_add_right ..), .same log⟩
  by_cases c : r' = r
  · subst c; simp only [State.put, update_self]; trivial
  · simp only [State.put, update_of_ne c]; exact (o.1 r' c).move (fun _ => rfl) fun _ _ => ⟨rfl, rfl⟩
theorem Post.drop {x out} (all : G.Global l w) (h : G.Member l w i s g) (e : s.Live rid) (a : Touch w w' (g.batch rid))
    (sub : l ⊆ l') (inputs : w'.inputs = w.inputs) (log : w'.mem.log = w.mem.log) :
    G.Post i x w (out, (s.put r .idle).store rid .dropped) l' (out, (s.bare.put r .idle).store rid .dropped, g) w' := by
  have o := h.offBatch all e a sub
  refine ⟨rfl, by rw [bare_store, bare_put]; rfl, all.touch a (task_of_seat (h.seat_live e)) sub fun x m => .inl (inputs ▸ m),
    ⟨h.secrets, fun r' => ?_, fun rid' b m => ?_, fun _ _ b c => h.early _ _ (early_idle b).2 (early_idle c).2,
      fun _ _ _ _ b c => h.apart _ _ _ _ (holds_idle b).2 (holds_idle c).2⟩,
    all.frame a (h.seat_live e), a.next.trans_le (Nat.le_add_right ..), .same log⟩
  · show G.TieRun l' w' i _ g r' (update s.run r .idle r')
    by_cases c : r' = r
    · subst c; rw [update_self]; trivial
    rw [update_of_ne c]
    by_cases d : (s.run r').rid = some rid
    · cases y : s.run r' <;> rw [y] at d <;> cases d <;> exact .inl (update_self ..)
    · exact (o.1 r' d).move (fun _ => rfl) fun k m => ⟨update_of_ne (fun z : k = rid => d (z ▸ m)) .., rfl⟩
  · by_cases c : rid' = rid
    · subst c; obtain rfl : Batch.dropped = b := Option.some.inj ((update_self rid' _ s.batch).symm.trans m); trivial
    · exact o.2 rid' c b ((update_of_ne c ..).symm.trans m)
end Ground
end Graupel.Mirror
