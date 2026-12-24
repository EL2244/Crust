import MoulinHelped.Adaptive.Proof.SplitKin
/-! # The buffer of a member, and the values of the game with a buffer -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open Common.Hop MoulinMajority
namespace MoulinHelped.Adaptive.Rift.Mix
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags
open MoulinHelped.Adaptive.Queue (stepAt restAt stepAt_eq stepAt_lost kind Kind Does answer_does due queue freed)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles} {w w' : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G}
  {I : SessionId G}

/-- An entry of the buffer, without its values. -/
structure Seat (G : Setup) where (D : Due G) (no : ℕ) (j : Party G) (r : Broadcast G)
def Seat.entry (b : Seat G) (w : World G) : Entry G := entryOf b.D b.no b.j b.r w
/-- The state of the game with a buffer, whose entries take their values from the world. -/
def stocked (bs : List (Seat G)) (used : List ℕ) (z : Z3 G) : Queue.Stage G := (z.1, ⟨z.2.1, bs.map fun b => (b.entry z.1).trim, used, [], z.2.2⟩)
def Seat.Fits (b : Seat G) (w : World G) (ds : List (Due G)) : Prop := ds[b.no]? = some b.D ∧
  b.j ∈ (b.D.base.afterCommit.task.parties ∪ b.D.base.afterCommit.task.receivers) \ G.corrupt ∧ w.Entered b.D.base b.j
structure Line (w : World G) (ds : List (Due G)) (s : State G) (bs : List (Seat G)) (used : List ℕ) : Prop where
  fits : ∀ b ∈ bs, b.Fits w ds
  apart : bs.Pairwise fun b b' => b.j = b'.j → b.no ≠ b'.no
  came : ∀ a ∈ s.runs, ∃ n ∈ used, ∃ b ∈ bs[n]?, b.j = a.party ∧ b.no = a.own.1

variable {bs : List (Seat G)} {used : List ℕ}
theorem Line.fresh (L : Line w ds s bs used) {n : ℕ} {b : Seat G} (hn : n ∉ used) (hb : bs[n]? = some b) :
    ∀ a ∈ s.runs, a.party = b.j → a.own.1 ≠ b.no := fun a ha e1 e2 => by
  obtain ⟨n', hn', x, hx, e3, e4⟩ := L.came a ha
  have ne : n' ≠ n := fun c => hn (c ▸ hn')
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  rcases lt_or_gt_of_ne ne with c | c
  · exact List.pairwise_iff_getElem.1 L.apart _ _ l1 l2 c (e3.trans e1) (e4.trans e2)
  · exact List.pairwise_iff_getElem.1 L.apart _ _ l2 l1 c (e3.trans e1).symm (e4.trans e2).symm
/-- A new entry joins the buffer. -/
theorem Line.add (L : Line w ds s bs used) {ds' : List (Due G)} {b : Seat G} (up : ∀ d j, w.Entered d j → w'.Entered d j)
    (fit : b.Fits w' (ds ++ ds')) (new : ¬ w.Entered b.D.base b.j) : Line w' (ds ++ ds') s (bs ++ [b]) used := by
  have old {x} (hx : x ∈ bs) : (ds ++ ds')[x.no]? = some x.D :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.1 (L.fits x hx).1).1).trans (L.fits x hx).1
  refine ⟨fun x hx => ?_, List.pairwise_append.2 ⟨L.apart, List.pairwise_singleton .., fun x hx y hy e e' => ?_⟩, fun a ha => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact ⟨old hx, (L.fits x hx).2.1, up _ _ (L.fits x hx).2.2⟩
    · exact List.mem_singleton.1 hx ▸ fit
  · obtain rfl := List.mem_singleton.1 hy
    have : x.D = y.D := Option.some.inj ((old hx).symm.trans (e' ▸ fit.1))
    exact new (this ▸ e ▸ (L.fits x hx).2.2)
  · obtain ⟨n, hn, x, hx, r⟩ := L.came a ha
    exact ⟨n, hn, x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx, r⟩
/-- The entry of a run that passes has a place in its session, whatever the first commits added. -/
theorem seat_of (hG : G.Ok) (sane : w.Sane Task.plan) (owes : w.Owes ds) (run : a ∈ w.runs ∧ a.result = some κ ∧ a.transcript.sid = some I) :
    ∃ b : Seat G, b.Fits w ds ∧ b.j = a.party ∧ b.D.base.sid = a.transcript.sid ∧ ∀ q : List (SessionId G × (Party G → OutputShares)),
      q.map (·.1) = w.committed.map (·.1) → World.entryAt { w with committed := q } I a κ = b.entry { w with committed := q } := by
  obtain ⟨no, D, v, hD, hv, he, len, up, seat, -⟩ := enters_holds G w ds a κ I hG sane owes run.1 run.2.1 run.2.2
  obtain ⟨-, -, -, pays⟩ := owes.get hD
  obtain ⟨len', up'⟩ := Transcript.after_step len up fun h => by have := pays.packed h; omega
  have sid : D.base.sid = a.transcript.sid := by rw [← up, Transcript.rid_upto _ pays.long.1]
  have form : a.transcript.afterCommit = ⟨D.base.afterCommit.task, a.transcript.afterCommit.past.headD {} :: D.base.afterCommit.past⟩ := by
    rw [← up']
    generalize a.transcript.afterCommit = d at len' ⊢
    generalize D.base.afterCommit.past.length = m at len' ⊢
    obtain ⟨t, _ | ⟨r, l⟩⟩ := d
    · cases len'
    · simp only [Transcript.upto, len', Nat.add_sub_cancel_left, List.drop_one, List.tail_cons, List.headD_cons]
  refine ⟨⟨D, no, a.party, a.transcript.afterCommit.past.headD {}⟩, ⟨hD, ?_, ?_⟩, rfl, sid, fun q hq => ?_⟩
  · have : D.base.afterCommit.task = a.transcript.afterCommit.task := (congrArg Transcript.task form).symm
    show a.party ∈ (D.base.afterCommit.task.parties ∪ D.base.afterCommit.task.receivers) \ _
    rwa [this, Transcript.after_t, Task.after_old, Task.after_new]
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem run.1
    have := ((sane.runs c a hc).mate (List.ne_nil_of_length_pos (by omega))).1
    exact ⟨a, by rw [mate_congr (d' := a.transcript) sid]; exact this, by rw [run.2.1]; rfl⟩
  · obtain ⟨no', D', v', hD', hv', he', -⟩ := enters_holds G _ ds a κ I hG (sane_passed sane hq) (owes_passed owes hq) run.1 run.2.1 run.2.2
    have : (World.entryAt { w with committed := q } I a κ).runNo = (w.entryAt I a κ).runNo := congrArg (List.idxOf I) hq
    rw [he, he'] at this
    obtain rfl : no' = no := this
    obtain rfl := Option.some.inj (hD.symm.trans hD')
    rw [he', Seat.entry, entryOf, ← form]
    exact congrArg (Entry.mk _ _ _ _ _) (congrArg (D.raw a.party + ·) (by rw [show q[no']? = _ from hv']; rfl))
omit [Bad] in
theorem entry_with {b : Seat G} (h : b.no < w.committed.length) (v : Party G → OutputShares) : b.entry (w.with I v) = b.entry w := by
  simp only [Seat.entry, entryOf, World.with, World.of, List.getElem?_append_left h, List.take_append_of_le_length h.le]

/-! ## Means over a family -/
theorem mean_congr (i : Kin G) {Φ Φ' : Z3 G → ℝ≥0∞} (h : ∀ n, Φ (i.at n) = Φ' (i.at n)) : i.mean Φ = i.mean Φ' :=
  congrArg (avg (unif (Noise G))) (funext fun n => by rw [h n])
theorem mean_zero (i : Kin G) {Φ : Z3 G → ℝ≥0∞} (h : ∀ n, Φ (i.at n) = 0) : i.mean Φ = 0 :=
  (congrArg (avg (unif (Noise G))) (funext fun n => by rw [h n, ite_self])).trans (Up.mean_const _ 0)
theorem mean_comm (i : Kin G) (p : PMF α) (Φ : α → Z3 G → ℝ≥0∞) : i.mean (fun z => avg p fun y => Φ y z) = avg p fun y => i.mean (Φ y) := by
  unfold Kin.mean
  refine Eq.trans (congrArg (avg (unif (Noise G))) (funext fun n => ?_)) (Up.mean_comm ..)
  split_ifs
  exacts [rfl, (Up.mean_const ..).symm]

/-! ## Values -/
variable (g) in
abbrev turn (x : Move G) (y : Queue.Stage G) : PMF (x.Reply × Queue.Stage G) := stepAt g (fun _ => drawWideMask) State.padded World.ideal x y
def Dead (y : Queue.Stage G) : Prop := y.2.lost = true ∨ Broken y.2.s
theorem dead_stays (grown : Grown) (x : Move G) (y : Queue.Stage G) (d : Dead y) : ∀ r ∈ (turn g x y).support, Dead r.2 := by
  intro r hr
  refine (d.imp (stepAt_lost _ x y · r hr) fun br => ?_)
  obtain ⟨w, h⟩ := y
  obtain ⟨g1, g2, g3⟩ := (grown G g).2 h.s
  rw [turn, stepAt_eq, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  cases y with
  | said _ _ => exact (PMF.mem_support_pure_iff ..).1 hr ▸ br
  | late y f =>
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have D := answer_does (g := g) (wide := fun _ => drawWideMask) (pad := State.padded) (h := h) y
    generalize kind y = k at D
    cases k with
    | plain y' f' =>
      rw [show fixed g (Held.answer _ pure y h) = _ from D] at hv
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
      exact (g3 _ (g1 _ u hu)).1 br
    | frees n r' f' =>
      rw [show fixed g (Held.answer _ pure y h) = _ from D] at hv
      rcases e : due h n with _ | e' <;> rw [e] at hv
      · exact (PMF.mem_support_pure_iff ..).1 hv ▸ br
      · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
        exact (g3 _ (g2 _ u hu)).1 br
    | idle r' => obtain ⟨u, rfl⟩ := D v hv; exact br
  | pass w' a κ f =>
    unfold restAt at hr
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim] at hr
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ br
    split_ifs at hr
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ br
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact br
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ br
/-- The value does not read the shadows. -/
def Unseen (F : β × Queue.Stage G → ℝ≥0∞) : Prop := ∀ r w h u, F (r, w, { h with ghosts := u }) = F (r, w, h)
theorem turn_unseen (x : Move G) {F : x.Reply × Queue.Stage G → ℝ≥0∞} (un : Unseen F) (w : World G) (h : Held G) (u) :
    avg (turn g x (w, { h with ghosts := u })) F = avg (turn g x (w, h)) F := by
  rw [turn, turn, stepAt_eq, stepAt_eq, Up.mean_bind, Up.mean_bind]
  refine congrArg _ (funext fun y => ?_)
  cases y with
  | said r w' => exact (Up.mean_pure ..).trans ((un ..).trans (Up.mean_pure ..).symm)
  | late y f =>
    have D := answer_does (g := g) (wide := fun _ => drawWideMask) (pad := State.padded) (h := h) y
    have D' := answer_does (g := g) (wide := fun _ => drawWideMask) (pad := State.padded) (h := { h with ghosts := u }) y
    simp only [restAt, Up.mean_map]
    generalize kind y = k at D D'
    cases k with
    | plain y' f' =>
      rw [show fixed g (Held.answer _ pure y h) = _ from D, show fixed g (Held.answer _ pure y { h with ghosts := u }) = _ from D',
        Up.mean_map, Up.mean_map]
      exact congrArg _ (funext fun r => un _ w { h with s := r.2 } u)
    | frees n r' f' =>
      rw [show fixed g (Held.answer _ pure y h) = _ from D, show fixed g (Held.answer _ pure y { h with ghosts := u }) = _ from D',
        show due { h with ghosts := u } n = due h n from rfl]
      cases due h n with
      | none => simp only [Option.elim, Up.mean_pure]; exact un ..
      | some e =>
        simp only [Option.elim, Up.mean_map]
        exact congrArg _ (funext fun r => un _ w (freed h n r.2) u)
    | idle r' =>
      refine ((Up.mean_congr _ fun v hv => ?_).trans (Up.mean_const _ (F (f r', w, h)))).trans
        ((Up.mean_congr _ fun v hv => ?_).trans (Up.mean_const ..)).symm
      · obtain ⟨u', rfl⟩ := D' v hv; exact un _ w h u'
      · obtain ⟨u', rfl⟩ := D v hv; exact un _ w h u'
  | pass w' a κ f =>
    unfold restAt
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim]
    · exact (Up.mean_pure ..).trans ((un ..).trans (Up.mean_pure ..).symm)
    split_ifs
    · exact (Up.mean_pure ..).trans ((un _ _ (queue h _) u).trans (Up.mean_pure ..).symm)
    · rw [Up.mean_map, Up.mean_map]
      exact congrArg _ (funext fun v => un _ _ (queue h _) u)
    · exact (Up.mean_pure ..).trans ((un _ _ (queue { h with lost := true } _) u).trans (Up.mean_pure ..).symm)
theorem val_unseen {fin : α → Queue.Stage G → ℝ≥0∞} (un : Unseen fun r => fin r.1 r.2) (B : Prog (Move G) Move.Reply α) :
    ∀ w h u, Hop.val (turn g) fin B (w, { h with ghosts := u }) = Hop.val (turn g) fin B (w, h) := by
  induction B with
  | ret a => intro w h u; rw [val_ret, val_ret]; exact un a w h u
  | draw q k ih => intro w h u; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b w h u)
  | ask x k ih => intro w h u; rw [val_ask, val_ask]; exact turn_unseen x (fun r => ih r) w h u
end MoulinHelped.Adaptive.Rift.Mix
