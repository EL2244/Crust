import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Seats
import MoulinMajority.Sealed.OnBytes.Moves.Proof.CoreRead
/-! # The steps of a machine -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
variable {G : Setup} {C : Finset (Party G)} {ν : MoulinMajority.Sealed.OnBytes.Moves.Made → Dig} {E : Wishes C} {D : MoulinMajority.Sealed.OnBytes.Moves.Wire (G.static C)} {W : Gear G}

theorem up_seats (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C)) (p o) : (fun n => (update d.procs p o n).map (·.up ν)) = update (d.up ν).procs p (o.map (·.up ν)) := by
  funext n; by_cases c : n = p
  · subst c; simp
  · simp [update_of_ne c, MoulinMajority.Sealed.OnBytes.Moves.Desk.up]
theorem up_lookup (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C)) (y : Bytes) : (d.up ν).named.lookup y = (d.named.lookup y).map (upRecord ν) :=
  lookup_up (f := id) Iff.rfl (upRecord ν) y d.named
theorem up_faced (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C)) (p y) : (d.up ν).face p y.up = (d.face p y).up := by
  simp only [Desk.face, MoulinMajority.Sealed.OnBytes.Moves.Desk.face, MoulinMajority.Sealed.OnBytes.Moves.Desk.up, up_slot]
  cases d.procs p
  exacts [rfl, up_faceOf ..]
theorem up_byPlace (i) (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C)) (p w) : (d.up ν).byPlace i p w.up = (d.byPlace i p w).up := by
  cases w with
  | sealed z =>
    simp only [MoulinMajority.Sealed.OnBytes.Word.up, Desk.byPlace, MoulinMajority.Sealed.OnBytes.Moves.Desk.byPlace, show (d.up ν).procs p = (d.procs p).map (·.up ν) from rfl]
    rcases d.procs p with _ | a
    · rfl
    simp only [Option.map_some, Option.elim_some]
    rw [show (a.up ν).proc.t = a.proc.t.up from rfl, show (a.up ν).proc.depth = a.proc.depth from up_depth _, up_tagging, up_ordered]
    cases a.proc.t <;> rfl
  | _ => rfl
theorem up_holds (h : GearsMatch D W) (i) (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C)) (t parts) : (d.up ν).holds W i t.up parts = (d.holds i D t parts).map fun y => (y.1, upRing ν y.2) := by
  unfold Desk.holds MoulinMajority.Sealed.OnBytes.Moves.Desk.holds
  rw [up_committee, up_target, h.shape, up_bare, up_keyIn, up_parties, up_receivers]
  rcases D.shape parts t.committee (MoulinMajority.Sealed.OnBytes.Moves.target t) with _ | x
  · rfl
  simp only [Option.map_some, Option.bind_some, task_up_inj, up_lookup]
  split_ifs
  · cases MoulinMajority.Sealed.OnBytes.Moves.keyIn t
    · rfl
    rcases d.named.lookup x.2 with _ | y
    · rfl
    simp only [Option.map_some, Option.bind_some, upRecord, key_up_inj]
    split_ifs <;> rfl
  · cases MoulinMajority.Sealed.OnBytes.Moves.keyIn t <;> rfl
  all_goals rfl
variable (hE : Tied ν E) (h : GearsMatch D W) (i : Party G) (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C))
include hE
theorem admits_follows (t : MoulinMajority.Task (G.static C)) (κ parts) : Follows E id (MoulinMajority.Sealed.OnBytes.Moves.admits t κ parts) (admits t.up (upRing ν κ) parts) := by
  unfold MoulinMajority.Sealed.OnBytes.Moves.admits admits
  rw [up_committee, up_target]
  exact .next (hE (.old κ (.hash _)) nofun) fun _ => .next (hE (.old κ (.hash _)) nofun) fun _ => .pure (by cases t <;> rfl)
theorem send_follows (s) (t : MoulinMajority.Task (G.static C)) (parts j) : Follows E id (MoulinMajority.Sealed.OnBytes.Moves.wish (.send s ⟨MoulinMajority.Sealed.OnBytes.Moves.bare t, parts⟩ j)) (wish (.send s ⟨bare t.up, parts⟩ j)) := by
  cases t <;> exact hE (.send ..) nofun
include h
theorem give_follows (hk : ∀ p, ∀ a ∈ d.procs p, Knows ν E a.proc.t a.proc.parts) (p x) :
    Follows E (fun y => (y.1.up, y.2.up ν)) (d.give i D p x) ((d.up ν).give W i p x.up) := by
  have k := hk p
  simp only [MoulinMajority.Sealed.OnBytes.Moves.Desk.give, Desk.give, show (d.up ν).procs p = (d.procs p).map (·.up ν) from rfl]
  generalize d.procs p = o at k
  rcases o with _ | a
  · exact .pure rfl
  refine (take_follows hE i a h (k a rfl) d.armed x).bind fun y => ?_
  rcases y with _ | ⟨w, b, z⟩
  · exact .pure rfl
  refine .pure ?_
  have e : (b.up ν).proc.depth = b.proc.depth := up_depth _
  simp only [MoulinMajority.Sealed.OnBytes.Moves.Said.up, MoulinMajority.Sealed.OnBytes.Moves.Desk.up, up_seats, e, apply_ite (Option.map _), List.map_append]
  cases z <;> rfl
omit hE h

theorem desk_follows (hE : Tied ν E) (h : GearsMatch D W) (i : Party G) (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C)) (x) (hk : ∀ p, ∀ a ∈ d.procs p, Knows ν E a.proc.t a.proc.parts) :
    Follows E (fun y => (y.1.up, y.2.up ν)) (d.step i D x) ((d.up ν).step W i (upInput x)) := by
  rcases x with x | ⟨p, t, s, parts⟩ | ⟨p, p'⟩ | ⟨p, x⟩ | ⟨p, y⟩
  · cases x <;> exact .pure rfl
  · simp only [MoulinMajority.Sealed.OnBytes.Moves.Desk.step, upInput, Sum.map_inr, MoulinMajority.Sealed.OnBytes.Moves.Order.up, Desk.step, up_holds h]
    generalize MoulinMajority.Sealed.OnBytes.Moves.Desk.holds (G := G.static C) i D d t parts = o
    rcases o with _ | y
    · exact .pure rfl
    simp only [Option.map_some, up_mates, up_everyone, up_ok, up_ordered, up_committee, up_target, up_parties, up_keyIn, h.shape]
    refine Follows.ite (and_congr (by simp [MoulinMajority.Sealed.OnBytes.Moves.Desk.up]) .rfl) (fun _ => .next (admits_follows hE t y.2 parts) fun _ => .ite .rfl (fun _ => .pure rfl) fun _ =>
      .next (hE (.old y.2 (.nonce s)) nofun) fun _ => .next (.mapM (send_follows hE s t parts) _) fun _ => .pure ?_) fun _ => .pure rfl
    simp only [MoulinMajority.Sealed.OnBytes.Moves.Desk.up, MoulinMajority.Sealed.OnBytes.Moves.Said.up, up_seats, apply_ite (Option.map _)]
    cases D.shape parts t.committee (MoulinMajority.Sealed.OnBytes.Moves.target t) <;> cases MoulinMajority.Sealed.OnBytes.Moves.keyIn t <;> rfl
  · refine .pure (Prod.ext rfl ?_)
    show MoulinMajority.Sealed.OnBytes.Moves.Desk.up ν (if _ then _ else _) = if _ then _ else _
    rw [apply_ite (MoulinMajority.Sealed.OnBytes.Moves.Desk.up ν)]
    refine ite_congr (by simp [MoulinMajority.Sealed.OnBytes.Moves.Desk.up]) (fun _ => ?_) fun _ => rfl
    simp only [MoulinMajority.Sealed.OnBytes.Moves.Desk.up, up_seats]
  · exact give_follows hE h i d hk p x
  · refine Follows.bind (g := (·.up)) ?_ fun x => Follows.bind (give_follows hE h i d hk p x) fun z => .pure ?_
    · rw [show (d.up ν).procs p = (d.procs p).map (·.up ν) from rfl]
      cases d.procs p
      exacts [.pure rfl, reads_follows hE i _ h y]
    · simp only [MoulinMajority.Sealed.OnBytes.Moves.Said.up, up_faced, up_byPlace, up_printed h.form]
theorem ev_leaves {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ) {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (s) : P (ev h p s).1 := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact ih _ (l _) s
  | ask x k ih => exact ih _ (l _) _
theorem desk_keeps {σ : Type} (h : (x : MoulinMajority.Sealed.OnBytes.Moves.Wish (G.static C)) → σ → x.Ans × σ) (i : Party G) (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C)) (x) (s) :
    ∀ p, ∀ a ∈ d.procs p, ∃ a' ∈ (ev h (d.step i D x) s).1.2.procs p, a'.proc.t = a.proc.t ∧ a'.proc.parts = a.proc.parts := fun p a m => by
  let P (y : MoulinMajority.Sealed.OnBytes.Moves.Said (G.static C) × MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C)) : Prop := ∃ a' ∈ y.2.procs p, a'.proc.t = a.proc.t ∧ a'.proc.parts = a.proc.parts
  have any {γ} {u : MoulinMajority.Sealed.OnBytes.Moves.Acts (G.static C) γ} {f : γ → MoulinMajority.Sealed.OnBytes.Moves.Acts (G.static C) _} (h : ∀ y, Leaves P (f y)) : Leaves P (u >>= f) := Rule.leaves_bind (Rule.leaves_true u) fun y _ => h y
  have ite {c : Prop} [Decidable c] {u v : MoulinMajority.Sealed.OnBytes.Moves.Acts (G.static C) _} (h : c → Leaves P u) (h' : Leaves P v) : Leaves P (if c then u else v) := by split_ifs with e; exacts [h e, h']
  have same (w) : P (w, d) := ⟨a, m, rfl, rfl⟩
  have put (q o w l l') (n : d.procs q = none) : P (w, ⟨l, l', update d.procs q o⟩) :=
    ⟨a, by show update d.procs q o p = _; rw [update_of_ne fun e => by subst e; cases n.symm.trans m]; exact m, rfl, rfl⟩
  have give (q x) : Leaves P (d.give i D q x) := by
    unfold MoulinMajority.Sealed.OnBytes.Moves.Desk.give; split
    swap; · exact same _
    rename_i b e
    refine Rule.leaves_bind (MoulinMajority.Sealed.OnBytes.Moves.Core.take_keeps d.armed x) fun y u => ?_
    split
    swap; · exact same _
    by_cases c : p = q
    · subst c; cases e.symm.trans m
      exact ⟨_, update_self .., u _ rfl⟩
    · exact ⟨a, (update_of_ne c ..).trans m, rfl, rfl⟩
  refine ev_leaves h (P := P) ?_ s
  unfold MoulinMajority.Sealed.OnBytes.Moves.Desk.step
  split
  · exact ⟨a, m, rfl, rfl⟩
  · exact same _
  · split
    exacts [ite (fun c => any fun _ => ite (fun _ => same _) (any fun _ => any fun _ => put _ _ _ _ _ c.1)) (same _), same _]
  · show P (_, _); split
    exacts [put _ _ _ _ _ ‹_›, same _]
  · exact give ..
  · exact any fun _ => Rule.leaves_bind (give ..) fun _ u => u
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
