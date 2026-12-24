import MoulinMajority.Sealed.Identify.Proof.FindHitTraceStep
import MoulinMajority.Sealed.Identify.Proof.SureParts
/-! # The invariant on shots, and code that keeps it -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Hit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Batch Memory pairOf)
open MoulinMajority.Sealed.Seen (wants stepAt needsAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Sure (noted proc took aged ShotOk)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Sure.World D} {z z' : Sure.St D} {m : Held G} {o : Identify.Table G}
abbrev top : Split.Fair D := fun _ _ => True
theorem of_walk {p : Sure.Code D α} {Q : α → Split.Trace G → Prop} : ∀ {L} {z : Sure.St D}, Split.Walk top p L Q →
    Sure.Wp o p z fun a z' => ∃ L', Q a L' ∧ ∃ new, z'.2 = new ++ z.2 ∧ L'.length = new.length + L.length := by
  induction p with
  | ret a => exact fun h => ⟨_, h, [], rfl, (Nat.zero_add _).symm⟩
  | draw p k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih =>
    intro L z h
    rcases x with x | ⟨m, v⟩
    · exact ih _ (z := (Sure.does o x z).2) (h _ trivial)
    intro a z₁ f
    have := ih a (z := noted (m, v) z₁) (h a)
    refine Sure.Wp.both (I := fun _ => True) ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩ trivial this fun b z₂ _ ⟨L', q, new, e, l⟩ => ⟨L', q, ?_⟩
    rw [← f.trace]
    cases s : v.salt <;> simp only [noted, s, Option.elim] at e l
    · exact ⟨new, e, l⟩
    · exact ⟨new ++ [_], by rw [e, List.append_assoc]; rfl, by simp only [l, List.length_append, List.length_cons, List.length_nil]; omega⟩
theorem of_keeps {p : Coordinator D α} {P : α → Prop} (h : Split.Keeps top p P) (m) (z : Sure.St D) :
    Sure.Gives o p m z fun a m' z' => P a ∧ m'.shown = m.shown ∧ z'.2 = z.2 :=
  Sure.Wp.both (I := fun _ => True) ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩ trivial (of_walk (h m [])) fun _ _ _ ⟨_, q, new, e, l⟩ => by
    obtain ⟨a, -, b, rfl⟩ := q
    cases new with
    | nil => exact ⟨a, b, e⟩
    | cons => simp at l
def Marked (s : Shot G) (j : Party G) (new : List (Event (layered D))) : Prop := ∃ run x y n, .step j run x (y, some (s.t, s.h.rid, 1)) n ∈ new
def Since (g g' : Config (layered D)) (new : List (Event (layered D))) : Prop := g'.log.events = new ++ g.log.events ∧ g'.log.pub = g.log.pub
/-- Since the shot, each honest process of it stands still or took a step of age 1. -/
def Either (s : Shot G) (g g' : Config (layered D)) : Prop := ∃ new, Since g g' new ∧
  ∀ j ∈ s.t.parties \ G.corrupt, (g'.state j).2.procs (s.c j) = (g.state j).2.procs (s.c j) ∨ Marked s j new
def Done (s : Shot G) (g : Config (layered D)) (j : Party G) (g' : Config (layered D)) : Prop := ∃ new, Since g g' new ∧ Marked s j new
theorem Marked.more {s : Shot G} {j} {new : List (Event (layered D))} (h : Marked s j new) (l) : Marked s j (l ++ new) :=
  let ⟨a, b, c, d, e⟩ := h; ⟨a, b, c, d, List.mem_append_right _ e⟩
theorem Since.step {g new} (h : Since g z.1 new) (x) : ∃ l, Since g (Sure.does o x z).2.1 (l ++ new) := by
  obtain e | ⟨i, run, y, -, -, e⟩ := Sure.does_cases (o := o) x z <;> rw [e]
  · exact ⟨[], h⟩
  · exact ⟨[_], congrArg (_ :: ·) h.1, h.2⟩
theorem done_steady (s : Shot G) (g j) : Sure.Steady o fun z : Sure.St D => Done s g j z.1 :=
  ⟨fun x _ ⟨_, a, b⟩ => let ⟨l, c⟩ := a.step x; ⟨_, c, b.more l⟩, fun _ _ h => h⟩
theorem stepped_steady (s : Shot G) (g) : Sure.Steady o fun z : Sure.St D => Stepped s g z.1 :=
  ⟨fun x _ ⟨new, a, a', b⟩ => let ⟨l, c⟩ := Since.step (new := new) ⟨a, a'⟩ x; ⟨_, c.1, c.2, fun j u => Marked.more (b j u) l⟩, fun _ _ h => h⟩
theorem stepped_of {s : Shot G} {g g' : Config (layered D)} (e : Either s g g') (h : ∀ j ∈ s.t.parties \ G.corrupt, Done s g j g') : Stepped s g g' := by
  obtain ⟨new, a, -⟩ := e
  refine ⟨new, a.1, a.2, fun j u => ?_⟩
  obtain ⟨new', a', b⟩ := h j u
  rwa [List.append_cancel_right (a'.1.symm.trans a.1)] at b
theorem dealt_of {x} (ok : ShotOk w x) {j} (hj : j ∈ x.1.t.parties \ G.corrupt) : ∃ a, (x.2.2.state j).2.procs (x.1.c j) = some a ∧
    a.memory.batch.isSome ∧ (a.t, a.rid, a.age) = (x.1.t, x.1.h.rid, 1) := by
  obtain ⟨-, a, b, s, e, -, e₁, e₂, -, -, -, -, e₃, -, e₄, -⟩ := ok j hj
  exact ⟨a, e, by rw [e₄]; rfl, by rw [e₁, e₂, e₃]⟩
/-- An input to such a process leaves it as it is with no word, or is such a step. -/
theorem give_step (b : Sure.Base w z) {x} (ok : ShotOk w x) {new} (sn : Since x.2.2 z.1 new) {j} (hj : j ∈ x.1.t.parties \ G.corrupt)
    (e : (z.1.state j).2.procs (x.1.c j) = (x.2.2.state j).2.procs (x.1.c j)) (run) (y : Input G V) :
    let r := Sure.does w.o (.step j run (.inr (.give (x.1.c j) y))) z
    (r.1.elim Word.nothing (·.1.1) = .nothing ∧ (r.2.1.state j).2.procs (x.1.c j) = (x.2.2.state j).2.procs (x.1.c j)) ∨ Done x.1 x.2.2 j r.2.1 := by
  obtain ⟨a, ha, hb, hm⟩ := dealt_of ok hj
  intro r
  have d : r = _ := Sure.does_on (fun v => (mem_sdiff.1 hj).2 ((b.bad _).1 v)) nofun
  rw [d]
  refine (step_mark b (e.trans ha) hb y).imp (fun u => ⟨u.1, ?_⟩) fun u => ⟨_ :: new, ⟨congrArg (_ :: ·) sn.1, sn.2⟩, run, .inr (.give (x.1.c j) y), (stepAt w.o z.1 j (.inr (.give (x.1.c j) y))).1.1, [], List.mem_cons.2 (.inl ?_)⟩
  · dsimp only; rw [update_self, ha]; exact u.2
  · rw [← hm, ← u]
theorem either_step (b : Sure.Base w z) {x} (ok : ShotOk w x) (h : Either x.1 x.2.2 z.1) (y) : Either x.1 x.2.2 (Sure.does w.o y z).2.1 := by
  obtain ⟨new, sn, h⟩ := h
  obtain ⟨l, sn'⟩ := sn.step (o := w.o) y
  refine ⟨_, sn', fun j hj => (h j hj).elim (fun e => ?_) fun k => .inr (k.more l)⟩
  by_cases c : ∃ run u, y = .step j run (.inr (.give (x.1.c j) u))
  · obtain ⟨run, u, rfl⟩ := c
    refine (give_step b ok sn hj e run u).imp (·.2) fun ⟨new', a, k⟩ => ?_
    rwa [List.append_cancel_right (a.1.symm.trans sn'.1)] at k
  · obtain ⟨a, ha, -⟩ := dealt_of ok hj
    exact .inl ((Sure.does_keeps (e.trans ha) fun run u v => c ⟨run, u, v⟩).trans ha.symm)
variable (w) in
/-- The shots of L found their processes in order, and these stood still or stepped since. -/
def Shots (L : List (Shot G × Held G × Config (layered D))) (z : Sure.St D) : Prop :=
  Sure.Base w z ∧ ∀ x ∈ L, Sure.Base w (x.2.2, []) ∧ ShotOk w x ∧ Either x.1 x.2.2 z.1
theorem shots_steady (L) : Sure.Steady w.o (Shots w L) :=
  ⟨fun y _ h => ⟨Sure.base_steady.1 _ _ h.1, fun x u => ⟨(h.2 x u).1, (h.2 x u).2.1, either_step h.1 (h.2 x u).2.1 (h.2 x u).2.2 y⟩⟩,
    fun y _ h => ⟨Sure.base_steady.2 y _ h.1, h.2⟩⟩
def Told (L : List (Shot G × Held G × Config (layered D))) (l : List (Shown G)) (z : Sure.St D) : Prop :=
  ∀ d ∈ l, ∃ x ∈ L, x.1.h.no = d.h.no ∧ Stepped x.1 x.2.2 z.1
theorem told_steady (L l) : Sure.Steady o (Told (D := D) L l) :=
  ⟨fun y z h d u => let ⟨x, a, b, c⟩ := h d u; ⟨x, a, b, (stepped_steady x.1 x.2.2).1 y z c⟩, fun _ _ h => h⟩
variable (w) in
def J (m : Held G) (z : Sure.St D) : Prop := Shots w z.2 z ∧ Told z.2 m.shown z
theorem steady_and {I I' : Sure.St D → Prop} (h : Sure.Steady o I) (h' : Sure.Steady o I') : Sure.Steady o fun z => I z ∧ I' z :=
  ⟨fun x z u => ⟨h.1 x z u.1, h'.1 x z u.2⟩, fun x z u => ⟨h.2 x z u.1, h'.2 x z u.2⟩⟩
/-- Code that ends with the same trace and disclosures keeps the invariant. -/
theorem J.through {p : Coordinator D α} {Q : α → Held G → Sure.St D → Prop} (h : J w m z)
    (g : Sure.Gives w.o p m z fun a m' z' => Q a m' z' ∧ m'.shown = m.shown ∧ z'.2 = z.2) :
    Sure.Gives w.o p m z fun a m' z' => Q a m' z' ∧ J w m' z' ∧ z'.2 = z.2 :=
  g.both (steady_and (shots_steady z.2) (told_steady z.2 m.shown)) h fun _ _ _ i ⟨q, e, e'⟩ => ⟨q, by unfold J; rw [e, e']; exact i, e'⟩
theorem J.keep {p : Coordinator D α} {P : α → Prop} (h : J w m z) (k : Split.Keeps top p P) :
    Sure.Gives w.o p m z fun a m' z' => P a ∧ J w m' z' ∧ z'.2 = z.2 := h.through (of_keeps k m z)
theorem J.then {p : Coordinator D α} {P : α → Prop} {f : α → Coordinator D β} {Q : β → Held G → Sure.St D → Prop} (h : J w m z) (k : Split.Keeps top p P)
    (u : ∀ a m' z', P a → J w m' z' → z'.2 = z.2 → Sure.Gives w.o (f a) m' z' Q) : Sure.Gives w.o (p >>= f) m z Q :=
  Sure.Gives.bind ((h.keep k).mono fun a m' z' x => u a m' z' x.1 x.2.1 x.2.2)
theorem gives_each {n : ℕ} {f : Fin n → Coordinator D α} {I : Sure.St D → Prop} {P : Fin n → α → Sure.St D → Prop} (hI : Sure.Steady o I)
    (hP : ∀ k a, Sure.Steady o (P k a)) (h : ∀ k z, I z → Sure.Gives o (f k) m z fun a m' z' => m' = m ∧ P k a z') (hz : I z) :
    Sure.Gives o (each n f) m z fun y m' z' => m' = m ∧ ∀ k, P k (y k) z' := by
  induction n generalizing z with
  | zero => exact Sure.Gives.pure ⟨rfl, nofun⟩
  | succ n ih =>
    refine Sure.Gives.bind ((h 0 z hz).both hI hz fun a m' z₁ i ⟨e, p⟩ => ?_)
    subst e
    exact Sure.Gives.bind ((ih (fun k => hP k.succ) (fun k => h k.succ) i).both (hP 0 a) p fun y _ _ p' ⟨e, q⟩ => Sure.Gives.pure ⟨e, Fin.cases p' q⟩)
/-- An honest process of a shot that answers an input has stepped. -/
theorem give_done {x} (ok : ShotOk w x) (b : Sure.Base w z) (e : Either x.1 x.2.2 z.1) (y : Party G → Input G V) :
    Sure.Gives w.o (give x.1.t.parties false x.1.c y) m z fun u _ z' => ∀ j ∈ x.1.t.parties \ G.corrupt, u j ≠ .nothing → Done x.1 x.2.2 j z'.1 := by
  have hI : Sure.Steady w.o fun z => Sure.Base w z ∧ Either x.1 x.2.2 z.1 :=
    ⟨fun y z h => ⟨Sure.base_steady.1 _ _ h.1, either_step h.1 ok h.2 y⟩, fun y _ h => ⟨Sure.base_steady.2 y _ h.1, h.2⟩⟩
  have hP (k : Party G) (a : Word G) : Sure.Steady w.o fun z : Sure.St D => k ∈ x.1.t.parties \ G.corrupt → a ≠ .nothing → Done x.1 x.2.2 k z.1 :=
    ⟨fun y z h u v => (done_steady ..).1 y z (h u v), fun _ _ h => h⟩
  refine Sure.Gives.bind (Sure.Gives.hear fun a₀ z₀ f₀ => Sure.Gives.bind ((gives_each hI hP (fun k z i => ?_) (hI.2 _ _ (hI.free f₀ ⟨b, e⟩))).mono
    fun u m' z₁ ⟨_, q⟩ => Sure.Gives.bind (Sure.Gives.hear fun a z₂ f => Sure.Gives.bind (Sure.Gives.modify (Sure.Gives.pure fun j hj v => ?_)))))
  · split_ifs with c
    swap; · exact Sure.Gives.pure ⟨rfl, fun _ v => (v rfl).elim⟩
    refine Sure.Gives.map (Sure.Gives.move ⟨rfl, fun hj v => ?_⟩)
    obtain ⟨new, sn, h⟩ := i.2
    rcases h k hj with s | s
    · exact (give_step i.1 ok sn hj s 0 (y k)).elim (fun t => (v t.1).elim) id
    · exact (done_steady ..).1 _ z ⟨new, sn, s⟩
  · refine (hP j (u j)).free f (q j) hj ?_
    rintro c
    simp only [if_neg (mem_sdiff.1 hj).2, c, ite_self, ne_eq, not_true] at v
end MoulinMajority.Sealed.Identify.Hit
