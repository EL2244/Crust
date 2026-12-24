import Graupel.Turns.Whole.Proof.MirFrame
import Graupel.Turns.Whole.Proof.MirLogic
open Common
/-! Graupel with tokens: changes that lie within some attempts of one run below. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
variable {α α' β β' : Type} {w w' w'' : Under E Z C} {n : ℕ} {l l' : Seen E} {i : Party} {A A' : Attempt → Prop}

/-- The changes from w to w' lie within the attempts of the run n that meet A. -/
structure Near (w w' : Under E Z C) (n : ℕ) (A : Attempt → Prop) : Prop where
  (touch : Touch w w' n) (run : w'.mem.run n = w.mem.run n) (toward : w'.mem.toward n = w.mem.toward n)
  same : ∀ a, ¬ A a → Same w w' n a ∧
    ∀ x ∈ handle (C := caps) (E := engine) (some (position a)) (n + a / 7), w'.lots x = w.lots x
theorem Same.refl (w : Under E Z C) (n a) : Same w w n a := ⟨rfl, fun _ => rfl⟩
theorem Same.trans {a} (x : Same w w' n a) (y : Same w' w'' n a) : Same w w'' n a :=
  ⟨y.1.trans x.1, fun u => (y.2 u).trans (x.2 u)⟩
theorem Near.refl (w : Under E Z C) (n A) : Near w w n A := ⟨.refl .., rfl, rfl, fun _ _ => ⟨.refl .., fun _ _ => rfl⟩⟩
theorem Near.mono (x : Near w w' n A) (h : ∀ a, A a → A' a) : Near w w' n A' :=
  ⟨x.touch, x.run, x.toward, fun a u => x.same a (mt (h a) u)⟩
theorem Near.trans (x : Near w w' n A) (y : Near w' w'' n A) : Near w w'' n A :=
  ⟨x.touch.trans y.touch, y.run.trans x.run, y.toward.trans x.toward, fun a u =>
    ⟨(x.same a u).1.trans (y.same a u).1, fun h m => ((y.same a u).2 h m).trans ((x.same a u).2 h m)⟩⟩
/-- A change of one attempt. -/
theorem Near.one {a : Attempt} {y} (mem : w'.mem = w.mem.put n a y)
    (drawn : ∀ m b u, m ≠ n ∨ b ≠ a → w'.drawn (m, b, u) = w.drawn (m, b, u))
    (lots : ∀ h, h ∉ handle (C := caps) (E := engine) (some (position a)) (n + a / 7) → w'.lots h = w.lots h)
    (fits : ∀ U ∈ (w.mem.run n).task, a.val / 7 ≤ U.nb) : Near w w' n (· = a) := by
  refine ⟨⟨by rw [mem]; rfl, by rw [mem]; rfl, fun m ne => ⟨by rw [mem]; rfl, by rw [mem]; rfl, ?_, fun b u => drawn m b u (.inl ne)⟩,
    by rw [mem]; rfl, fun U u h o => lots h fun c => ?_⟩, by rw [mem]; rfl, by rw [mem]; rfl,
    fun b ne => ⟨⟨?_, fun u => drawn n b u (.inr ne)⟩, fun h m => lots h fun c => handle_ne m c ne rfl⟩⟩
  · rw [mem]; exact update_of_ne ne ..
  · have := (handle_snd c).2; have := fits U u; omega
  · rw [mem]; exact (congrFun (update_self ..) b).trans (update_of_ne ne ..)
theorem put_self (m : Wide.Tokens.Memory (setup E Z C)) (n a y) : (m.put n a y).tries n a = y :=
  (congrFun (update_self ..) a).trans (update_self ..)
theorem store_same {s : State E} {rid b} (h : s.batch rid = some b) : s.store rid b = s := by
  unfold State.store; rw [← h, update_eq_self]
theorem setAt_other {m a u m' a' u'} (D : Tab Proof.Up.Tokens.Draws.Ans) (v) (h : m' ≠ m ∨ a' ≠ a) :
    setAt D (m, a, u) v (m', a', u') = D (m', a', u') :=
  setAt_ne _ (fun e => by cases e; exact h.elim (· rfl) (· rfl)) _

namespace Ground
variable {G : Ground F Z C} {p : Secrets} {t : Task} {s : State E} {g : Numbers} {r : ℕ} {rid : Digest}

/-! ## Rules -/
/-- A call below that has one answer. -/
theorem Sim.wide {x : Below (E := E) Z C} {y} {k : x.Reply → Mixed (E := E) Z C β} {a : Code E α} {P}
    (e : ∀ Y, G.low.ask x Y w = Y y (G.low.up w')) (h : G.Sim p a (k y) l w' P) : G.Sim p a (_root_.Graupel.Turns.Whole.wide x >>= k) l w P :=
  fun X Y d u => (h X Y d u).trans_eq ((val_wide_bind x k Y).trans (e _)).symm
theorem Sim.skip {x} {c : Code E α'} {a : Code E α} {b : Mixed (E := E) Z C β} {P} (y : Gives (G.left p) l c x)
    (h : G.Sim p (c >>= fun _ => a) b l w P) : G.Sim p a b l w P := fun X Y d u => (y _ X fun _ => a).ge.trans (h X Y d u)
variable (G) in
/-- The step from w to w' lies within the attempts A of the run n, and its new inputs fit. -/
def Within (w : Under E Z C) (n : ℕ) (A : Attempt → Prop) (l' : Seen E) (w' : Under E Z C) : Prop :=
  Near w w' n A ∧ w'.mem.log = w.mem.log ∧ ∀ x ∈ w'.inputs, x ∈ w.inputs ∨ G.Fit l' x
theorem Within.refl : G.Within w n A l w := ⟨.refl .., rfl, fun _ => .inl⟩
theorem Within.trans {l''} (x : G.Within w n A l' w') (y : G.Within w' n A l'' w'') (sub : l' ⊆ l'') : G.Within w n A l'' w'' :=
  ⟨x.1.trans y.1, y.2.1.trans x.2.1, fun z m => (y.2.2 z m).elim (fun c => (x.2.2 z c).imp_right (·.mono sub)) .inr⟩
theorem Within.mono (x : G.Within w n A l w') (h : ∀ a, A a → A' a) (sub : l ⊆ l') : G.Within w n A' l' w' :=
  ⟨x.1.mono h, x.2.1, fun z m => (x.2.2 z m).imp_right (·.mono sub)⟩
theorem Within.one {a : Attempt} {y} (ok : A a) (mem : w'.mem = w.mem.put n a y)
    (drawn : ∀ m b u, m ≠ n ∨ b ≠ a → w'.drawn (m, b, u) = w.drawn (m, b, u))
    (lots : ∀ h, h ∉ handle (C := caps) (E := engine) (some (position a)) (n + a / 7) → w'.lots h = w.lots h)
    (fits : ∀ U ∈ (w.mem.run n).task, a.val / 7 ≤ U.nb) (inputs : ∀ x ∈ w'.inputs, x ∈ w.inputs ∨ G.Fit l x) :
    G.Within w n (fun j => j = a ∧ A a) l w' :=
  ⟨(Near.one mem drawn lots fits).mono fun _ z => ⟨z, ok⟩, by rw [mem]; rfl, inputs⟩
/-- A change of one attempt that leaves the commitments' seeds alone. -/
theorem Within.still {a : Attempt} {y} (ok : A a) (mem : w'.mem = w.mem.put n a y)
    (drawn : ∀ m b u, m ≠ n ∨ b ≠ a → w'.drawn (m, b, u) = w.drawn (m, b, u)) (lots : w'.lots = w.lots)
    (inputs : ∀ x ∈ w'.inputs, x ∈ w.inputs ∨ G.Fit l x) : G.Within w n (fun j => j = a ∧ A a) l w' := by
  refine ⟨⟨⟨by rw [mem]; rfl, by rw [mem]; rfl, fun m ne => ⟨by rw [mem]; rfl, by rw [mem]; rfl, ?_, fun b u => drawn m b u (.inl ne)⟩,
    by rw [mem]; rfl, fun _ _ _ _ => by rw [lots]⟩, by rw [mem]; rfl, by rw [mem]; rfl, fun b no =>
    have ne : b ≠ a := fun z => no ⟨z, ok⟩; ⟨⟨?_, fun u => drawn n b u (.inr ne)⟩, fun _ _ => by rw [lots]⟩⟩, by rw [mem]; rfl, inputs⟩
  · rw [mem]; exact update_of_ne ne ..
  · rw [mem]; exact (congrFun (update_self ..) b).trans (update_of_ne ne ..)
theorem Sim.given {a : Code E α} {x} {b : Mixed (E := E) Z C β} {P} (y : Gives (G.left p) l a x)
    (h : G.Sim p (Pure.pure x) b l w P) : G.Sim p a b l w P := bind_pure a ▸ Sim.left (k := Pure.pure) y h
/-- A loop over the attempts, in which round a changes attempt a alone. -/
theorem Sim.tries {a : Attempt → Code E α} {b : Attempt → Mixed (E := E) Z C β} (n : ℕ) (A : Attempt → Prop)
    (R : Attempt → α → β → Under E Z C → Prop) (stable : ∀ k x y u u', Same u u' n k → R k x y u → R k x y u')
    (round : ∀ k l' u, l ⊆ l' → Near w u n (· ≠ k) → G.Sim p (a k) (b k) l' u fun x l₁ y u₁ =>
      G.Within u n (fun j => j = k ∧ A k) l₁ u₁ ∧ R k x y u₁) :
    G.Sim p (_root_.Common.each 56 a) (_root_.Common.each 56 b) l w fun x l' y u => l ⊆ l' ∧ G.Within w n A l' u ∧ ∀ k, R k (x k) (y k) u := by
  refine (Sim.each (fun m l' u => l ⊆ l' ∧ G.Within w n (fun j => j.val < m ∧ A j) l' u) (fun k x y _ u => R k x y u) 0
    ⟨List.Subset.refl _, .refl⟩ fun k l' u h => ?_).mono fun _ _ _ _ h => ⟨h.1.1, h.1.2.mono (fun _ c => c.2) (List.Subset.refl _), h.2⟩
  refine (round k l' u h.1 (h.2.1.mono fun j c e => by subst e; omega)).grown.mono fun x l₁ y u₁ ⟨⟨c, d⟩, e, _⟩ =>
    ⟨⟨List.Subset.trans h.1 e, (h.2.mono (fun j v => ⟨by omega, v.2⟩) (List.Subset.refl _)).trans
      (c.mono (fun j v => by obtain ⟨rfl, v⟩ := v; exact ⟨by omega, v⟩) (List.Subset.refl _)) e⟩, d,
      fun j x' y' lt v => stable j x' y' u u₁ (c.1.same j fun z => lt.ne z.1).1 v⟩

/-! ## The party's state after a signing step -/
theorem Member.held_not {view x kept a} (h : G.Member l w i s g) (hb : s.batch rid = some (.ready t view x kept))
    (held : (s.run r).Holds rid a) : kept a = none := by
  by_contra ne
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 ne
  obtain ⟨-, B, -, -, -, -, -, u⟩ := h.batches rid _ hb
  obtain ⟨c, q, -⟩ := u a k e
  have := h.runs r
  cases y : s.run r <;> rw [y] at held this <;> first | exact held.elim | skip
  all_goals obtain ⟨rfl, m⟩ := held; obtain ⟨v, m⟩ := Option.isSome_iff_exists.1 m
  · rcases this with z | ⟨-, W, -, -, -, -, z⟩
    · cases hb.symm.trans z
    · cases q.symm.trans (z a v m).2.1
  · rcases this with z | ⟨-, W, o, -, -, -, z⟩
    · cases hb.symm.trans z
    · cases q.symm.trans (z a v m).1
  · rcases this with z | ⟨-, W, o, ls, -, -, -, -, z⟩
    · cases hb.symm.trans z
    · cases q.symm.trans (z a v m).1
theorem Member.sign {view x kept kept' X} (all : G.Global l w) (h : G.Member l w i s g)
    (hb : s.batch rid = some (.ready t view x kept)) (near : Near w w' (g.batch rid) A) (sub : l ⊆ l')
    (less : ∀ a, ∀ k ∈ kept' a, k ∈ kept a ∧ ¬ A a) (others : ∀ r' a, r' ≠ r → (s.run r').Holds rid a → ¬ A a)
    (late : ¬ X.Early) (holds : ∀ rid' a, X.Holds rid' a → rid' = rid ∧ A a)
    (tie : G.TieRun l' w' i ((s.put r X).store rid (.ready t view x kept')) g r X) :
    G.Member l' w' i ((s.put r X).store rid (.ready t view x kept')) g := by
  have al : s.Alive rid := ⟨_, _, _, _, hb⟩
  have o := h.offBatch all al.live near.touch sub
  have run (r') : ((s.put r X).store rid (.ready t view x kept')).run r' = update s.run r X r' := rfl
  refine ⟨h.secrets, h.share, fun r' => ?_, fun rid' b m => ?_, fun r₁ r₂ b c => ?_, fun r₁ r₂ rid' a b c => ?_⟩
  · rw [run]
    by_cases c : r' = r
    · subst c; rwa [update_self]
    rw [update_of_ne c]
    by_cases d : (s.run r').rid = some rid
    · refine (h.runs r').keep sub (fun e => ?_) (fun k m e => ?_) fun k m _ => ?_
      · cases y : s.run r' <;> rw [y] at d e <;> first | exact e.elim | cases d
      · obtain rfl : rid = k := Option.some.inj (d.symm.trans m); cases hb.symm.trans e
      · obtain rfl : rid = k := Option.some.inj (d.symm.trans m)
        exact .inr ⟨⟨_, _, _, _, update_self ..⟩, rfl, fun a e => (near.same a (others r' a c e)).1⟩
    · exact (o.1 r' d).move (fun _ => rfl) fun k m => ⟨update_of_ne (fun z : k = rid => d (z ▸ m)) .., rfl⟩
  · by_cases c : rid' = rid
    · subst c
      obtain rfl : Batch.ready t view x kept' = b := Option.some.inj ((update_self rid' _ s.batch).symm.trans m)
      obtain ⟨a1, B, a2, a3, a4, a5, a6, a7⟩ := h.batches rid' _ hb
      exact ⟨a1.keep sub near.toward, B, near.run.trans a2, a3.mono sub, a4, a5, sub a6, fun a k e =>
        let ⟨c, q⟩ := a7 a k (less a k e).1; let y := near.same a (less a k e).2; ⟨c, q.keep y.1 y.2⟩⟩
    · exact o.2 rid' c b ((update_of_ne c ..).symm.trans m)
  · rw [run] at b c
    by_cases e₁ : r₁ = r
    · subst e₁; rw [update_self] at b; exact (late b).elim
    by_cases e₂ : r₂ = r
    · subst e₂; rw [update_self] at c; exact (late c).elim
    rw [update_of_ne e₁] at b; rw [update_of_ne e₂] at c; exact h.early _ _ b c
  · rw [run] at b c
    by_cases e₁ : r₁ = r <;> by_cases e₂ : r₂ = r
    · exact e₁.trans e₂.symm
    · subst e₁; rw [update_self] at b; rw [update_of_ne e₂] at c
      obtain ⟨rfl, v⟩ := holds _ _ b; exact (others _ _ e₂ c v).elim
    · subst e₂; rw [update_self] at c; rw [update_of_ne e₁] at b
      obtain ⟨rfl, v⟩ := holds _ _ c; exact (others _ _ e₁ b v).elim
    · rw [update_of_ne e₁] at b; rw [update_of_ne e₂] at c; exact h.apart _ _ _ _ b c
/-- A step of a signing run that changes its own attempts alone. -/
theorem Post.turn {x out X} (all : G.Global l w) (h : G.Member l w i s g) (al : s.Alive rid)
    (a : G.Within w (g.batch rid) ((s.run r).Holds rid) l' w') (sub : l ⊆ l') (late : ¬ X.Early)
    (holds : ∀ rid' a, X.Holds rid' a → rid' = rid ∧ (s.run r).Holds rid a) (tie : G.TieRun l' w' i (s.put r X) g r X) :
    G.Post i x w (out, s.put r X) l' (out, (s.bare G.offset).put r X.bare, g) w' := by
  obtain ⟨t, view, y, kept, hb⟩ := id al
  have e : (s.put r X).store rid (.ready t view y kept) = s.put r X := store_same hb
  refine ⟨rfl, (bare_put ..).symm, all.touch a.1.touch (task_of_seat (h.seat_live al.live)) sub a.2.2, e ▸ h.sign all hb a.1 sub
    (fun k v m => ⟨m, fun c => ?_⟩) (fun r' k ne c d => ne (h.apart _ _ _ _ c d)) late holds (e.symm ▸ tie),
    all.frame a.1.touch (h.seat_live al.live), a.1.touch.next.trans_le (Nat.le_add_right ..), .same a.2.1⟩
  cases (h.held_not hb c).symm.trans m
/-- A batch is dropped after changes within its run below. -/
theorem Post.drop' {x out} (all : G.Global l w) (h : G.Member l w i s g) (e : s.Live rid) (a : G.Within w (g.batch rid) A l' w')
    (sub : l ⊆ l') :
    G.Post i x w (out, (s.put r .idle).store rid .dropped) l' (out, ((s.bare G.offset).put r .idle).store rid .dropped, g) w' := by
  have t : Touch w { w' with inputs := w.inputs } (g.batch rid) :=
    ⟨a.1.touch.e, a.1.touch.next, a.1.touch.other, a.1.touch.task, a.1.touch.lots⟩
  have z := Post.drop (x := x) (out := out) (r := r) all h e t sub rfl a.2.1
  exact ⟨rfl, z.bare, all.touch a.1.touch (task_of_seat (h.seat_live e)) sub a.2.2,
    z.member.frame (List.Subset.refl _) fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩,
    all.frame a.1.touch (h.seat_live e), z.next, .same a.2.1⟩

/-! ## The names of a signing run -/
theorem Waved.fit {W x} (h : G.Waved l i t rid W) (batch : x.batch = W.toFixed)
    (rest : ∀ y ∈ x.hashed (links F Z C), y = .task W.task ∨ y = W.sidIn (links F Z C) ∨ y = W.ridIn (links F Z C) ∨
      y = W.readyIn (links F Z C) ∨ y = W.requestIn (links F Z C) ∨ hashed F Z C y ∈ l) : G.Fit l x := by
  obtain ⟨-, ⟨⟨L, coin, e⟩, -, a, b, c⟩, -, d, f⟩ := id h
  refine ⟨⟨t, L, coin, batch.trans e⟩, fun y m => ?_⟩
  rcases rest y m with rfl | rfl | rfl | rfl | rfl | v
  exacts [h.2.1.task ▸ a, b, c, d, f, v]
end Ground
end Graupel.Turns.Whole.Mirror
