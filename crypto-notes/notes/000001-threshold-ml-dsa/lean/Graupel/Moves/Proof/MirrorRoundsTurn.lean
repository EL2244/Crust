import Graupel.Moves.Proof.MirrorRoundsBase
/-! # Across resharing: steps that change nothing below front -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls
open Graupel.Reshare.Moves.Wide (Memory Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β γ : Type}

/-! ## Two programs with the same calls -/
section
variable {Q : Type} {R : Q → Type} (P : Q → Prop) (T : α → β → Prop)
inductive Pair : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : T a b → Pair (.ret a) (.ret b)
  | ask {x k k'} : P x → (∀ y, Pair (k y) (k' y)) → Pair (.ask x k) (.ask x k')
variable {P T}
theorem pair_pure {a b} (h : T a b) : Pair P T (pure a : Prog Q R α) (pure b) := .ret h
theorem pair_bind {p : Prog Q R γ} {f : γ → Prog Q R α} {g : γ → Prog Q R β} (e : Every P p) (h : ∀ a, Pair P T (f a) (g a)) :
    Pair P T (p >>= f) (p >>= g) := by
  show Pair P T (p.bind f) (p.bind g)
  induction p with
  | ret a => exact h a
  | draw p k ih => exact e.elim
  | ask x k ih => exact .ask e.1 fun y => ih y (e.2 y)
theorem pair_map {p : Prog Q R γ} {f : γ → α} {g : γ → β} (e : Every P p) (h : ∀ a, T (f a) (g a)) : Pair P T (f <$> p) (g <$> p) :=
  pair_bind e fun a => .ret (h a)
theorem pair_ite {c : Prop} [Decidable c] {p q : Prog Q R α} {p' q' : Prog Q R β} (h : c → Pair P T p p') (h' : ¬ c → Pair P T q q') :
    Pair P T (ite c p q) (ite c p' q') := by split_ifs with e; exacts [h e, h' e]
theorem Pair.map {α' β'} {T' : α' → β' → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Pair P T p p') {f : α → α'} {g : β → β'}
    (u : ∀ a b, T a b → T' (f a) (g b)) : Pair P T' (f <$> p) (g <$> p') := by
  induction h with
  | ret h => exact .ret (u _ _ h)
  | ask a _ ih => exact .ask a ih
theorem Pair.every {p : Prog Q R α} {p' : Prog Q R β} (h : Pair P T p p') : Every P p ∧ Every P p' := by
  induction h with
  | ret h => exact ⟨trivial, trivial⟩
  | ask a _ ih => exact ⟨⟨a, fun y => (ih y).1⟩, a, fun y => (ih y).2⟩
theorem Every.mono {P' : Q → Prop} {p : Prog Q R α} (h : Every P p) (u : ∀ x, P x → P' x) : Every P' p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h
  | ask x k ih => exact ⟨u x h.1, fun y => ih y (h.2 y)⟩
end
namespace Scene
variable {G : World E L kem} {X : Scene G} {s : Lane E L kem} {v v' : Vault L kem} {m : Memory E L} {b : Base L}
theorem Lock.pair (c : X.Set) {T : α → β → Prop} {p : Reshare.Steps E L kem.CT α} {p' : Reshare.Steps E L kem.CT β}
    (e : Pair (fun x => ∀ y, x = .key y → X.Mild v y) T p p') (h : X.Lock s (v', m, b)) (st : Steady X.i v s.2.1) (top : X.Top (go X.ask p s).2) :
    ∃ a w γ, go (G.chore X.i X.ek X.mark) (Moves.own p') (v', m, b) = (a, w, m, { b with gate := γ }) ∧ T (go X.ask p s).1 a ∧
      X.Lock (go X.ask p s).2 (w, m, { b with gate := γ }) := by
  induction e generalizing s v' b with
  | ret u => exact ⟨_, v', b.gate, rfl, u, h⟩
  | @ask x k k' q _ ih =>
    obtain ⟨w, γ, a1, a2⟩ := h.call c x (fun y z => (q y z).steady st) (top.back (X.go_up ..))
    obtain ⟨a, w', γ', b1, b2, b3⟩ := ih (X.ask x s).1 a2 (st.ask q) top
    refine ⟨a, w', γ', ?_, b2, b3⟩
    rw [go_own] at b1 ⊢
    show go _ (k' (G.chore X.i X.ek X.mark (.own x) (v', m, b)).1) (G.chore X.i X.ek X.mark (.own x) (v', m, b)).2 = _
    rw [a1]; exact b1
theorem Soft.keepless {p : Reshare.Steps E L kem.CT α} (e : X.Soft v p) : Every (fun x => ∀ r d h s k, x ≠ .key (.keep r d h s k)) p :=
  e.mono fun _ u _ _ _ _ _ q => u _ q
theorem every_whenever {P : Ask E L kem.CT → Prop} {n} {p : Fin n → Prop} {f : Fin n → Reshare.Steps E L kem.CT α} (h : ∀ k, Every P (f k)) :
    Every P (whenever p f) := every_each fun k => by split_ifs; exacts [every_map _ (h k), trivial]
/-- Tags and their tests are mild, and they form no key. -/
theorem every_tags {P : Ask E L kem.CT → Prop} (h : ∀ r x, P (.key (.tag r x))) (r o Q d n w) : Every P (Role.tags r o Q d n w) :=
  every_whenever fun _ => every_call (h ..)
theorem every_heard {P : Ask E L kem.CT → Prop} (h : ∀ r x t, P (.key (.test r x t))) (r o Q d n w t) : Every P (Role.heard r o Q d n w t) :=
  every_map _ (every_whenever fun _ => every_call (h ..))
theorem soft_tags (r o Q d n w) : X.Soft v (Role.tags r o Q d n w) := every_tags (fun _ _ _ e => by cases e; trivial) ..
theorem soft_heard (r o Q d n w t) : X.Soft v (Role.heard r o Q d n w t) := every_heard (fun _ _ _ _ e => by cases e; trivial) ..
theorem soft_key {x} (h : X.Mild v x) : X.Soft v (keys x) := every_call fun _ e => by cases e; exact h
theorem soft_digest (x) : X.Soft v (digestOf x) := every_call nofun
end Scene

/-! ## The turns of a run -/
/-- The output is no dealing, no addition and no new share. -/
def Flat : Output ⊕ Reply kem.CT → Prop | .inr (.points ..) | .inr (.bytes _) | .inr (.stored _) => False | _ => True
theorem after_flat (f : Marks L) (c : Core E L) (r) {y : Output ⊕ Reply kem.CT} (h : Flat y) : f.after c r y = f := by
  unfold Marks.after; split <;> first | rfl | exact h.elim
/-- From the stages old and old' of both sides to the new ones, with the output, in a step that makes no request. -/
inductive Turn (f : Marks L) (i : Seat L) (left : Bool) (old old' : Stage L) : Output ⊕ Reply kem.CT → Stage L → Stage L → Prop
  | same {y} : Flat y → Turn f i left old old' y old old'
  | stop : Turn f i left old old' (.inr .dropped) .idle .idle
  | greet {u k o a n} : left → Turn f i left old old' (.inr (.greeting u k)) (.greeted o a n) (.greeted o a n)
  | join {o a n k o' d} : old = .greeted o a n → Turn f i left old old' (.inr (.tags k)) (.joined o' d) (.joined o' d)
  | deal {o d y k} : old = .joined o d → f.of i o.me d = false → Turn f i left old old' (.inr (.points y k)) .idle .idle
  | add {o d p y} : old = .joined o d → f.of i o.me d = false → Turn f i left old old' (.inr (.bytes y)) (.added o d p y) (.added o d p y)
  | weigh {o d p p' y k view w} : old = .added o d p y → old' = .added o d p' y →
      Turn f i left old old' (.inr (.tags k)) (.weighed o d view p w) (.weighed o d view p' w)
  | list {o d view p w a v} : old = .weighed o d view p w → f.runs d = some false →
      Turn f i left old old' (.inr (.list v)) (.listed o d view a v) (.listed o d view a v)
namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {x : Input' L kem} {z : Seed}
variable (S : G.Starts Γ s t i run x z)
include S
theorem Starts.marks : (G.after s i run x z).2.g.marks = s.g.marks.after (s.g.core i) run (G.walk s i run x z).1.1 := by rw [S.after]; rfl
theorem Starts.trail {h X} (core : (G.walk s i run x z).1.2 = { coreL s i x with held := h, runs := update (s.g.core i).runs run X }) :
    G.trails Γ s i run x z = Γ.after i run X := by rw [trails, S.after]; simp only [Left.stepped, update_self, core]
/-- The link of a holder whose state of signing stays. -/
theorem Starts.linked {m} (g : Grows t.m m) (slot : m.slot = t.m.slot) (bound : m.bound = t.m.bound) (tries : m.tries = t.m.tries)
    (u : s.g.marks.holds i) (f) : ∀ p ∈ (t.h.core i).held, G.Link ⟨i, p.secrets.handle, f⟩ (G.after s i run x z).2.g.log
      (G.after s i run x z).2.g.trace.hashed m p (t.h.notes.fixed i) := fun p e =>
  (S.rel.signs.link i S.honest u p e).frame (List.subset_cons_self ..) (by rw [S.after]; exact walk_up.1) g (fun _ _ _ => slot ▸ id)
    (fun _ _ => by rw [bound, tries]; exact ⟨rfl, rfl⟩) f
theorem Starts.turn {c' w γ h h' X X'} (right : G.work s t i run x z = (((G.walk s i run x z).1.1, c', t.h.notes), w, t.m, { t.b with gate := γ }))
    (lock : (G.scene s i run x z).Lock (G.walk s i run x z).2 (w, t.m, { t.b with gate := γ }))
    (core : (G.walk s i run x z).1.2 = { coreL s i x with held := h, runs := update (s.g.core i).runs run X })
    (core' : c' = { coreR s t i x with held := h', runs := update (t.h.core i).runs run X' })
    (turn : Turn s.g.marks i x.isLeft ((s.g.core i).runs run) ((t.h.core i).runs run) (G.walk s i run x z).1.1 X X')
    (held : (h = (s.g.core i).held ∧ h' = (t.h.core i).held) ∨ ¬ s.g.marks.holds i ∧ h = h')
    (keys : (G.walk s i run x z).2.2.1.origin i = s.v.origin i ∧ ((G.walk s i run x z).2.2.1.ring i).held = (s.v.ring i).held)
    (weighed : ∀ o d view p v, X = .weighed o d view p v → (s.g.core i).runs run = X ∨
      ∃ c, .inr (.view d c) ∈ (G.walk s i run x z).2.1.hashed ∧ view = G.F.hash (.inr (.view d c)) ∧ v = G.D.weights d c) :
    G.Ends Γ s t i run x z := by
  have D := S.rel.deals
  have fits := S.sane.stage i run
  have mk := S.marks
  have tr := S.trail core
  have set {o d y} (e : (s.g.core i).runs run = .joined o d) (u : s.g.marks.of i o.me d = false) (q : (∃ a k, y = .inr (.points a k)) ∨ ∃ a, y = .inr (.bytes a)) :
      s.g.marks.after (s.g.core i) run (y : Output ⊕ Reply kem.CT) = { s.g.marks with runs := update s.g.marks.runs d (some false) } := by
    rcases q with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp only [Marks.after, e, S.seatL, u]
  have all : (G.after s i run x z).2.g.marks.holds = s.g.marks.holds ∧
      ∀ d, (G.after s i run x z).2.g.marks.runs d = some true → s.g.marks.runs d = some true := by
    have no {d} : ∀ e, update s.g.marks.runs d (some false) e = some true → s.g.marks.runs e = some true := fun e q => by
      by_cases c : e = d
      exacts [by simp [c] at q, (update_of_ne c ..).symm.trans q]
    rw [mk]; generalize (G.walk s i run x z).1.1 = y at turn
    cases turn with
    | deal e u => rw [set e u (.inl ⟨_, _, rfl⟩)]; exact ⟨rfl, no⟩
    | add e u => rw [set e u (.inr ⟨_, rfl⟩)]; exact ⟨rfl, no⟩
    | same a => rw [after_flat _ _ _ a]; exact ⟨rfl, fun _ => id⟩
    | _ => rw [after_flat _ _ _ (by trivial)]; exact ⟨rfl, fun _ => id⟩
  refine S.finish right lock core core' ?_ ?_ (.refl _) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => .inl rfl) (fun _ => keys)
    (fun u => ?_) ?_
  · have st := S.stage
    rw [mk]; generalize (G.walk s i run x z).1.1 = y at turn
    cases turn with
    | same a => rw [after_flat _ _ _ a]; exact st
    | add e u => rw [set e u (.inr ⟨_, rfl⟩)]; simp [fillStage]
    | weigh e e' => rw [after_flat _ _ _ (by trivial)]; rw [e, e'] at st; cases st; rfl
    | list e u => rw [after_flat _ _ _ (by trivial)]; simp [fillStage, u]
    | _ => rfl
  · rw [all.1]
    rcases held with ⟨rfl, rfl⟩ | ⟨a, rfl⟩
    exacts [S.heldL, (if_neg a).symm]
  · rw [all.1] at u
    exact (held.resolve_right fun a => a.1 u).2 ▸ S.linked (.refl _) rfl rfl rfl u _
  rw [S.beyond, right]
  refine S.deals core (fun e => ?_) (fun o d e => ?_) (fun _ y e => ⟨y, e, Subset.refl _⟩)
    (fun d y e => ⟨.inl ⟨y, e, rfl⟩, fun _ q => .inl ⟨y, e, q⟩, fun _ q => .inl ⟨y, e, q⟩, fun _ q => .inl ⟨y, e, q, rfl⟩⟩)
    (fun d e => .inl (all.2 d e)) D.lists ⟨fun _ _ => ⟨rfl, rfl⟩, all.1 ▸ D.held i, ?_⟩ (fun a e d q p => ?_) weighed
  · generalize (G.walk s i run x z).1.1 = y at turn
    cases turn <;> first | exact .inl e | exact .inl rfl | exact .inr ‹_› | simp_all
  · generalize (G.walk s i run x z).1.1 = y at turn
    cases turn <;> first | exact .inl rfl | exact .inr ⟨_, _, _, ‹_›⟩ | cases e
  · rw [all.1]; refine (D.name i).trans ?_
    rcases held with ⟨rfl, -⟩ | ⟨a, -⟩
    exacts [rfl, by rw [if_neg a, if_neg a]]
  · rw [tr] at e; rw [mk]
    simp only [Ghost.after, update_self] at e
    generalize (G.walk s i run x z).1.1 = y at turn
    cases turn with
    | same _ => exact .inl ⟨a, by have := congrFun₂ (after_fits fits) i run; simp only [Ghost.after, update_self] at this; exact this ▸ e, q, rfl, p⟩
    | stop | deal => exact .inl ⟨a, e, q, rfl, .inl (p.resolve_right nofun)⟩
    | greet => cases e; cases q
    | join u => rw [u] at fits; rw [show Γ i run = _ from fits] at e; cases e; exact p.elim nofun nofun
    | add u u' =>
      rw [u] at fits; obtain ⟨_, _, f⟩ := fits; rw [f] at e; cases e; cases q
      exact .inr (.inl (by rw [set u u' (.inr ⟨_, rfl⟩)]; exact update_self ..))
    | weigh u => obtain ⟨a', e', rfl⟩ := Option.map_eq_some_iff.1 e; exact .inl ⟨a', e', q, rfl, .inr (by rw [u]; rfl)⟩
    | list u => exact .inl ⟨a, e, q, rfl, .inr (by rw [u]; rfl)⟩
/-! ## Steps on a message of resharing -/
omit S in
theorem every_advance (c : Core E L) (r) (y : Msg kem.CT) : Every (fun _ => True) (advance c r y) := by
  have key (k : KeyCall L kem.CT) : Every (fun _ => True) (keys (E := E) k) := every_call trivial
  have tags (o Q d n w) : Every (fun _ => True) (Role.tags (E := E) (L := L) (CT := kem.CT) r o Q d n w) := Scene.every_tags (fun _ _ => trivial) ..
  have heard (o Q d n w k) : Every (fun _ => True) (Role.heard (E := E) (L := L) (CT := kem.CT) r o Q d n w k) :=
    Scene.every_heard (fun _ _ _ => trivial) ..
  unfold advance; dsimp only; split
  · refine every_ite (fun _ => every_bind (every_call trivial) fun _ => every_bind (every_each fun k => ?_) fun _ => every_map _ (tags ..))
      fun _ => trivial
    rename_i caps _ _ _; cases caps k; exacts [trivial, key _]
  · exact every_ite (fun _ => trivial) fun _ => every_bind (heard ..) fun _ => every_ite (fun _ => every_bind (key _) fun _ =>
      every_bind (Scene.every_whenever fun _ => key _) fun _ => every_map _ (tags ..)) fun _ => trivial
  · exact every_ite (fun _ => every_bind (heard ..) fun _ => every_ite (fun _ => every_bind (Scene.every_whenever fun _ => key _) fun _ =>
      every_bind (key _) fun _ => trivial) fun _ => trivial) fun _ => trivial
  · exact every_ite (fun _ => every_bind (every_call trivial) fun _ => every_bind (every_call trivial) fun _ => every_map _ (tags ..)) fun _ => trivial
  · exact every_bind (heard ..) fun _ => every_ite (fun _ => trivial) fun _ => trivial
  · exact every_ite (fun _ => every_bind (every_call trivial) fun _ => every_bind (key _) fun _ => every_bind (every_call trivial) fun _ =>
      every_map _ (tags ..)) fun _ => trivial
  · trivial
omit S in
theorem fed_msg (c : Core E L) (y : Msg kem.CT) : fed z (c.step (EK := kem.EK) run (.inr (.inr y))) = Prod.map .inr id <$> advance c run y :=
  (every_map _ (every_advance c run y)).fed z
omit S in
theorem walk_msg (y : Msg kem.CT) : G.walk s i run (.inr (.inr y)) z =
    let a := go (G.scene s i run (.inr (.inr y)) z).ask (advance (coreL s i (.inr (.inr y))) run y) (lane s (.inr (.inr y)))
    ((.inr a.1.1, a.1.2), a.2) := by rw [walk, fed_msg, go_map]; rfl
theorem Starts.seatR : (coreR s t i x).seat = i := S.seat.1
theorem Starts.work_lean {y : Msg kem.CT} {d me} (e : x = .inr (.inr y)) (n : named ((t.h.core i).runs run) = some (d, me))
    (u : s.g.marks.of i me d = true) : G.work s t i run x z =
    let a := go (G.chore i (rolled s.g.log s.g.roll x).1 (s.g.marks.holds i)) (lean (coreR s t i x) run y) (t.h.vault, t.m, t.b)
    ((.inr a.1.1, a.1.2, t.h.notes), a.2) := by
  subst e
  have n' : named ((coreR s t i (.inr (.inr y))).runs run) = some (d, me) := n
  simp only [work, slim, action, n', S.seatR, u, if_true, go_map]
theorem Starts.work_plain (a : ¬ Thin (t.h.core i) t.h.marks x) (b : ¬ Lean (t.h.core i) t.h.marks run x) : G.work s t i run x z =
    let a := go (G.chore i (rolled s.g.log s.g.roll x).1 (s.g.marks.holds i)) (own (fed z ((coreR s t i x).step run x))) (t.h.vault, t.m, t.b)
    ((a.1.1, a.1.2, t.h.notes), a.2) := by
  rw [S.rel.alike.marks] at a b
  simp only [work, slim]; split
  · rename_i e e'; erw [if_neg fun u => a ⟨⟨_, e⟩, Option.isSome_of_mem e', u⟩, go_map]
  · rename_i e e'; erw [if_neg fun u => b ⟨⟨_, e⟩, _, e', u⟩, go_map]
  · rw [go_map]
end World
end Graupel.Reshare.Moves.Mirror
