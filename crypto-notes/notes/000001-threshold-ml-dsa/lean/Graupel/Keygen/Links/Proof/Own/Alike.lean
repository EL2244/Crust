import Graupel.Keygen.Links.Proof.Own.Tied
/-! # The two games as hosts over the public oracles, and the relation between their states -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Own
open Classical Finset Function Common Common.Threshold Whole
open Moulin.Engine (Crs scene)
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
open MoulinUnaided.EngineWire.Apart (leaves_map leaves_mono leaves_bind leaves_all leaves_state link_same)
open Program (rest rules Sized)
open Effects (sight)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} {L : Limits} {n : ℕ} {X υ : Type} {RX : X → Type} {H : Cuts J RX υ} {s : Crs (Program.setup T N C R)}

variable (J loads F Q) in
abbrev Net := EngineWire.Whole J.engine × (Later J loads F Q).σ
variable (J loads F Q X) in
abbrev Ask := (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X
abbrev Ask.Ans (RX : X → Type) : Ask J loads F Q X → Type := Two (Asking (J.face loads F Q) J.engine) RX
section
variable (L n H s)
def under (x : Ask J loads F Q X) (u : Net J loads F Q × υ × Store J) : Prog (Outer J) Outer.Ans (x.Ans RX × Net J loads F Q × υ × Store J) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (netP J loads F Q L n s x u.1).serve (low loads F Q H) u.2
def left (x : Ask J loads F Q X) (u : State J loads F Q × υ × Store J) : Prog (Outer J) Outer.Ans (x.Ans RX × State J loads F Q × υ × Store J) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ownP J loads F Q L n s x u.1).serve (low loads F Q H) u.2
def noting : (x : Ask J loads F Q X) → Record J → Prog (Ask J loads F Q X) (Ask.Ans RX) (x.Ans RX × Record J)
  | .inl x, b => (keeping J loads F Q x b).via fun z => .ask (.inl z) .ret
  | .inr z, b => .ask (.inr z) fun r => .ret (r, b)
def right (x : Ask J loads F Q X) (u : Notes J × Record J × Net J loads F Q × υ × Store J) :
    Prog (Outer J) Outer.Ans (x.Ans RX × Notes J × Record J × Net J loads F Q × υ × Store J) :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((passing x u.1).serve noting u.2.1).serve (under L n H s) u.2.2
/-- The rows that a party is owed are those of its run in the session. -/
def owed (runs : List (Moulin.Engine.Run (Program.setup T N C R))) (y : Name (Program.setup T N C R)) (j : Party) (x : Held) : Prop :=
  ∀ i : Fin N, i ∉ (Program.setup T N C R).C → .ofNat 128 i = j → ∀ c, y.2 i = .inl c → ∀ a ∈ runs[c]?, x = rows n s a
structure Alike (S : Moulin.Engine.Run (Program.setup T N C R) → Prop) (w : EngineWire.Whole J.engine) (k k' : (Later J loads F Q).σ)
    (p : J.late.Name × Party → Option (List J.late.Past)) (v v' : Store J) (ν : Notes J) (gone : J.late.Name → Option (List J.late.Past))
    (leads : List ℕ) : Prop where
  fewer : Fewer v v'
  early : ¬ v.1.late
  agrees : ν.b.Agrees w
  known : Known S w.2.1.nonces w.2.2.1.runs v ν.final
  done : ∀ y, ν.done y ↔ (p y).isSome
  went : ∀ y, ν.went y ↔ (gone y).isSome
  same : ∀ y, ∀ l ∈ p y, gone y.1 = some l
  full : ∀ y, ∀ l ∈ gone y, Full w.2.2.1.runs y l
  leads : ∀ c ∈ leads, ∃ a ∈ w.2.2.1.runs[c]?, a.kept.isSome ∧ ν.went (nameOf a.dg)
  sessions : Sessions T N C loads F Q ν.went ν.done (owed n s w.2.2.1.runs) k.1.2 k'.1.2
def Follow (S : Moulin.Engine.Run (Program.setup T N C R) → Prop) (u : State J loads F Q × υ × Store J) (u' : Notes J × Record J × Net J loads F Q × υ × Store J) :
    Prop := ∃ gone leads k' v',
  u'.2 = ({ u'.1.b with passed := gone }, (repass leads u.1.1.1, k'), u.2.1, v') ∧ Alike n s S u.1.1.1 u.1.1.2 k' u.1.2 u.2.2 v' u'.1 gone leads
def Post (S : Moulin.Engine.Run (Program.setup T N C R) → Prop) {β : Type} (r : β × State J loads F Q × υ × Store J)
    (r' : β × Notes J × Record J × Net J loads F Q × υ × Store J) : Prop :=
  r.2.2.2.1.late ∨ r.1 = r'.1 ∧ Follow n s S r.2 r'.2
end
variable {S : Moulin.Engine.Run (Program.setup T N C R) → Prop} {w w₂ : EngineWire.Whole J.engine} {k k' k₂ k₂' : (Later J loads F Q).σ}
  {p : J.late.Name × Party → Option (List J.late.Past)} {v v' v₂ v₂' : Store J} {ν ν₂ : Notes J} {gone : J.late.Name → Option (List J.late.Past)}
  {leads : List ℕ} {U : υ}
theorem Alike.moved (hL : Laters) (I : Alike n s S w k k' p v v' ν gone leads) (f : Fewer v₂ v₂') (l : v₂.1.late ↔ v.1.late) (A : ν₂.b.Agrees w₂)
    (K : Known S w₂.2.1.nonces w₂.2.2.1.runs v₂ ν₂.final) (d : ν₂.done = ν.done) (g : ν₂.went = ν.went) (q : Stays w.2.2.1.runs w₂.2.2.1.runs) :
    Alike n s S w₂ k k' p v₂ v₂' ν₂ gone leads := by
  refine ⟨f, mt l.1 I.early, A, K, d ▸ I.done, g ▸ I.went, I.same, fun y l m j o => (I.full y l m j o).imp fun c ⟨x, a, e, z⟩ =>
    ⟨x, a, q c a e z.2.2, z⟩, fun c m => (I.leads c m).imp fun a ⟨e, z⟩ => ⟨q c a e z.1, g ▸ z⟩, ?_⟩
  rw [d, g]
  refine (hL _ _ _ _ J _ _ _ _ _ _ _ _ _ I.sessions).2.2.1 _ fun y j x o h i hi e c m a r => ?_
  obtain ⟨l, o⟩ := Option.isSome_iff_exists.1 ((I.went y).1 o)
  obtain ⟨_, m', b, r', z⟩ := I.full y l o i hi
  cases m.symm.trans m'
  cases Option.mem_unique r (q c b r' z.2.2)
  exact h i hi e c m a r'
theorem Alike.later (I : Alike n s S w k k' p v v' ν gone leads) (f : Fewer v₂ v₂') (q : Adds (fun _ => False) v v₂)
    (h : Sessions T N C loads F Q ν.went ν.done (owed n s w.2.2.1.runs) k₂.1.2 k₂'.1.2) : Alike n s S w k₂ k₂' p v₂ v₂' ν gone leads :=
  ⟨f, mt q.1.late.1 I.early, I.agrees, I.known.grow q, I.done, I.went, I.same, I.full, I.leads, h⟩

/-! ## Programs of the later rounds over the store -/
theorem link_later {β γ : Type} {P : β → γ → Prop} {q : Prog (Later J loads F Q).Z (Later J loads F Q).V β} {q'} (h : Link P q q') (f : Fewer v v') :
    Link (fun r r' => P r.1 r'.1 ∧ r.2.1 = U ∧ r'.2.1 = U ∧ Fewer r.2.2 r'.2.2 ∧ Adds (fun _ => False) v r.2.2)
      ((q.via fun y => .ask (.inl y) .ret).serve (low loads F Q H) (U, v)) ((q'.via fun y => .ask (.inl y) .ret).serve (low loads F Q H) (U, v')) := by
  rw [serve_via, serve_via]
  refine ((h.serve _ (U, v)).trans (Link.run (I := fun u u' => u.1 = U ∧ u'.1 = U ∧ Fewer u.2 u'.2 ∧ Adds (fun _ => False) v u.2) ?_ q'
    ⟨rfl, rfl, f, .refl _⟩)).mono fun r r' ⟨y, a, b⟩ => ⟨b.1 ▸ a.1, a.2 ▸ b.2⟩
  rintro (z | y | y) ⟨_, u⟩ ⟨_, u'⟩ ⟨rfl, rfl, f, a⟩
  · exact Apart.link_ask _ fun _ => .pure ⟨rfl, rfl, rfl, f, a⟩
  · refine Link.same ?_ (.of_eq (serve_call ..)) (.of_eq (serve_call ..))
    exact .map (((link_look f _).and_leaves (leaves_look (P := fun _ => False) _ u fun _ e => by cases e)).mono fun r r' e =>
      ⟨congrArg (fun y : Broad => y.2) e.1.1, rfl, rfl, e.1.2, a.trans e.2.1⟩)
  · exact Apart.link_ask _ fun _ => .pure ⟨rfl, rfl, rfl, f, a⟩
theorem under_base (y) (u : υ × Store J) : under L n H s (.inl (.inl (.base (.inl y)))) ((w, k), u) =
    (fun r => (some r.1.1, (w, r.1.2, k.2), r.2)) <$>
      (((many J.late T N C loads F Q).answer y k.1).via fun y => .ask (.inl y) .ret).serve (low loads F Q H) u := by
  rw [under, netP, hostP, lines_base, if_pos (by exact rfl), Apart.ask_serve, atopP, Moulin.Engine.After.around]
  erw [via_map, serve_map, serve_map, serve_map]
  simp only [Functor.map_map]; rfl
theorem under_shut (y) (u : Net J loads F Q × υ × Store J) : under L n H s (.inl (.inl (.base (.inr y)))) u = pure (none, u) := by
  rw [under, netP, hostP, lines_base, if_neg nofun]; rfl
theorem link_base (hL : Laters) (I : Alike n s S w k k' p v v' ν gone leads) (y) (h₁ : ∀ t, y ≠ .name t)
    (h₂ : ∀ t i b c d e, y = .within t (.inr (.inr (.inr (i, .begin b c d e)))) → ν.done (t, i)) :
    Link (fun r r' => r.1 = r'.1 ∧ Follow n s S ((r.2.1, p), r.2.2) (ν, { ν.b with passed := gone }, r'.2))
      (under L n H s (.inl (.inl (.base (.inl y)))) ((w, k), U, v)) (under L n H s (.inl (.inl (.base (.inl y)))) ((repass leads w, k'), U, v')) := by
  rw [under_base, under_base]
  refine .map ((link_later ((hL _ _ _ _ J _ _ _ _ _ _ _ _ _ I.sessions).1 y k.1.1 k'.1.1 h₁ h₂) I.fewer).mono ?_)
  rintro ⟨⟨a, l⟩, _, u⟩ ⟨⟨_, l'⟩, _, u'⟩ ⟨⟨rfl, h⟩, rfl, ⟨⟩, f, q⟩
  exact ⟨rfl, gone, leads, _, u', rfl, I.later f q h⟩
/-- The layers pass one call on. -/
theorem right_ask {x x' : Move (J.face loads F Q) J.engine ⊕ Small J.engine} {y : Ask J loads F Q X} {b : Record J} {z} {f : _ → _} {g : _ → _}
    (e : passing y ν = .ask (.inl x) fun r => .ret (f r)) (e' : keeping J loads F Q x b = .ask x' fun r => .ret (g r)) :
    right L n H s y (ν, b, z) = (fun r => ((f (g r.1).1).1, (f (g r.1).1).2, (g r.1).2, r.2)) <$> under L n H s (.inl x') z := by
  rw [right, e, Apart.ask_serve, noting, e']
  simp only [Prog.via, Prog.map_eq, Prog.bind_assoc, Prog.bind, Prog.serve]
theorem left_net {x y : Ask J loads F Q X} {t u} {f : _ → _}
    (e : ownP J loads F Q L n s x (t, p) = (fun r => (f r.1, r.2, p)) <$> netP J loads F Q L n s y t) :
    left L n H s x ((t, p), u) = (fun r => (f r.1, (r.2.1, p), r.2.2)) <$> under L n H s y (t, u) := by
  rw [left, e, under, serve_map, Functor.map_map, Functor.map_map]
end Graupel.Keygen.Links.Own
