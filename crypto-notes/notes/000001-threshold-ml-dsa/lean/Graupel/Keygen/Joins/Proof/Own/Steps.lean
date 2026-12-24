import Graupel.Keygen.Joins.Proof.Own.Alike
/-! # Each move other than a pass keeps the relation -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Own
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs scene)
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Probed
open MoulinUnaided.EngineWire.Apart (leaves_map leaves_mono leaves_bind leaves_all leaves_state link_same)
open Program (rest rules Sized)
open Effects (sight)
open Links.Own (Notes rows Cuts Full owed)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type} {F : After J.late.Hist α}
  {Q : ℕ} {L : Limits} {n : ℕ} {X υ : Type} {RX : X → Type} {H : Cuts J RX υ} {s : Crs (Program.setup T N C R)}
  {S : Moulin.Engine.Run (Program.setup T N C R) → Prop} {w : EngineWire.Whole J.engine} {k k' : (Later J loads F Q).σ}
  {p : J.late.Name × Party → Option (List J.late.Past)} {v v' : Store J} {ν : Notes J} {gone : J.late.Name → Option (List J.late.Past)}
  {leads : List ℕ} {U : υ}

variable (S w v) in
def Effected : (x : Move (face J loads F Q) J.engine ⊕ Small J.engine) → Asking _ _ x → EngineWire.Whole J.engine → Store J → Prop
  | .inl x, y, w₂, v₂ => Effect S x (sight w.2) v y (sight w₂.2) v₂ | .inr _, _, w₂, v₂ => v₂ = v ∧ sight w₂.2 = sight w.2
variable (hQ : Quiets) (hL : Laters) (hS : Sounds (rules T N C R n) S) (two : 2 ≤ N) (I : Alike n s S w k k' p v v' ν gone leads)
section
include hQ hL hS two I
theorem step_still {x} (hx : Still x) {f : _ → Notes J} {g : _ → Record J}
    (e₁ : ownP (RX := RX) J loads F Q L n s (.inl x) ((w, k), p) = (fun r => (r.1, r.2, p)) <$> netP J loads F Q L n s (.inl x) (w, k))
    (e₂ : passing (RX := RX) (.inl x) ν = .ask (.inl x) fun r => .ret (r, f r))
    (e₃ : keeping J loads F Q x { ν.b with passed := gone } = .ask x fun r => .ret (r, g r))
    (h : ∀ r w₂ v₂, Effected S w v x r w₂ v₂ → g r = { (f r).b with passed := gone } ∧ (v₂.1.late ↔ v.1.late) ∧ (f r).b.Agrees w₂ ∧ Known S w₂.2.1.nonces w₂.2.2.1.runs v₂ (f r).final ∧
        (f r).done = ν.done ∧ (f r).went = ν.went ∧ Stays w.2.2.1.runs w₂.2.2.1.runs) :
    Link (Post n s S) (left L n H s (.inl x) (((w, k), p), U, v))
      (right L n H s (.inl x) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  rw [left_net (f := id) e₁, right_ask e₂ e₃, under, under, Functor.map_map, Functor.map_map]
  refine .map ((hQ _ _ _ _ J _ _ F Q L n _ _ _ H S hS two s x w leads k k' U v v' hx
    (fun a m => let ⟨c, e⟩ := List.getElem?_of_mem m; I.known.sound c a e) I.fewer).mono ?_)
  rintro ⟨⟨r, w₂, _⟩, _, v₂⟩ ⟨⟨_, _⟩, _, v₂'⟩ ⟨rfl, rfl, rfl, rfl, ⟨⟩, q, e⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h r w₂ v₂ (by cases x <;> exact e)
  exact .inr ⟨rfl, gone, leads, k', v₂', by rw [← h₁], I.moved hL q h₂ h₃ h₄ h₅ h₆ h₇⟩
theorem step_same {x} (hx : Still x)
    (e₁ : ownP (RX := RX) J loads F Q L n s (.inl x) ((w, k), p) = (fun r => (r.1, r.2, p)) <$> netP J loads F Q L n s (.inl x) (w, k))
    (e₂ : passing (RX := RX) (.inl x) ν = .ask (.inl x) fun r => .ret (r, ν))
    (e₃ : keeping J loads F Q x { ν.b with passed := gone } = .ask x fun r => .ret (r, { ν.b with passed := gone }))
    (h : ∀ r w₂ v₂, Effected S w v x r w₂ v₂ → v₂ = v ∧ sight w₂.2 = sight w.2) :
    Link (Post n s S) (left L n H s (.inl x) (((w, k), p), U, v))
      (right L n H s (.inl x) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  refine step_still hQ hL hS two I hx e₁ e₂ e₃ fun r w₂ v₂ e' => ?_
  obtain ⟨rfl, e⟩ := h r w₂ v₂ e'
  have a := I.agrees.same e
  simp only [sight, Prod.mk.injEq] at e
  exact ⟨rfl, .rfl, a, e.2.1 ▸ e.2.2 ▸ I.known, rfl, rfl, e.2.2 ▸ fun _ _ m _ => m⟩
theorem step_start (j t) : Link (Post n s S) (left L n H s (.inl (.inl (.start j t))) (((w, k), p), U, v))
    (right L n H s (.inl (.inl (.start j t))) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  refine step_still hQ hL hS two I trivial rfl rfl rfl ?_
  rintro _ w₂ _ ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, a, e, h₁, h₂, h₃, h₄⟩⟩
  · have a := I.agrees.same e
    simp only [sight, Prod.mk.injEq] at e
    exact ⟨rfl, .rfl, a, e.2.1 ▸ e.2.2 ▸ I.known, rfl, rfl, e.2.2 ▸ fun _ _ m _ => m⟩
  · have A := I.agrees.start e h₁ h₂ h₃
    simp only [sight, Prod.mk.injEq] at e
    exact ⟨rfl, .rfl, A, e.2.1 ▸ e.2.2 ▸ I.known.start (by rw [h₂]) h₃ h₄, rfl, rfl, e.2.2 ▸ fun _ _ m _ => stays_append _ _ m⟩
theorem step_begin (c ns) : Link (Post n s S) (left L n H s (.inl (.inl (.begin c ns))) (((w, k), p), U, v))
    (right L n H s (.inl (.inl (.begin c ns))) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  refine step_still hQ hL hS two I trivial rfl rfl rfl ?_
  rintro (_ | m) w₂ _ ⟨rfl, ⟨z, e⟩ | ⟨z, h₁, ⟨a, h₂, h₃⟩, e⟩⟩ <;> cases z
  · have a := I.agrees.same e
    simp only [sight, Prod.mk.injEq] at e
    exact ⟨rfl, .rfl, a, e.2.1 ▸ e.2.2 ▸ I.known, rfl, rfl, e.2.2 ▸ fun _ _ m _ => m⟩
  · have A := I.agrees.begin h₁ e
    simp only [sight, Prod.mk.injEq] at e
    exact ⟨rfl, .rfl, A, e.2.1 ▸ e.2.2 ▸ I.known.begin h₁ h₂ h₃, rfl, rfl, e.2.2 ▸ fun _ _ m _ => m⟩
theorem step_key (a i j y) : Link (Post n s S) (left L n H s (.inl (.inl (.key a i j y))) (((w, k), p), U, v))
    (right L n H s (.inl (.inl (.key a i j y))) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  refine step_still hQ hL hS two I trivial rfl rfl rfl ?_
  rintro _ w₂ _ ⟨rfl, e⟩
  have A := I.agrees.key e
  simp only [sight, Prod.mk.injEq] at e
  exact ⟨rfl, .rfl, A, e.2.1 ▸ e.2.2 ▸ I.known, rfl, rfl, e.2.2 ▸ fun _ _ m _ => m⟩
theorem step_reply (c r held sum tags) : Link (Post n s S) (left L n H s (.inl (.inl (.reply c r held sum tags))) (((w, k), p), U, v))
    (right L n H s (.inl (.inl (.reply c r held sum tags))) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  refine step_still hQ hL hS two I trivial rfl rfl rfl ?_
  rintro m w₂ v₂ (⟨rfl, e, q⟩ | ⟨a, o, ns, z, hw, b, e, h₁, h₂, h₃, h₄, q, h₅, h₆⟩)
  · have a := I.agrees.same e
    simp only [sight, Prod.mk.injEq] at e
    exact ⟨rfl, q.1.late, a, e.2.1 ▸ e.2.2 ▸ I.known.grow q, rfl, rfl, e.2.2 ▸ fun _ _ m _ => m⟩
  have hr (d : a.dg.2 = []) := Effects.filled_nonces (Γ := J.engine) (i := a.party) d ns r
  have ka := (I.agrees.2.2.2.2 c a o).1 hw
  have A := @I.agrees.reply (m := m.isSome) (o := o) (n := z) (hw := hw) (e := e) (hr := hr) (f := ⟨h₁, h₂, fun y => by
    rcases hb : b.kept with _ | u
    · exact ka.symm
    · exact absurd y (by simp [hS.idle h₃ (by simp [hb]), show m ≠ none from fun y => by simp [(h₄ y).2] at hb, Option.isSome_iff_ne_none]),
    fun y => (h₄ (by simpa using y)).1⟩)
  have K := I.known.reply hS o z hr hw h₁ h₂ h₃ (fun y => (h₄ y).2) q h₅ h₆
  have st : Stays w.2.2.1.runs (w.2.2.1.runs.set c b) := stays_set hS o (I.known.sound c a o) hw b
  simp only [sight, Prod.mk.injEq] at e
  rw [← e.2.1, ← e.2.2] at K
  rw [← e.2.2] at st
  rcases m with _ | m
  · exact ⟨rfl, q.1.late, A (if_neg nofun).symm, K, rfl, rfl, st⟩
  have z' : ν.b.nonces c = some ns := I.agrees.2.1 ▸ z
  simp only [I.agrees.found o, z']
  refine ⟨trivial, q.1.late, A ((if_pos rfl).trans ?_).symm, K, trivial, trivial, st⟩
  rw [← ((I.agrees.2.2.2.2 c a o).2 (.inl hw)).1]; rfl
end
include I
theorem Alike.stay {β : Type} (a : β) : Link (Post n s S) (pure (a, ((w, k), p), U, v) : Prog (Outer J) Outer.Ans _)
    (pure (a, ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := .pure (.inr ⟨rfl, gone, leads, k', v', rfl, I⟩)
/-- A further call may cut sides. -/
theorem step_cut (y : X) : Link (Post n s S) (left L n H s (.inr y) (((w, k), p), U, v))
    (right L n H s (.inr y) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  have e₁ : left L n H s (.inr y) (((w, k), p), U, v) = (fun r => (r.1.1, ((w, k), p), r.1.2, r.2, v.2)) <$>
      (H y U).serve (fun s M => pure ((), more M s)) v.1 := by
    simp only [left, ownP, hostP, low, Prog.map_eq, Prog.serve, Prog.bind, Prog.bind_assoc]
  have e₂ : right L n H s (.inr y) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v') =
      (fun r => (r.1.1, ν, { ν.b with passed := gone }, (repass leads w, k'), r.1.2, r.2, v'.2)) <$>
      (H y U).serve (fun s M => pure ((), more M s)) v'.1 := by
    simp only [right, passing, noting, under, hostP, low, Prog.map_eq, Prog.serve, Prog.bind, Prog.bind_assoc]
  rw [e₁, e₂]
  refine .map ((Link.run (I := fun M M' => M.read = v.1.read ∧ M'.read = v'.1.read ∧ M'.cut = M.cut ∧ (M'.late → M.late) ∧
    (M.late ∨ ∀ t, v.1.read t → (M.cut t ↔ v.1.cut t))) ?_ _ ⟨rfl, rfl, I.fewer.2.1, I.fewer.2.2.2, .inr fun _ _ => .rfl⟩).mono ?_)
  · rintro t M M' ⟨a, b, c, d, e⟩
    refine .pure ⟨rfl, a, b, by simp only [more, c], Or.imp d fun x => a ▸ I.fewer.2.2.1 _ (b ▸ x), ?_⟩
    exact (Classical.em (more M t).late).imp_right fun x u y => (or_iff_left fun z => x (.inr (a ▸ z ▸ y))).trans
      (e.resolve_left (fun z => x (.inl z)) u y)
  · rintro ⟨⟨r, U⟩, M⟩ ⟨_, M'⟩ ⟨rfl, a, b, c, d, e⟩
    refine (Classical.em M.late).imp_right fun l => ⟨rfl, gone, leads, k', (M', v'.2), rfl, ?_⟩
    exact ⟨⟨I.fewer.1, c, fun t x => a ▸ I.fewer.2.2.1 _ (b ▸ x), d⟩, l, I.agrees, I.known.cuts a (e.resolve_left l), I.done, I.went, I.same,
      I.full, I.leads, I.sessions, I.shared⟩
theorem step_order (hL : Laters) (t i a b c d) : Link (Post n s S) (left L n H s (.inl (.inl (ordered J loads F Q t i (.begin a b c d)))) (((w, k), p), U, v))
    (right L n H s (.inl (.inl (ordered J loads F Q t i (.begin a b c d)))) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  rcases e : p (t, i) with _ | l
  · have : ¬ ν.done (t, i) := by simp [I.done, e]
    simp only [left, right, ownP, passing, e, if_neg this]
    exact I.stay _
  have h : ν.done (t, i) := by simp [I.done, e]
  obtain ⟨⟨_, _, _, _, _⟩, _, _, _⟩ := ν
  obtain rfl := I.agrees.1
  let o (k : Named J.engine) := ordered J loads F Q t i (.begin t (closingReply :: l) (fun _ => some i) fun j =>
    if h : i.val < N ∧ j.val < N then k (keyOf t ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)
  rw [left_net (x := .inl (.inl (ordered J loads F Q t i (.begin a b c d)))) (y := .inl (.inl (o w.2.2.2.1.1))) (f := id) (by simp only [ownP, e]; rfl),
    right_ask (x := .inl (ordered J loads F Q t i (.begin a b c d))) (x' := .inl (o w.2.2.2.1.1)) 
      (by rw [passing, if_pos h]) (by simp only [keeping, I.same _ l e]; rfl)]
  refine .map ((link_base hL I _ (fun _ e => by cases e) fun _ _ _ _ _ _ z => by cases z; exact h).mono fun r r' z => .inr z)
theorem step_base (hL : Laters) (y) : Link (Post n s S) (left L n H s (.inl (.inl (.base y))) (((w, k), p), U, v))
    (right L n H s (.inl (.inl (.base y))) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
  have plain (y) (h₁ : ∀ t, y ≠ .name t) (h₂ : ∀ t i b c d e, y ≠ .within t (.inr (.inr (.inr (i, .begin b c d e)))))
      (e₁ : ownP (RX := RX) J loads F Q L n s (.inl (.inl (.base (.inl y)))) ((w, k), p) =
        (fun r => (r.1, r.2, p)) <$> netP J loads F Q L n s (.inl (.inl (.base (.inl y)))) (w, k))
      (e₂ : passing (RX := RX) (.inl (.inl (.base (.inl y)))) ν = .ask (.inl (.inl (.base (.inl y)))) fun r => .ret (r, ν))
      (e₃ : keeping J loads F Q (.inl (.base (.inl y))) { ν.b with passed := gone } =
        .ask (.inl (.base (.inl y))) fun r => .ret (r, { ν.b with passed := gone })) :
      Link (Post n s S) (left L n H s (.inl (.inl (.base (.inl y)))) (((w, k), p), U, v))
        (right L n H s (.inl (.inl (.base (.inl y)))) (ν, { ν.b with passed := gone }, (repass leads w, k'), U, v')) := by
    rw [left_net (f := id) e₁, right_ask e₂ e₃]
    exact .map ((link_base hL I _ h₁ fun _ _ _ _ _ _ z => absurd z (h₂ _ _ _ _ _ _)).mono fun r r' z => .inr z)
  rcases y with (y | y | ⟨t, y | y | y | ⟨i, ⟨_, _, _, _⟩ | ⟨_, _, _⟩⟩⟩ | y) | y
  case inl.name => exact I.stay _
  case inl.within.inr.inr.inr.begin => exact step_order I hL _ _ _ _ _ _
  case inr =>
    rw [left_net (f := id) (y := .inl (.inl (.base (.inr y)))) rfl, right_ask (x := .inl (.base (.inr y))) (x' := .inl (.base (.inr y))) rfl rfl,
      under_shut, under_shut]
    exact I.stay _
  all_goals exact plain _ (fun _ => nofun) (fun _ _ _ _ _ _ => nofun) rfl rfl rfl
end Graupel.Keygen.Links.Joins.Own
