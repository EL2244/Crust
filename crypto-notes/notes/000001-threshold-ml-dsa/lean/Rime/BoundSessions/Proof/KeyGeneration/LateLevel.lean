import Rime.BoundSessions.Proof.KeyGeneration.LateFrame
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' images)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shown
export Rime.Keygen.Shown (Made Tame tame_bind tame_fixed tame_support)
end Rime.BoundSessions.Keygen.Shown
noncomputable section
namespace Rime.BoundSessions.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} {ok : Ora T ⊕ Cell G → Prop} (C' : PieceSet G) (ld : Party G) (s : Box' T)
theorem serves_78 (i k) : serves 7 s i k = serves 8 s i k := by
  funext x; cases x <;> simp only [serves, drawOf, dealOf, kemOf, keyOf, pairOf, pairKeyOf, ownF, bothF, kidOf, siOf, hash, read, ask, readImage, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, false_and, true_and, and_true]
theorem serves_89 (i k) : serves 9 s i k = serves 8 s i k := by
  funext x; cases x <;> simp only [serves, drawOf, dealOf, kemOf, keyOf, pairOf, pairKeyOf, ownF, bothF, kidOf, siOf, hash, read, ask, readImage, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, false_and, true_and, and_true]
theorem act_78 (x : Op T) (h : ¬ x matches .pub _ | .dealt .. | .tries) : act C' ld 7 s x = act C' ld 8 s x := by
  cases x <;> first | exact absurd rfl h | rfl | simp only [act, serves_78, drawOf, dealOf, kemOf, keyOf, pairOf, pairKeyOf, ownF, bothF, kidOf, siOf, hash, read, ask, readImage, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, false_and, true_and, and_true]
theorem act_89 (x : Op T) (h : ¬ x matches .pub _ | .image .. | .opened _) : act C' ld 9 s x = act C' ld 8 s x := by
  cases x <;> first | exact absurd rfl h | rfl | simp only [act, serves_89, drawOf, dealOf, kemOf, keyOf, pairOf, pairKeyOf, ownF, bothF, kidOf, siOf, hash, read, ask, readImage, Nat.reduceLeDiff, Nat.reduceLT, ↓reduceIte, false_and, true_and, and_true]
def refused (p : Box' T → Act T (α × Box' T)) (s : Box' T) : Low T (Option α × Box' T) := if s.lost ∨ s.won then pure (none, s) else
  (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$> (p s).run
theorem tame_refused {p : Box' T → Act T (α × Box' T)} {P : Box' T → Prop} (h : Calm ok (fun r => P r.2) (p s)) (a : P s)
    (b : P { s with lost := true }) : Tame ok (fun r => P r.2) (refused p s) := by
  unfold refused; split
  · exact a
  · refine tame_bind h fun o ho => ?_
    cases o with
    | none => exact b
    | some r => exact ho r rfl
theorem frozen (lv : ℕ) (x : Op T) (h : s.lost ∨ s.won) : Tame (fun _ => True) (fun r => r.2 = s) (answer C' ld lv x s) := by
  have all : ∀ {α : Type} (p : Low T α), Tame (fun _ => True) (fun _ => True) p := fun p => by
    induction p with
    | ret a => trivial
    | draw p k ih => exact ih
    | ask z k ih => exact ⟨trivial, ih⟩
  cases x with
  | pub z => exact tame_bind (all _) fun _ _ => rfl
  | _ => show Tame _ _ (refuse C' ld lv s _); unfold refuse; rw [if_pos h]; rfl
theorem tame_plain {c : Ora T ⊕ Cell G → Bool} {p : Low T α} {n : ℕ} (h : Law.Plain c p n) : Tame (c · = true) (fun _ => True) p := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2.2 v)⟩
theorem tame_verdict (hk : ∀ y, ok (.inl (.f y))) (c k l a b x y) :
    Tame ok (fun _ => True) (verdict T c (fun y => base (T := T) (.f y)) k l a b x y) := by
  have p : ∀ k m y, Tame ok (fun _ => True) (pointOf (fun y => base (T := T) (.f y)) k m y) := fun k m y => by
    unfold pointOf; cases Strong.sigDecode y with
    | none => trivial
    | some s =>
      have f := fun y => tame_base (T := T) (hk y)
      have d : Tame ok (fun _ => True) (recompute (fun y => base (T := T) (.f y)) k m s) :=
        tame_bind (P := fun _ => True) (tame_bind (f _) fun _ _ => tame_bind (f _) fun _ _ => trivial) fun _ _ => tame_bind (f _) fun _ _ => trivial
      exact tame_bind (P := fun _ => True) (tame_bind d fun _ _ => tame_bind (f _) fun _ _ => trivial) fun _ _ => tame_bind d fun _ _ => trivial
  exact tame_bind (p ..) fun _ _ => tame_bind (p ..) fun _ _ => trivial
def lastOf (c : Win) (o : Option Dealt.Output) (s : Box' T) : Low T Bool := raise ((boxed C' ld 0 T c).last o s)
def firstOf (c : Win) : Low T (Unit × Box' T) := raise ((boxed C' ld 0 T c).first ())
theorem boxed_on (lv : ℕ) (c : Win) : boxed C' ld lv T c =
    Game.on (laws Ora.law Cell.law) (V := Below T) (firstOf C' ld c) (answer C' ld lv) (lastOf C' ld c) := by
  unfold firstOf lastOf boxed Game.on; simp only [raise_lower]
theorem tame_last (hk : ∀ y, ok (.inl (.f y))) (c o) : Tame ok (fun _ => True) (lastOf C' ld c o s) := by
  unfold lastOf boxed Game.on; simp only [raise_lower]
  split
  · trivial
  · split
    · trivial
    · split
      · exact tame_verdict hk ..
      · trivial
theorem last_won (c o) (h : s.won) : lastOf C' ld c o s = pure true := by
  unfold lastOf boxed Game.on; simp only [raise_lower, h, if_true]
theorem last_lost (c o) (h : s.lost ∧ ¬ s.won) : lastOf C' ld c o s = pure false := by
  unfold lastOf boxed Game.on; simp only [raise_lower, h.1, h.2, if_true]; rfl
theorem tame_first (c) : Tame ok (fun y => y.2.shown = [] ∧ y.2.si = none ∧ y.2.image = none ∧ Made y.2) (firstOf (T := T) C' ld c) := by
  unfold firstOf boxed Game.on; simp only [raise_lower]
  exact fun _ => ⟨rfl, rfl, rfl, fun m h => by cases h⟩
instance countable_below [∀ x, Countable (T.A x)] (z : Ora T ⊕ Cell G) : Countable (Below T z) := by
  rcases z with (x | _ | _ | _) | c
  · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
  · infer_instance
  · infer_instance
  · infer_instance
  · cases c <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)

variable (g g' : (z : Ora T ⊕ Cell G) → Below T z)
def Twin (p q : Act T α) : Prop := fixed g p.run = fixed g' q.run
variable {g g'}
theorem twin_bind {p q : Act T α} {f f' : α → Act T β} (h : Twin g g' p q) (h' : ∀ a, Twin g g' (f a) (f' a)) :
    Twin g g' (p >>= f) (q >>= f') := by
  show fixed g (p.run >>= _) = fixed g' (q.run >>= _)
  rw [fixed_bind, fixed_bind, h]; congr 1; funext o
  cases o with
  | none => rfl
  | some a => exact h' a
theorem twin_must {c : Prop} {f f' : Unit → Act T β} (h : c → Twin g g' (f ()) (f' ())) : Twin g g' (must c >>= f) (must c >>= f') := by
  unfold must; split
  · exact h ‹_›
  · rfl
theorem twin_got {o : Option α} {f f' : α → Act T β} (h : ∀ a, o = some a → Twin g g' (f a) (f' a)) :
    Twin g g' (got o >>= f) (got o >>= f') := by
  cases o with
  | none => rfl
  | some a => exact h a rfl
theorem twin_calm {P : α → Prop} {p : Act T α} (h : Calm ok P p) (u : ∀ z, ok z → g z = g' z) : Twin g g' p p := tame_fixed h u
theorem twin_pass {P : α → Prop} {p : Act T α} {f f' : α → Act T β} (h : Calm ok P p) (u : ∀ z, ok z → g z = g' z)
    (h' : ∀ a, P a → Twin g g' (f a) (f' a)) : Twin g g' (p >>= f) (p >>= f') := by
  show fixed g (p.run >>= _) = fixed g' (p.run >>= _)
  rw [fixed_bind, fixed_bind, ← tame_fixed h u]
  refine PMF.ext fun b => ?_
  simp only [PMF.bind_apply]; congr 1; funext o
  by_cases e : o ∈ (fixed g p.run).support
  · cases o with
    | none => rfl
    | some a => exact congrArg (_ * ·) (congrFun (congrArg _ (h' a (tame_support h g _ e a rfl))) b)
  · rw [PMF.mem_support_iff, not_not] at e; simp [e]
theorem twin_refused {p q : Box' T → Act T (α × Box' T)} (h : Twin g g' (p s) (q s)) :
    fixed g (refused p s) = fixed g' (refused q s) := by
  unfold refused; split
  · rfl
  · rw [fixed_map, fixed_map, h]
end Rime.BoundSessions.Keygen.Shown
