import RimeCapped.Keygen.Proof.DrawWorth
noncomputable section
namespace RimeCapped.Keygen.Hops.Couple
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {S S' : Type} {C' : PieceSet G} {ld : Party G}
structure Core (G : Setting) where
  (pid : Option Dig) (roots : List Dig) (made : ℕ → Option (Party G × Key)) (mine : Option ℕ) (past : List ℕ)
  (star : Option (Party G → ℕ)) (kem : ℕ → Option Dig) (sent : Party G → Party G → Bool) (image : Option Dig)
  (macs pads : List (Party G × Dig)) (closed : List (Party G × Dig × Dig))
def core (s : Box' T) : Core G := ⟨s.pid, s.roots, s.made, s.mine, s.past, s.star, s.kem, fun a j => (s.sent a j).isSome,
  s.image.map (·.1), s.macs, s.pads, s.closed⟩
variable (C' ld) (lv lv' : ℕ) (h : Host T S) (h' : Host T S') (A : S → S' → Prop) (s : Box' T)
abbrev Even {α : Type} (p p' : Act T α) : Prop := ∀ D N, (∀ t t', A t t' → N t t') → Cp h h' D N A (fun _ => A) p p'
structure Atoms : Prop where
  (low : lv ≤ 3) (low' : lv' ≤ 3)
  base : ∀ z, (∀ d x, z ≠ .h (.dealDraw d x)) → Cq h h' A (fun _ => A) (base z) (base z)
  seed : ∀ ms, Honest ld → s.star = some ms → (s.made (ms ld)).isSome → Even h h' A (seedOf C' lv s (ms ld)) (seedOf C' lv' s (ms ld))
  coin : Even h h' A (coinOf lv s) (coinOf lv' s)
  root : ∀ a, Even h h' A (rootOf lv s a) (rootOf lv' s a)
  kem : ∀ m, Even h h' A (kemOf lv s m) (kemOf lv' s m)
  si : ∀ V, s.image.map (·.1) = some V → Even h h' A (siOf ld lv s V) (siOf ld lv' s V)
attribute [local irreducible] Cp Cq
variable {C' ld lv lv' h h' A s}
theorem cp_keep {α β : Type} {D N} {p p' : Act T α} {f : α → β} {P : β → Prop} (e : Cp h h' D N A (fun _ => A) p p') (i : ∀ a, P (f a)) :
    Cp h h' D N A (fun a u u' => A u u' ∧ P a) (f <$> p) (f <$> p') := cp_map (cp_weak e (fun _ _ r => r) fun a _ _ r => ⟨r, i a⟩)
theorem cp_map' {α β : Type} {D N} {p p' : Act T α} {f : α → β} (e : Cp h h' D N A (fun _ => A) p p') :
    Cp h h' D N A (fun _ => A) (f <$> p) (f <$> p') := cp_map e
theorem cp_same {α : Type} {D N} {a : α} : Cp h h' D N A (fun _ => A) (pure a) (pure a) := cp_pure fun _ _ r => r
theorem cp_done {α : Type} {D N} {a : α} {P : α → Prop} (e : P a) : Cp h h' D N A (fun a u u' => A u u' ∧ P a) (pure a) (pure a) :=
  cp_pure fun _ _ r => ⟨r, e⟩
theorem starOf_even (a : Party G) : Even h h' A (starOf s a) (starOf s a) := fun _ _ n =>
  cp_must n fun _ => cp_got n fun _ _ => cp_next (cp_discard (cp_got' n)) fun _ => cp_same
theorem cp_starOf {β : Type} {D N} {A : S → S' → Prop} {B} {a : Party G} {f f' : ℕ → Act T β} (n : ∀ t t', A t t' → N t t')
    (e : ∀ ms, Honest a → s.star = some ms → (s.made (ms a)).isSome → Cp h h' D N A B (f (ms a)) (f' (ms a))) :
    Cp h h' D N A B (starOf s a >>= f) (starOf s a >>= f') := by
  simp only [starOf, LawfulMonad.bind_assoc, pure_bind, Functor.discard, map_const, Function.comp, bind_map_left]
  exact cp_must n fun i => cp_got n fun ms j => cp_got n fun _ k => e ms i j (by simp [k])
theorem not_le {lv : ℕ} (l : lv ≤ 3) : ¬ 4 ≤ lv ∧ ¬ 5 ≤ lv ∧ ¬ 6 ≤ lv ∧ ¬ 7 ≤ lv ∧ ¬ 8 ≤ lv ∧ ¬ 9 ≤ lv ∧ ¬ 10 ≤ lv ∧ lv < 13 := by omega
namespace Atoms
variable (at' : Atoms C' ld lv lv' h h' A s)
include at'
theorem pt {D N} (x : Point G) (e : ∀ d y, x ≠ .dealDraw d y := by simp) :
    Cp h h' D N A (fun _ => A) (up (Hops.base (.h x))) (up (Hops.base (.h x))) := cp_up (at'.base _ (by simpa using e))
theorem key (a : Party G) : Even h h' A (keyOf lv s a) (keyOf lv' s a) := fun D N n => by
  simp only [keyOf, not_le at'.low, not_le at'.low', if_false]
  exact cp_next (at'.root a D N n) fun _ => at'.pt (.rootKey _)
theorem pair (s : Box' T) (a j : Party G) (V i) : Even h h' A (pairOf lv s a j V i) (pairOf lv' s a j V i) := fun D N n => by
  simp only [pairOf, not_le at'.low, not_le at'.low', if_false]
  exact cp_got n fun _ _ => cp_next cp_same fun _ => at'.pt (.pair ..)
theorem pairKey (a j : Party G) : Even h h' A (pairKeyOf lv s a j) (pairKeyOf lv' s a j) := fun D N n => by
  simp only [pairKeyOf, not_le at'.low, not_le at'.low', if_false]
  exact cp_got n fun x _ => cp_next (at'.pair s a j x.2.2 (number a) D N n) fun _ => cp_next (at'.pt (.give _)) fun _ => at'.pt (.pairKey _)
theorem own (a : Party G) (u) : Even h h' A (ownF lv s a u) (ownF lv' s a u) := fun D N n => by
  simp only [ownF, not_le at'.low, not_le at'.low', if_false]; exact cp_map' (at'.key a D N n)
theorem both (a j : Party G) (u) : Even h h' A (bothF lv s a j u) (bothF lv' s a j u) := fun D N n => by
  simp only [bothF, not_le at'.low, not_le at'.low', if_false]; exact cp_must n fun _ => cp_map' (at'.pairKey a j D N n)
theorem kid (a : Party G) : Even h h' A (kidOf lv s a) (kidOf lv' s a) := fun D N n => by
  unfold kidOf; exact cp_got n fun _ _ => cp_next (at'.pt (.id _)) fun d => at'.own a (.id _ d) D N n
theorem tries (key sid) (l used seen) : Even h h' A (triesOf C' key sid l used seen) (triesOf C' key sid l used seen) := fun D N n => by
  induction l generalizing used seen with
  | nil => exact (cp_same : Cp h h' D N A _ (pure none) (pure none))
  | cons r l ih =>
    refine cp_next (at'.pt (.piece ..)) fun _ => cp_must n fun _ => ?_
    split
    · exact cp_same
    · exact cp_next (at'.pt (.check ..)) fun _ => cp_must n fun _ => cp_ite (fun _ => cp_same) fun _ => ih _ _
theorem serve (i k x) : Cq h h' A (fun _ => A) (serves lv s i k x) (serves lv' s i k x) := by
  cases x with
  | h x => exact at'.base (.s x) (by simp)
  | f y => exact at'.base (.f y) (by simp)
  | own u => exact cq_map (cq_run (at'.own i u _ _ fun _ _ r => r))
  | pair j u => exact cq_ite (fun _ => cq_map (cq_run (at'.both _ _ u _ _ fun _ _ r => r))) fun _ => cq_pure fun _ _ r => r
theorem coins (pid : Dig) (c : Party G → Key) : Cq h h' A (fun _ => A)
    (each G.n fun j => if Honest j then pure (0 : Dig) else Hops.base (.h (.coin pid j (c j))))
    (each G.n fun j => if Honest j then pure (0 : Dig) else Hops.base (.h (.coin pid j (c j)))) :=
  cq_each fun j => cq_ite (fun _ => cq_pure fun _ _ r => r) fun _ => at'.base (.h (.coin pid j (c j))) (by simp)
end Atoms
theorem read_low {lv : ℕ} (l : lv ≤ 3) (s : Box' T) (x : Point G) : read C' ld lv s x = base (.h x) := ask_low C' ld (by omega) s (.h x)
end RimeCapped.Keygen.Hops.Couple
