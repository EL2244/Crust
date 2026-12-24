import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Agrees
import Graupel.Adaptive.Keygen.Statement.KeyedBack
/-! # Part (b) under keys: the adversary of RoundsKeyed makes allowed moves alone -/
noncomputable section
namespace Graupel.Adaptive.Keygen.KeyedBack
open Classical Finset Function Common Common.Threshold
open Net (Seat)
open Rounds (Joint)
open RoundsKeyed (unkeyed looking passing moving proper Book Naming)
open RoundsBack (Discreet Fitting downed)
variable {T N : ℕ} {J : Joint N} {m : ℕ} {E : Evaluator} {F : Primitives E} {α β : Type}

/-- The names of the coordinator's keys. -/
abbrev shown : (RoundsKeyed.joint J m).KeyName → Prop := fun a : Naming m => a.isRight
abbrev Both (T : ℕ) (J : Joint N) (m : ℕ) (F : Primitives E) :=
  Prog (Rounds.Move T (RoundsKeyed.joint J m) F ⊕ RoundsKeyed.Own) (Two (Rounds.Move.Ans T _ F) fun _ => Keygen.Links.Coins)
/-- Allowed moves alone, beside the private calls, with a condition at the end. -/
def Along (post : Finset Party → α → Prop) : Finset Party → Both T J m F α → Prop
  | C, .ret a => post C a
  | C, .draw _ k => ∀ b, Along post C (k b)
  | C, .ask (.inl x) k => Fitting T F (RoundsKeyed.joint J m) shown C x ∧ ∀ r, Along post (downed T F _ x r C) (k r)
  | C, .ask (.inr _) k => ∀ r, Along post C (k r)
theorem Along.bind {post : Finset Party → α → Prop} {post' : Finset Party → β → Prop} {C} {p : Both T J m F α} {f : α → Both T J m F β}
    (e : Along post C p) (k : ∀ C a, post C a → Along post' C (f a)) : Along post' C (p >>= f) := by
  induction p generalizing C with
  | ret a => exact k C a e
  | draw l g ih => exact fun b => ih b (e b)
  | ask x g ih =>
    rcases x with x | x
    exacts [⟨e.1, fun r => ih r (e.2 r)⟩, fun r => ih r (e r)]
theorem Along.served {post : Finset Party → α → Prop} {C} {p : Both T J m F α} (e : Along post C p) (t) :
    Discreet T F (RoundsKeyed.joint J m) shown C (p.serve (keeps fun _ => unif Keygen.Links.Coins) t) := by
  induction p generalizing C t with
  | ret a => trivial
  | draw l g ih => exact fun b => ih b (e b) t
  | ask x g ih =>
    rcases x with x | x
    · exact ⟨e.1, fun r => ih r (e.2 r) t⟩
    rcases q : t x with _ | y
    · simp only [Prog.serve, keeps, q]; exact fun b => ih b (e b) _
    · simp only [Prog.serve, keeps, q]; exact ih y (e y) t
theorem along_looking (K : RoundsKeyed.Keys m) (A : RoundsKeyed.Adversary T J m F) (s) : Along (fun _ _ => True) ∅ (looking T J m F K A s) := by
  refine Along.bind (post := fun _ _ => True) ?_ fun _ _ _ => trivial
  show Along _ (Book.start (N := N) m).fallen _
  generalize Book.start (N := N) m = b
  generalize A s = X
  induction X generalizing b with
  | ret a => trivial
  | draw l k ih => exact fun y => ih y b
  | ask x k ih =>
    refine Along.bind (post := fun C r => r.2.fallen = C) ?_ fun C r e => e ▸ ih r.1 r.2
    rcases x with x | j | ⟨a, x⟩ | ⟨a, d⟩ | ⟨a, y⟩
    · rcases x with x | j | _ | ⟨j, i, r, x, t, names⟩ | ⟨j, i, t⟩ | _ | _ | _ | _
      · rcases x with _ | _ | _ | ⟨_, _ | _⟩ | _ | _ | _ <;> first | rfl | exact ⟨trivial, fun _ => rfl⟩
      case reply =>
        refine ⟨fun p _ live => ?_, fun y => ?_⟩
        · show ¬ (proper K b.fallen j.party names p.party).isRight
          unfold proper
          rcases names p.party with _ | _
          · nofun
          · exact fun e => nomatch (congrArg (Sum.isRight (α := Fin (m + 1)) (β := Key)) (if_pos live)).symm.trans e
        · show (ite _ _ _ : Book m).fallen = _
          split_ifs <;> rfl
      case pass => exact ⟨trivial, fun y => by cases y <;> rfl⟩
      all_goals first | rfl | exact ⟨trivial, fun _ => rfl⟩
    · exact ⟨trivial, fun r => by cases r <;> rfl⟩
    · simp only [passing]; split_ifs <;> first | rfl | exact ⟨trivial, fun _ => rfl⟩
    · simp only [passing]; split_ifs <;> first | exact ⟨trivial, fun _ => rfl⟩ | exact fun _ => rfl
    · simp only [passing]
      by_cases q : y.2.1 = y.2.2.1
      · rw [if_pos q]; rfl
      rw [if_neg q]
      refine ⟨?_, fun _ => rfl⟩
      show Sum.isRight (dite _ _ _) ∨ _
      split_ifs with e
      · refine .inr ?_
        have := e.1
        unfold RoundsKeyed.between at this
        rcases le_total y.2.1.party y.2.2.1.party with l | l
        · rwa [min_eq_left l, max_eq_right l] at this
        · rw [min_eq_right l, max_eq_left l] at this; exact this.symm
      · exact .inl rfl
theorem discreet (A : RoundsKeyed.Adversary T J m F) (s) : Discreet T F (RoundsKeyed.joint J m) shown ∅ (unkeyed T J m F A s) :=
  fun K => RoundsBack.Part.Agree.fair_map _ ((along_looking K A s).served _)
attribute [local irreducible] unkeyed Discreet RoundsBack.limit RoundsBack.Terms in
theorem with_of (hides : RoundsKeyed.Hides) (costs : RoundsKeyed.Costs) {x y} (w : RoundsBack.WayBackWith x y) : WayBackWith x y :=
  fun T N J m loads E F c n A qH q qF M m' most u ε e e' a₀ a₁ a₂ a₃ => by
  intro X one h1 h2 ε0 blind right terms
  subst one
  exact (hides T N J m loads E F c 1 A qH q qF M m' most u).trans ((add_le_add_left (w T N _ loads E F c shown X qH q M m' ε e e' a₀ a₁ a₂ a₃
    h1 h2 most ε0 blind right nofun (discreet A) (costs T N J m loads E F c 1 A qH q qF M m' most u) terms) _).trans_eq (add_comm ..))
attribute [local irreducible] unkeyed Made.unmade RoundsBack.limit RoundsBack.Terms in
theorem made_of (makes : Made.Makes) (costs : Made.Costs) {x y} (w : WayBackWith x y) : MadeWith x y :=
  fun T N J loads E F c n K₀ _ _ κ A qH q qF qK M m' most few u ε e e' a₀ a₁ a₂ a₃ => by
  intro Y X one h1 h2 ε0 blind right terms
  have a := makes T N J loads E F c n K₀ κ A qH q qF qK M m' most few u
  have b := w T N J _ loads E F c n Y qH q qF M m' most (costs T N J loads E F c n K₀ κ A qH q qF qK M m' most few u)
    ε e e' a₀ a₁ a₂ a₃ one h1 h2 ε0 blind right terms
  exact (a.trans (add_le_add_left b _)).trans_eq (by ring)
end Graupel.Adaptive.Keygen.KeyedBack
