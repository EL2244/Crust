import Rime.Estimates.Repair.Proof.KeyGeneration.NameCount
import Rime.Estimates.Repair.Proof.KeyGeneration.NameHigh
import Rime.Estimates.Repair.Proof.KeyGeneration.NameMove
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {Q' : Type} {R' : Q' → Type} {C' : PieceSet G} {ld : Party G} {lv w : ℕ}
section
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o' : Q' → Bool}
  {h : (x : Op T) → Box' T → Prog (Q' ⊕ Z) (Two R' V) (x.Reply × Box' T)}
  {l : Option Dealt.Output → Box' T → Prog (Q' ⊕ Z) (Two R' V) Bool}
theorem atop_profile (lo : 5 ≤ lv) (hi : lv ≤ 7) (κ : Box' T → Move (Below T) (Two R' V))
    (hp : ∀ z s, h (.pub z) s = (answer C' ld lv (.pub z) s).via (κ s).route) (hb : ∀ s z x, (κ s (.inl z)).1 = .inl x → o' x)
    (hc : ∀ s k, s.toss.map (·.1) = some k → (∀ p x, (κ s (.inr (.coinDig p))).1 = .inl x → o' x) ∧
      ∀ V c x, (κ s (.inr (.rho V c))).1 = .inl x → o' x) :
    (atop ν (unif _) (initial T) h l).Profile Op.isOra o' fun k => max k 1 := by
  intro x (s : Box' T) ox
  cases x with
  | pub z =>
    obtain ⟨y, f, hy, e⟩ := ask_one (ld := ld) (s := s) lo hi z
    refine ⟨f <$> (κ s).route y, ?_, fun k => weigh_map _ (weigh_move _ _ ?_ k)⟩
    · refine (hp z s).trans ?_; rw [answer_pub, e _ lo hi, Hop.via_map, Hop.via_map, via_call]; rfl
    · rcases hy with rfl | ⟨k, t, ⟨p, -, rfl⟩ | ⟨V, c, -, -, rfl⟩⟩
      exacts [hb s z, (hc s k t).1 p, (hc s k t).2 _ _]
  | _ => exact nomatch ox
theorem atop_steps {c : Q' ⊕ Z → Bool} (hh : ∀ x s, Law.Calls c (h x s) w) (hl : ∀ a s, Law.Calls c (l a s) w) :
    (atop ν (unif _) (initial T) h l).Steps Op.isOra c (fun _ => True) w :=
  ⟨fun _ _ _ => trivial, fun x s _ _ => spends_of (P := fun _ => True) (hh x s) (leaves_true _), fun a s _ => hl a s⟩
theorem answer_move (fit : Fit T C' ld w) (c : Q' ⊕ Z → Bool) (m : Move (Below T) (Two R' V)) (x : Op T) (s : Box' T) :
    Law.Calls c ((answer C' ld lv x s).via m.route) (work G w) := by
  simpa using calls_via (k := 1) (answer_calls₀ fit lv x s) fun z => calls_move c m z
end
theorem six_seven (c : Win) : boxed C' ld 6 T c = boxed C' ld 7 T c := by
  rw [boxed_eq, boxed_eq]; congr 1
  funext x s
  have e := high_via (r := call) (r' := call) (C' := C') (ld := ld) (s := s) (lv := 6) (lv' := 7) (by decide) (by decide) (by decide)
    (by decide) (fun _ => rfl) (fun _ _ => rfl) x fun a j V y e => by
      subst e; simp only [act, Nat.reduceLeDiff, if_true]
      exact eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_bind (eqv_got _) fun _ => rfl) fun _ =>
        eqv_bind (eqv_must _) fun _ => eqv_bind rfl fun _ => rfl
  rwa [via_self, via_self] at e
end Rime.Estimates.Repair.Still.Keygen.NP
