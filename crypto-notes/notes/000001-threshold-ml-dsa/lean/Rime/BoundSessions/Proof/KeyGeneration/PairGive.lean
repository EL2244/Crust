import Rime.BoundSessions.Proof.KeyGeneration.CountBox
import Rime.BoundSessions.Proof.KeyGeneration.NameMove
import Rime.Proof.KeyGeneration.PairGive
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Fit Hop atop box_atop calls keyed_atop serve_still serve_via via_call work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.NP
export Rime.Keygen.NP (Move calls_move card_bytes initial on_move serve_unit weigh_move)
end Rime.BoundSessions.Keygen.NP
namespace Rime.BoundSessions.Keygen.NP.Give
export Rime.Keygen.NP.Give (KC Y may)
end Rime.BoundSessions.Keygen.NP.Give
noncomputable section
namespace Rime.BoundSessions.Keygen.NP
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
    obtain ⟨y, f, hy, e⟩ := ask_one (C' := C') (ld := ld) (s := s) lo hi z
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
  simpa using calls_via (k := 1) (answer_calls fit lv x s) fun z => calls_move c m z
end
namespace Give
abbrev Wide (T : Signer G) : (Ora T ⊕ Cell G) ⊕ KC G → Type := Two (Below T) (Keyed.Cell.Ans Y)
def κ : Move (Below T) (Two (Keyed.Call.Reply (N := Dig) Y (may G)) (Below T))
  | .inl (.h (.pairKey p)) => ⟨.inl (.ask p ()), id⟩
  | .inr (.pairKey a j) => ⟨.inl (.eval (a, j) () trivial), id⟩
  | z => ⟨.inr z, id⟩
def six : Move (Below T) (Wide T)
  | .inl (.h (.pairKey p)) => ⟨.inr (.base p ()), id⟩
  | .inr (.give a j) => ⟨.inr (.name (a, j)), id⟩
  | z => ⟨.inl z, id⟩
def seven : Move (Below T) (Wide T)
  | .inl (.h (.pairKey p)) => ⟨.inr (.base p ()), id⟩
  | .inr (.pairKey a j) => ⟨.inr (.own (a, j) ()), id⟩
  | z => ⟨.inl z, id⟩
def back : (Ora T ⊕ Cell G) ⊕ KC G → Ora T ⊕ Cell G
  | .inl z => z | .inr (.base p _) => .inl (.h (.pairKey p)) | .inr (.name x) => .inr (.give x.1 x.2)
  | .inr (.own x _) => .inr (.pairKey x.1 x.2)
def layer (C' : PieceSet G) (ld : Party G) (c : Win) := atop (laws Ora.law Cell.law) (unif _) (initial T)
  (fun x s => (answer C' ld 7 x s).via κ.route) fun a s => (ending T c a s).via κ.route
theorem early (tl : Tools) (c : Win) (B : Caller T) :
    (Keyed.early (may G) fun _ => unif Key).chance ((layer C' ld c).run B) = (boxed C' ld 6 T c).chance B := by
  rw [boxed_eq, ← on_move tl (ν' := laws (laws Ora.law Cell.law) (Keyed.Cell.law fun _ => unif Key)) six back
    (by rintro ((x | _ | _ | _) | x) <;> first | rfl | (cases x <;> rfl))
    (by rintro ((x | _ | _ | _) | x) <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _))]
  refine box_atop (fun _ _ => True) _ _ (fun _ => trivial) (fun x s t _ => ⟨?_, leaves_true _⟩) (fun a s t _ => ⟨?_, leaves_true _⟩) B
  · rw [serve_via, serve_unit]
    refine high_via (by decide) (by decide) (by decide) (by decide) ?_ ?_ (fun a j => ?_) x ?_ ?_
    · rintro (x | _ | _ | _) <;> first | rfl | (cases x <;> rfl)
    · intro x k; cases x <;> first | rfl | exact k.elim
    · exact eqv_bind (eqv_got _) fun _ => rfl
    · rintro a j V y rfl
      simp only [act, Nat.reduceLeDiff, if_true]
      refine eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_starOf ..) fun _ => eqv_bind (eqv_bind (eqv_got _) fun _ => rfl) fun _ =>
        eqv_bind (eqv_must _) fun _ => eqv_bind rfl fun _ => rfl
    · rintro a j V rfl
      simp only [act, Nat.reduceLeDiff, if_true]
      exact eqv_bind (eqv_must _) fun _ => eqv_bind (eqv_got _) fun _ => rfl
  · rw [serve_via, serve_unit]; exact ending_via (fun _ => by rfl) ..
theorem late (tl : Tools) (c : Win) (B : Caller T) :
    (Keyed.late (may G) fun _ => unif Key).chance ((layer C' ld c).run B) = (boxed C' ld 7 T c).chance B := by
  rw [boxed_eq, ← on_move tl (ν' := laws (laws Ora.law Cell.law) (Keyed.Cell.law fun _ => unif Key)) seven back
    (by rintro ((x | _ | _ | _) | x) <;> first | rfl | (cases x <;> rfl))
    (by rintro ((x | _ | _ | _) | x) <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _))]
  refine box_atop (fun _ t => t = []) _ _ (fun _ => rfl) ?_ ?_ B <;> rintro x s _ rfl <;>
    rw [serve_via, serve_still (e := seven.route) (by rintro ((x | _ | _ | _) | x) <;> first | rfl | (cases x <;> rfl))]
  · exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => rfl⟩
  · exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
end Give
theorem gives (tl : Tools) {c : Win} {B : Caller T} {v : Gains} {M : ℕ} (fit : Fit T C' ld w) (hv : v.Bounds Op.isOra B)
    (hM : Sends Op.isOra B M) :
    Hop v (calls G w M) ((boxed C' ld 6 T c).chance B) ((boxed C' ld 7 T c).chance B) (G.n ^ 2) (G.n ^ 2) 512 := by
  have : Nonempty (Give.layer (T := T) C' ld c).σ := ⟨initial T 0⟩
  have := keyed_atop tl (fun _ => unif Key) (G.n ^ 2) (fun _ => (Finset.card_le_univ _).trans (by simp [sq])) (Give.layer C' ld c)
    (atop_profile (lv := 7) (by decide) (by decide) (fun _ => Give.κ) (fun _ _ => rfl)
      (by rintro s (x | _ | _ | _) y e <;> first | (cases e; done) | (cases x <;> cases e <;> rfl))
      fun _ _ _ => ⟨fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩)
    (atop_steps (answer_move fit _ _) fun a s => ending_calls c (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) a _) hv hM
  rw [Give.early tl, Give.late tl, card_bytes] at this
  simpa [Hop, calls, sq] using this
end Rime.BoundSessions.Keygen.NP
