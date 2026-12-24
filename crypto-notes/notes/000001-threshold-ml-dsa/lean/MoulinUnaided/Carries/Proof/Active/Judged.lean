import MoulinUnaided.Carries.Statement.Active
import MoulinUnaided.Proof.Active.Judged
/-! # The exchange moves into the adversary, which names the sides to cut -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Stream)
open EngineWire (Limits Read)
open IdealSigner (Oracle)
open Crossed (Side)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32)

def declaringC (A : PlayerC Q T L n κ σ X α) : Beside (heardC Q T L n) T.suite (fun _ : Side (plan T) => Unit) α := fun x =>
  sample drawAll >>= fun w => Prod.fst <$> (upwardC A x).serve (within (dealer party F₀ w)) (fun _ => none, fun _ => none)
theorem judged_sameC (win) (A : PlayerC Q T L n κ σ X α) : (Crossed.judged party F₀ (gameC win A)).Same
    ((readGame (boardC Q T L n) C (loggedC win) (declaringC party F₀ A)).via sides) := by
  refine .trans (.of_eq ?_) ((read_draw (boardC Q T L n) C (loggedC win) drawAll fun w x => Prod.fst <$>
    (upwardC A x).serve (within (dealer party F₀ w)) (fun _ => none, fun _ => none)).via sides)
  rw [via_bind, via_sample]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [← read_serve (τ := τ), via_map, via_serve, gameC, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map,
    show ((fun _ => none, fun _ => none) : _ × _) = Prod.swap ((fun _ => none, fun _ => none) : Dealt T κ σ X) from rfl,
    ← serve_abs Prod.swap (h := fun x s => (beneath (dealer party F₀ w) x s).via sides), Functor.map_map]
  rintro (((z | (_ | _) | ⟨i, x⟩) | y | ⟨s, a, u, c⟩) | ⟨i, h, x⟩) ⟨U, V⟩
  iterate 4 rfl
  · simp only [beneath, dealer, via_map, public_via', Functor.map_map]
    simp only [Prog.serve, Crossed.judge, KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, Prod.swap]
  · simp only [beneath, dealer, Prog.serve, Crossed.judge, Prod.swap]
    split_ifs
    iterate 2
      simp only [Prog.serve, KeyChain.siding, KeyChain.publicSide, Prog.pure_eq, Prog.bind_ret_left, *, if_true, if_false]
      simp only [Prog.map_eq, Prog.via, Prog.bind, Prog.serve, sides, KeyChain.siding]
      congr!
    rfl
  · rfl
theorem alone_eqC (A : PlayerC Q T L n κ σ X (Forgery τ)) :
    aloneC party F₀ A = fun x => Prod.fst <$> (declaringC party F₀ A x).serve (within (τ := τ) doubled) () := by
  funext x
  rw [aloneC, declaringC, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  dsimp only
  rw [serve_map, serve_serve_pair, upwardC, serve_via, Functor.map_map, Functor.map_map,
    ← serve_abs (·, ()) (h := passingC party F₀ w), Functor.map_map]
  rintro (x | y | ⟨s, a, u, c⟩) U
  · rcases x with _ | _ | _ | _ <;> rfl
  · simp only [Prog.serve, passingC, within, dealer, via_map, public_via', serve_map, KeyChain.public_serve, Functor.map_map]
    simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
  · simp only [passingC, within, dealer, Prog.serve]
    split_ifs <;> rfl
end MoulinUnaided.Active
