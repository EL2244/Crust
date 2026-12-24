import Graupel.Keygen.Joins.Proof.Many.JoinPlan
import Graupel.Keygen.Links.Proof.JoinKem
/-! # Keys from the KEM: the exchange moves into the adversary, which names the sides to cut -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Join
open Classical Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Links.Join
open MoulinUnaided.EngineWire (Limits)
open Crossed (Side)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type}
  {F : After J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key)
  (A : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key))
theorem alone_eq : alone party G A = fun y => sample drawAll >>= fun w => Prod.fst <$>
    (kept A y).serve (within (dealer (π := J.plan) party (OnKem.half party G) w)) (fun _ => none, fun _ => none) := by
  funext y
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [via_map, via_serve, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map]
  congr 2; funext x ⟨U, V⟩
  rcases x with x | y | ⟨s, a, u, c⟩
  · rfl
  · simp only [within, dealer, via_map, public_via]
    simp only [Prog.serve, Prog.via, Crossed.judge, KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind]
  · simp only [within, dealer, Prog.serve, Crossed.judge]
    split_ifs
    iterate 2
      simp only [Prog.serve, Prog.via, KeyChain.siding, KeyChain.publicSide, Prog.pure_eq, Prog.bind, *, if_true, if_false]
      rfl
    rfl
attribute [local irreducible] Cut.opened in
theorem judged_same : (Crossed.judged party (OnKem.half party G) (reading L n A)).Same (sided L n (alone party G A)) := by
  rw [alone_eq]
  refine .trans (.of_eq ?_) ((opened_draw _ _ _ _ drawAll fun w y => Prod.fst <$>
    (kept A y).serve (within (dealer (π := J.plan) party (OnKem.half party G) w)) (fun _ => none, fun _ => none)).via _)
  rw [via_bind, via_sample]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [← opened_serve, via_map, via_serve, reading, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map]
  congr 2; funext x ⟨U, V⟩
  rcases x with (z | y | y) | (y | ⟨s, a, u, c⟩) | y
  iterate 3 rfl
  · simp only [beneath, dealer, via_map, public_via]
    simp only [Prog.serve, Crossed.judge, KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind]
  · simp only [beneath, dealer, Prog.serve, Crossed.judge]
    split_ifs
    iterate 2
      simp only [Prog.serve, KeyChain.siding, KeyChain.publicSide, Prog.pure_eq, Prog.bind, *, if_true, if_false]
      rfl
    rfl
  · rfl
end Graupel.Keygen.Links.Joins.Join
