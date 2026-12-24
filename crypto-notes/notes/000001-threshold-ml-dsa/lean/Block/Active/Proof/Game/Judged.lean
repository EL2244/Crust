import Block.Active.Proof.Game.Plan
import MoulinUnaided.Proof.OneKey.Made
/-! # The exchange moves into the adversary, which names the sides to cut -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
set_option linter.unusedSectionVars false
variable [p : Params]
open MoulinUnaided.Crossed (Side)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32)

abbrev Dealt (T : Tools (Z.setup C R)) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Origins κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) (Octets 32) × (Side (plan T) → Option (MoulinUnaided.Crossed.Held κ σ))
def dealer (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) : (y : MoulinUnaided.Crossed.Asks (plan T) κ σ X) → Dealt T κ σ X →
    Prog (Ora (Z.setup C R) ⊕ Side (plan T)) (Two (Ora.Ans _) fun _ => Unit) (y.Ans (plan T) κ σ X (Octets 32) × Dealt T κ σ X)
  | .inl y, U => (fun r => (r.1, r.2, U.2)) <$> MoulinUnaided.KeyChain.publicSide F₀ w y U.1
  | .inr (s, a, u, c), U => if MoulinUnaided.Crossed.Free party U.2 s a u then let p := MoulinUnaided.Crossed.held s a u (w.2 a).1 c
      (·, U.1, update U.2 s p) <$> if ∃ q ∈ U.2 s.peer, q.both ≠ p.both then .ask (.inr s) .ret else pure () else pure ((), U)
def declaring (A : Player Q T L n κ σ X α) : Beside (heard Q T L n) T.suite (fun _ : Side (plan T) => Unit) α := fun x =>
  sample drawAll >>= fun w => Prod.fst <$> (upward A x).serve (within (dealer party F₀ w)) (fun _ => none, fun _ => none)
def doubled (s : Side (plan T)) (_ : Unit) :
    Prog (Ora (Z.setup C R) ⊕ Apart.Cut (τ := τ) T.suite) (Two (Ora.Ans _) fun _ => Unit) (Unit × Unit) :=
  .ask (.inl (.inr (.inl (.inl (early s))))) fun _ => .ask (.inr (later s)) fun r => .ret (r, ())
def sides : (y : (Ora (Z.setup C R) ⊕ Side (plan T)) ⊕ Point (τ := τ) T.suite) →
    MoulinUnaided.Crossed.Cutter (plan T) Oracle Oracle.Answer Stream (Two (Two (Ora.Ans _) fun _ => Unit) (fun _ => T.suite.Stream) y)
  | .inl (.inl (.inl z)) => .ask (.inl z) .ret
  | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
  | .inl (.inl (.inr (.inl (.inr _)))) => pure False
  | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (.inr (i = some x.handle.2.2, .inl x))) fun r => .ret r.1
  | .inl (.inr s) => .ask (.inr (.inl s)) .ret
  | .inr (i, h, x) => .ask (.inr (.inr (second T i h, .inr x))) fun r => .ret r.2
theorem public_via' {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (w y U) :
    (MoulinUnaided.KeyChain.publicSide (R := R) F₀ w y U).via h = MoulinUnaided.KeyChain.publicSide F₀ w y U := by
  rcases y with _ | _ | ⟨j, c, x⟩
  any_goals rfl
  simp only [MoulinUnaided.KeyChain.publicSide, byOrigin, Suite.lookup]
  cases Channels.slotOf (fun s => (w.2 s).1) j c none; · rfl
  simp only [Option.elim]; split <;> rfl
theorem judged_same (win) (A : Player Q T L n κ σ X α) : (MoulinUnaided.Crossed.judged party F₀ (game win A)).Same
    ((readGame (board Q T L n) C (logged win) (declaring party F₀ A)).via sides) := by
  refine .trans (.of_eq ?_) ((read_draw (board Q T L n) C (logged win) drawAll fun w x => Prod.fst <$>
    (upward A x).serve (within (dealer party F₀ w)) (fun _ => none, fun _ => none)).via sides)
  rw [via_bind, via_sample]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [← read_serve (τ := τ), via_map, via_serve, game, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map,
    show ((fun _ => none, fun _ => none) : _ × _) = Prod.swap ((fun _ => none, fun _ => none) : Dealt T κ σ X) from rfl,
    ← serve_abs Prod.swap (h := fun x s => (beneath (dealer party F₀ w) x s).via sides), Functor.map_map]
  rintro (((z | (_ | _) | ⟨i, x⟩) | y | ⟨s, a, u, c⟩) | ⟨i, h, x⟩) ⟨U, V⟩
  iterate 4 rfl
  · simp only [beneath, dealer, via_map, public_via', Functor.map_map]
    simp only [Prog.serve, MoulinUnaided.Crossed.judge, MoulinUnaided.KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, Prod.swap]
  · simp only [beneath, dealer, Prog.serve, MoulinUnaided.Crossed.judge, Prod.swap]
    split_ifs
    iterate 2
      simp only [Prog.serve, MoulinUnaided.KeyChain.siding, MoulinUnaided.KeyChain.publicSide, Prog.pure_eq, Prog.bind_ret_left, *, if_true, if_false]
      simp only [Prog.map_eq, Prog.via, Prog.bind, Prog.serve, sides, MoulinUnaided.KeyChain.siding]
      congr!
    rfl
  · rfl
theorem alone_eq (A : Player Q T L n κ σ X (Forgery τ)) :
    alone party F₀ A = fun x => Prod.fst <$> (declaring party F₀ A x).serve (within (τ := τ) doubled) () := by
  funext x
  rw [alone, declaring, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  dsimp only
  rw [serve_map, serve_serve_pair, upward, serve_via, Functor.map_map, Functor.map_map,
    ← serve_abs (·, ()) (h := passing party F₀ w), Functor.map_map]
  rintro (x | y | ⟨s, a, u, c⟩) U
  · rcases x with _ | _ | _ | _ <;> rfl
  · simp only [Prog.serve, passing, within, dealer, via_map, public_via', serve_map, MoulinUnaided.KeyChain.public_serve, Functor.map_map]
    simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
  · simp only [passing, within, dealer, Prog.serve]
    split_ifs <;> rfl
end MoulinBlock.Active
