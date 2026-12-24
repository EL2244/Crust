import Graupel.Moves.Proof.MirrorAll
import Graupel.Moves.Quantum.Proof.SteadyCache
/-! # The simulation at fixed tables after the change, with looks at the PRF -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof Aid
open Graupel.Falls.Mirror (val_le_spoiled)
open Graupel.Reshare.Moves.Steady (Cache cached gather)
variable {E : Evaluator} {L : Line} {kem : Kem}

theorem stepped : Stepped fun _ _ _ _ => True := fun E L kem G Γ s t i run x z S _ =>
  (Classical.em _).elim (thinned_of sign_steps batch_steps E L kem G Γ s t i run x z S) fun a =>
    (Classical.em _).elim (leaned E L kem G Γ s t i run x z S) fun b => plained E L kem G Γ s t i run x z S ⟨a, b⟩
/-- The move is a look at the PRF, or it is none. -/
theorem look_cases {F : Prims E L kem.CT} (x : Move (scheme F)) : (∃ z, x = .oracle (.inr z)) ∨ ∀ z, x ≠ .oracle (.inr z) :=
  (Classical.em _).imp_right not_exists.1
namespace World
variable (G : World E L kem)
/-- One move on the left. A look keeps the state. -/
def looking : (x : Move (scheme G.F)) → Left G.F → PMF (x.Reply × Left G.F)
  | .oracle (.inr z), s => .pure (G.D.known s.v z.1 z.2, s)
  | x, s => left G.F G.D.spot G.D.oracles x s
/-- The state on the right after the values of a corruption are kept. -/
def collect : Move (scheme G.F) → G.Right → Cache → G.Right × Cache
  | .corrupt _, t, c => let r := go G.reply (gather t.h.vault c) (t.m, t.b); (⟨t.h, r.2.1, r.2.2⟩, r.1)
  | _, t, c => (t, c)
/-- One move on the right. -/
def keeping : (x : Move (scheme G.F)) → G.Right × Cache → PMF (x.Reply × G.Right × Cache)
  | .oracle (.inr z), t => let r := go G.reply (t.1.h.vault.peek (cached t.2) z.1 z.2) (t.1.m, t.1.b); .pure (r.1, ⟨t.1.h, r.2.1, r.2.2⟩, t.2)
  | x, t => (G.right x t.1).map fun r => (r.1, G.collect x r.2 t.2)
theorem looking_of {x} (n : ∀ z, x ≠ .oracle (.inr z)) (s) : G.looking x s = left G.F G.D.spot G.D.oracles x s := by
  rcases x with (_ | _) | _ | _ | _ <;> first | rfl | exact (n _ rfl).elim
theorem keeping_of {x} (n : ∀ z, x ≠ .oracle (.inr z)) (t) : G.keeping x t = (G.right x t.1).map fun r => (r.1, G.collect x r.2 t.2) := by
  rcases x with (_ | _) | _ | _ | _ <;> first | rfl | exact (n _ rfl).elim
theorem steady (size : Sized L) {s t} (begun : G.Begun s t) (p) :
    val G.looking G.leftEnd p s ≤ val G.keeping (fun f t => G.rightEnd f t.1) p (t, fun _ _ => none) := by
  obtain ⟨Inv, first, sane, keep⟩ := Sound.guarded E L kem G.F G.D.spot G.D.oracles size
  refine val_le_spoiled (fun s t => ¬ Spoiled s → ∃ Γ, Inv Γ s ∧ G.Rel Γ s t.1 ∧ Joined (s.v, s.l) ∧ Cached G.D s.v t.2 ∧ Full s.v t.2) Spoiled
    (fun x s b => ?_) World.spoiled_lost (fun f s t r => ?_) (fun x s t φ φ' r good dead next => ?_) p s _ fun good =>
      ⟨_, first s begun.first, begun.rel (not_not.1 good).2, fun _ m => ?_, nofun, fun _ _ _ _ m => ?_⟩
  · obtain ⟨z, rfl⟩ | n := look_cases x
    · intro r m; cases (PMF.mem_support_pure_iff ..).1 m; exact b
    · exact G.looking_of n s ▸ spoiled_stays x s b
  · by_cases b : Spoiled s
    · exact (World.spoiled_lost f s b).trans_le zero_le
    · obtain ⟨Γ, inv, r, -⟩ := r b; exact r.last (sane Γ s inv (not_not.1 b).1) f
  · obtain ⟨t, c⟩ := t
    obtain ⟨Γ, inv, r, joined, kept, full⟩ := r good
    have calm := (not_not.1 good).1; have now := sane Γ s inv calm
    obtain ⟨z, rfl⟩ | n := look_cases x
    · obtain ⟨b, e, r'⟩ := r.look tools now calm kept full z.1 z.2
      simp only [looking, keeping, avg_pure, e]
      exact next _ _ _ fun _ => ⟨Γ, inv, r', joined, kept, full⟩
    rw [G.looking_of n, G.keeping_of n, avg_map]
    refine r.moves tools size stepped now calm x (fun y u c => ⟨sane _ _ (keep Γ s x inv y u).1 c, (keep Γ s x inv y u).2 c⟩) φ _
      (fun y u t' r' => next _ _ _ fun b => ⟨_, (keep Γ s x inv y u).1, ?_⟩) fun y => dead y.1 y.2
    obtain ⟨later, joined', same⟩ := left_later u
    have calm' := (not_not.1 b).1; have after := sane _ _ (keep Γ s x inv y u).1 calm'
    by_cases w : ∃ i, x = .corrupt i
    · obtain ⟨i, rfl⟩ := w
      obtain ⟨c', b', e, r'', kept', full'⟩ := (r' b).gather tools after calm' (joined' joined) (kept.later later)
      simp only [collect, e]
      exact ⟨r'', joined' joined, kept', full'⟩
    · have e : G.collect x t' c = (t', c) := by cases x <;> first | rfl | exact (w ⟨_, rfl⟩).elim
      rw [e]
      exact ⟨r' b, joined' joined, kept.later later, full.later later fun j m =>
        (now.fallen j).2 (same (not_exists.1 w) j ((after.fallen j).1 m))⟩
  · rcases begun.first.ledger _ m with ⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩
  · obtain ⟨_, _, ⟨⟩⟩ := begun.first.asked _ m
end World
end Graupel.Reshare.Moves.Mirror
