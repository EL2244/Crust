import Graupel.Proof.Resharing.SigFrame
import Graupel.Proof.Resharing.SigLogic
import Graupel.Proof.Top.MirBatchCommit
open Common.Hop
/-! # Graupel across resharing: step B4 for one attempt -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open Graupel.Mirror hiding Ground seat Frame Takes task_of_seat Low Floor
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
namespace Ground
variable {G : Ground F T N C} {w : Under E T N C} {l : Seen E} {i : Party} {t : Task} {n : ℕ} {a : Attempt} {rid : Digest}
set_option maxRecDepth 8000 in
theorem sim_commit {b st B} (hi : G.Hides i) (start : G.Started l w i t n) (run : w.mem.run n = .fixed i B) (bat : G.Batched l t rid B)
    (has : t.Has a) (block : B.blocks (.ofNat 8 (a / 7)) = some b) (room : n + t.extra < 2 ^ 64) (new : Unspent w n a) :
    G.Sim (G.secrets i) (commitW (G.secrets i) t.signers st rid a b) (wide (.b4 n a)) l w fun c l' c' u =>
      l' = l ∧ c' = some c.2 ∧ c.1.block = b ∧ G.Waits u i t n a c.1 c.2.1 ∧ Mirror.Moved w u n a ∧ u.inputs = .w B a :: w.inputs :=
  fun X Y d e => by
  have le := has_le has
  obtain ⟨hd, hh⟩ := handle_some (some (position a)) (r := n + a / 7) (by omega)
  have task := bat.task
  have asked : a ∈ B.asked := by obtain ⟨⟨L, coin, rfl⟩, -⟩ := bat; exact mem_filter.2 ⟨mem_univ _, has⟩
  obtain rfl := bat.2.1
  refine le_of_le_of_eq ?_ ((val_wide ..).trans (Low.val_b4 (G := G.low) (a := G.attempt i t n a b) run new.1 asked block
    (by rw [start.1]; rfl) hh (new.2.2 _ hh) (new.2.1 _) _)).symm
  rw [nonce_law n a i st ⟨B.rid (links F T N C), a, 0⟩ ⟨B.rid (links F T N C), a, 0⟩, Hyb.avg_bind']
  refine (val_coins (p := G.secrets i) hi.own ..).trans_le (avg_le_avg fun u _ => ?_)
  rw [Hyb.avg_map]
  refine (val_coins (p := G.secrets i) hi.own ..).trans_le (avg_le_avg fun u' _ => ?_)
  refine (gives_pad hi ⟨start.2.1, start.2.2.1⟩ .w _ (.w B a) task rfl _ _ _).trans_le ?_
  refine (val_coins (p := G.secrets i) hi.own ..).trans_le (avg_le_avg fun seed _ => ?_)
  refine (gives_oracle _ _ _ _).trans_le ?_
  have y : G.low.dither (G.attempt i t n a b) (G.task t) (Fin.append (fun k => Noise.wide.value (u k)) fun k => Noise.narrow.value (u' k)) =
      _ := nonce_eq _ u u'
  refine (val_pure ..).trans_le (e _ _ _ _ ⟨rfl, ?_, rfl, ⟨by simp only [Wide.Memory.put, update_self]; rfl,
    ⟨⟨_, setAt_same .., by rw [y]; rfl⟩, fun c ne _ => ?_⟩, has, hd, hh, setAt_same ..⟩,
    ⟨⟨rfl, rfl, fun k ne => ⟨rfl, rfl, by simp only [Wide.Memory.put, update_of_ne ne], fun _ _ => setAt_ne _ (by simp [ne]) _⟩, rfl,
      fun U hU k far => setAt_ne _ ?_ _⟩, rfl, rfl, rfl, fun a' ne => ⟨⟨by simp only [Wide.Memory.put, update_self, update_of_ne ne],
      fun _ => setAt_ne _ (by simp [ne]) _⟩, fun x m => setAt_ne _ (handle_ne m hh ne) _⟩⟩, rfl⟩)
  · rw [task, y, add_assoc]; rfl
  · exact (setAt_ne _ (by simpa using ne _) _).trans (new.2.1 c)
  · rintro rfl
    rw [run] at hU; obtain rfl : B.task = U := Option.some.inj hU
    have : (B.task.nb : ℕ) = t.extra := by rw [task]; rfl
    have := (handle_snd hh).2; omega
end Ground
end Graupel.Reshare.Mirror
