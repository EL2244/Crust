import MoulinMajority.Counted.Proof.Combined.LawUp
import MoulinMajority.Counted.Proof.Coordinator.LastTwin
import MoulinMajority.Counted.Proof.Coordinator.LawChain
import MoulinMajority.Counted.Proof.Coordinator.LawInv
import MoulinMajority.Counted.Proof.Coordinator.LawProbe
import MoulinMajority.Proof.Combined.All
open Common Moulin.Counted MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Cheaters.Probe MoulinMajority.Counted.Forgery MoulinMajority.Counted.Programs MoulinMajority.ManyKeys MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.Counted.Combined.Chain
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Combined.Up MoulinMajority.Counted.Cheaters.Probe
open Quantum (Same)
open Common (Layer Nothing Sends)
open Moulin.Proof.Box (X)
open MoulinMajority.OnBytes (End front lost probedOf)
open MoulinMajority.Counted.Programs.Flat (comp_run step_comp pieces_limit marked_limit sim_ora one_ora)
open MoulinMajority.Counted.Cheaters (probeL moves lost' lost_eq Inv)
open MoulinMajority.Counted.Cheaters.Up (Reads)
open MoulinMajority.Counted.Cheaters.Chain (lost_true)
variable {G : Setup} {α I' Q' α' : Type} {R' : Q' → Type} {k : Kit G} {n M : ℕ}
attribute [local irreducible] Common.Sends

theorem kem_chain (ok : k.Ok) (last : α → State G → X Bool) {B : ByteAdversary G α} (h : Common.Sends ByteMove.isOra B M) (i) :
    _root_.Quantum.Same ((toMany k).run ((safe k false).run ((Probe.steps last).run ((probeL k α).run B))) i) ((probedChain k M last).run B i) := by
  rw [show (Probe.steps last).run ((probeL k α).run B) = _ from comp_run _ _ _]
  have top := step_comp (L := vault false (Party G → Bytes) (α × Bool)) (limit_same (L := probeL k α) (d := noReal) h) fun _ => Moulin.Counted.Same.refl _
  have low : Common.Sends Byte.Low.isOra ((vault false (Party G → Bytes) (α × Bool)).run ((probeL k α).run B)) (2 ^ 29 * (2 * M + 2 + 2)) :=
    neat_sends ok h
  have sec := sends_more (n' := 2 ^ 30 * (2 * M + 2 + 2)) (sends_by (Byte.core_profile fun (o : α × Bool) s => (o.2 || ·) <$> last o.1 s)
    (Linking.Count.core_steps_msgs _) low) (by omega)
  have a := step_comp (L₁ := coreL (2 * M + 2) fun (o : α × Bool) s => (o.2 || ·) <$> last o.1 s) top
    (pieces_limit (L := core _) Laws.pieces_ora (low_isOra (G := G) ▸ low))
  have b := step_comp (L₁ := safeL k (2 * M + 2)) a (marked_limit (L := safe k false) (cut := funWay) Laws.pieces_fun (Laws.safe_light k) Laws.cut_fun sec)
  exact step_comp (L₁ := manyL k (2 * M + 2)) b (limit_same (sends_safe sec)) i
section
variable {last : α → State G → X Bool} (s : (probedChain k M last).σ) (F : (u : (probedChain k M last).Z) → (probedChain k M last).V u)
theorem kem_ora (y) : Yields (probedChain k M last) s Never F (.ora y) (Laws.oraVal (fun u => F (.inl (.inl (.inr u)))) y) :=
  .comp (.comp (.comp (.comp (top_ora (k := k) (α := α × Bool) (M := M) (Laws.core_ora y)))))
theorem kem_fn (f) : Yields (probedChain k M last) s Never F (.fn f)
    (callVal (fun rid ω => Laws.oraVal (fun u => F (.inl (.inl (.inr u)))) (.tie rid ω)) f (Laws.funVal (fun u => F (.inl (.inr u))) f)) :=
  .comp (.comp (.comp (.comp (top_fn (k := k) (α := α × Bool) (M := M) (fun _ _ => Laws.core_ora _) (Laws.core_ask (Laws.safe_ask f))))))
end
theorem kem_twin (last : α → State G → X Bool) : ∀ z s, Programs.Twin ((Forgery.Call.read z).serve (probedChain k M last).host s)
    ((Forgery.flat (probedChain k M last) (clip k) fun _ => kemAns).host z s) := by
  refine Laws.flat_twin (fun y s => .inr fun F => ⟨_, Returns.bind (kem_ora s F (.h y)) .ret, .own .ret⟩) fun s F => Laws.answers_gives
    (fun z => F (.inl (.inl (.inr z)))) (Laws.funVal fun z => F (.inl (.inr z))) (fun rho => ⟨_, kem_ora s F (.a rho), .own .ret⟩)
    (kem_fn s F) (fun _ => .own .ret) (fun w y p h => ?_) (fun _ => .own .ret) fun key w y p h => ?_
  all_goals exact Returns.of_eq (Laws.part_streamAt (fun z => F (.inl (.inr z))) _ p h).symm (.own .ret)
theorem kem_whole (last : α → State G → X Bool) : Whole (probedChain k M last) fun _ => kemAns := fun _ _ =>
  answers_whole (fun _ => ⟨_, .own .ret⟩) (fun _ _ _ => ⟨_, .own .ret⟩) fun _ => ⟨_, .own .ret⟩
variable (z : ℕ → Search G) (ok : k.Ok) {A : Adversary G} (h : Common.Sends Call.isOra A M)
include ok h
theorem front_sends : Common.Sends ByteMove.isOra (OnBytes.front k n (combined z A)) (moves M) := (claims.2.2 G k n M 0 _ ok (sends h)).1
theorem kem_same (level : ℕ) (i) (hi : ∀ j, (i j).length ≤ 4096) :
    _root_.Quantum.Same ((toMany k).run ((safe k false).run ((probed k level).run (OnBytes.front k n (combined z A)))) i)
      ((kemTop z k n M (lost' level)).run A i) := by
  have a := Same.layer (toMany k) (fun _ => Moulin.Counted.Same.refl _) (fun _ _ => Moulin.Counted.Same.refl _) (fun _ _ => Moulin.Counted.Same.refl _)
    (probe_same (k := k) (lost_true level) (OnBytes.front k n (combined z A))) i
  rw [swap_eq (I := fun o => Cheaters.Inv o.2.2) (Cheaters.lost_eq level) fun pk => by
    rw [neat_run]
    refine Mask.leaves_bind (Kept.tied_run (k := k) _ pk) fun r u y => ?_
    dsimp only
    split_ifs
    exacts [Home.leaves_map (Home.leaves_all (fun _ => u.1) _), u.1]] at a
  have b := Up.top_same z (n := n) (f := id) ok (fun s F => ⟨_, _, fun _ _ => kem_ora s F _, kem_fn s F⟩) (kem_twin (M := moves M) (lost' level))
    (kem_whole _) h (if_pos hi : clip k i = i)
  rw [show (fun i => id <$> OnBytes.front k n (combined z A) i) = OnBytes.front k n (combined z A) from funext fun _ => _root_.Cost.Sim.bind_ret _] at b
  exact Flat.both a (Flat.both (kem_chain ok _ (front_sends z ok h) i) b)

open MoulinMajority.Reduction
omit ok h in
theorem up_reads {L' : Layer Mat Reduction.Ask.Reply Chain.Claim I' R' α'} {κ : ℕ} : Reads ((Forgery.upChain k M κ).comp L') := fun _ _ =>
  ⟨_, _, fun _ _ => .comp (.comp (.comp (.comp (.comp (.comp (top_ora (Laws.relay_ora (sim_ora (one_ora (Laws.inner_tie _ _)))))))))),
    fun f => .comp (.comp (.comp (.comp (.comp (.comp (top_fn (fun _ _ => Laws.relay_ora (sim_ora (one_ora (Laws.inner_tie _ _)))) (Laws.relay_ask f)))))))⟩
omit ok h in
theorem up_whole {L' : Layer Mat Reduction.Ask.Reply Chain.Claim I' R' α'} {κ : ℕ} {hash}
    {t : _ → Programs.Shelf G} {rho : _ → Shared.Gauss.Key} {mat : _ → Mat} {set : _ → Chain.Cover} :
    Whole ((Forgery.upChain k M κ).comp L') fun s => upAns hash (t s) (rho s) (mat s) (set s) := fun s _ => by
  refine answers_whole (fun _ => ⟨_, .own .ret⟩) (fun w y p => ?_) fun _ => ⟨_, .own .ret⟩
  unfold shelved
  cases heldOf (t s) w y
  exacts [⟨_, .own .ret⟩, ⟨_, .ret⟩]
theorem won_sends : Common.Sends ByteMove.isOra (fun i => (·.2.1.2) <$> OnBytes.front k n (combined z A) i) (moves M) := by
  have := front_sends (n := n) z ok h
  unfold Common.Sends at this ⊢
  exact fun i => Law.calls_map.2 (this i)
theorem key_same (κ : ℕ) (i) : _root_.Quantum.Same ((toMLWE G.caps).run (inner z k n κ A) i) ((keyTop z k n M κ).run A i) :=
  have u := Laws.up_chain ok κ (won_sends (n := n) z ok h)
  Flat.both (step_comp (L₁ := keyL (moves M) G) u.2 (limit_same u.1) i) (Up.top_same z ok up_reads
    (Laws.up_twin (L' := keyL (moves M) G) (set := fun s => s.2.set) fun y s => by
      change right (_ <$> Hop.lower (_ <$> (s.2.set y).elim _ _)) = _
      cases s.2.set y <;> rfl) up_whole h rfl)
theorem sis_same (κ : ℕ) (i) : _root_.Quantum.Same ((toSelfTarget G.caps).run (inner z k n κ A) i) ((sisTop z k n M κ).run A i) :=
  have u := Laws.up_chain ok κ (won_sends (n := n) z ok h)
  Flat.both (step_comp (L₁ := sisL (moves M) G) u.2 (limit_same u.1) i) (Up.top_same z ok up_reads
    (Laws.up_twin (L' := sisL (moves M) G) (set := fun s => s.2.set) fun y s => by
      change right (_ <$> Chain.upper (_ <$> (s.2.set y).elim _ _)) = _
      cases s.2.set y <;> rfl) up_whole h rfl)
end MoulinMajority.Counted.Combined.Chain
