import Refine.MoulinMajorityFull.Proof.BatchFirst
import Refine.MoulinMajorityFull.Proof.BatchRunGameBase
import Refine.MoulinMajorityFull.Proof.Game.Run.NatBase
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m₁ m₂ : Prog} {r : Row} {e : ℕ → Fp} {K : ℕ} {live : ℕ → ℕ} {made p : ℕ → ℕ → Fp}

theorem batching_stage (kept : ℕ → Fp) : batchingC r kept e K live = stage kept K
    (all (K / 4) (fun b => nonceBlock (after (247808 * b) e) fun g => liveAt kept live (11264 * b + g)) >>= attemptsSix r kept K live)
    (all K (fun i => MoulinMajority.paired 320 fun j => coinBits e K i (pastNoise j)) >>= fun p =>
      coinsAt e K p 5 (coinTests K (coinBits e K) p) (coinHots K (coinBits e K) p)) := by
  have lv (b) : (fun g => liveAt kept live (11264 * b + g)) = fun g => after (2816 * live (4 * b + g / 2816)) kept (g % 2816) := funext fun g => by
    rw [liveAt, show (11264 * b + g) / 2816 = 4 * b + g / 2816 by omega, show (11264 * b + g) % 2816 = g % 2816 by omega]; rfl
  simp only [lv]
  unfold batchingC
  dsimp only
  rw [← MoulinMajority.coins_eq, Circ.coins_eq]
  rfl
theorem steps4 {kept : ℕ → Fp} (hK : 0 < K / 4)
    (h₁ : Steps pts ys m m₁ ((List.range (K / 4)).map fun b => nonceBlock (after (247808 * b) e) fun g => liveAt kept live (11264 * b + g))
      ((List.range (K / 4)).map fun b => blockEnd (after (247808 * b) e) (made b) fun g => liveAt kept live (11264 * b + g)))
    (h₂ : Steps pts ys m₁ m₂ ((List.range K).map fun i => MoulinMajority.paired 320 fun j => coinBits e K i (pastNoise j)) ((List.range K).map fun i => .done (p i))) :
    Steps pts ys m m₂ [batchingC r kept e K live] [stage5 r kept e K live made p] := by
  rw [batching_stage]
  have b := (steps_all h₂).bind (all_first (by omega) _ fun _ => paired_sends _ _).1 fun p =>
    coinsAt e K p 5 (coinTests K (coinBits e K) p) (coinHots K (coinBits e K) p)
  rw [all_done, bind_done'] at b
  have c : coinsAt e K (fun i => if i < K then p i else 0) 5 (coinTests K (coinBits e K) fun i => if i < K then p i else 0)
      (coinHots K (coinBits e K) fun i => if i < K then p i else 0) = coinsAt e K p 5 (coinTests K (coinBits e K) p) (coinHots K (coinBits e K) p) := by
    have t : coinTests K (coinBits e K) (fun i => if i < K then p i else 0) = coinTests K (coinBits e K) p :=
      List.flatMap_congr fun i hi => by simp only [if_pos (List.mem_range.1 hi)]
    have h : coinHots K (coinBits e K) (fun i => if i < K then p i else 0) = coinHots K (coinBits e K) p :=
      List.flatMap_congr fun i hi => by simp only [if_pos (List.mem_range.1 hi)]
    rw [t, h, coinsAt, coinsAt]
    exact congrArg _ (funext fun z => last_congr fun i hi => if_pos hi)
  rw [c] at b
  exact steps_stage ((steps_all h₁).bind (all_first hK _ fun _ => block_sends _ _).1 _) b ((all_first (by omega) _ fun _ => paired_sends _ _).1.bind _).1
end Refine.MoulinMajorityFull.Batch
