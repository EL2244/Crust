import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import MoulinUnaided.Proof.Whole.Committees.KeyPadTop
import MoulinUnaided.Proof.Whole.Committees.KeyTopBase
import MoulinUnaided.Proof.Whole.Committees.KeyWalk
import MoulinUnaided.Proof.Whole.Committees.VaultGuessHop
import MoulinUnaided.Proof.Whole.Committees.VaultPair
open _root_.Common Common.Hop Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins Tab lazyT avg laws beside)
open Common.Hop (val)
open _root_.Common (Game)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_map val_sample val_aside avg_bind' avg_map odds_val)
variable {G : Setup} {T : Kinds} {α β γ ω Q Z : Type} {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G}
  (K : Kem) (nb : ℕ) (f : Public N → Prf G T) {Λ : Layer I R₀ α (Public N) Nothing Bool} {B : Net G T I R₀} (S : Sight B Λ.σ)
  (A : I × (Host N → Bytes) → Prog (Up B N) (Up.Reply B N) α)

theorem given_first : lazyT (given N K Λ).ν (raise ((given N K Λ).first ())) (fun _ => none) =
    (unif ((Host N → Wide) × (Slot N → Block))).bind fun w => let k := Drawn.of K w.1 w.2
      (lazyT Λ.ν (raise (Λ.first k.pk)) fun _ => none).map fun r => (((r.1.1, k), r.1.2), r.2) := by
  refine (lazyT_draw ..).trans (congrArg _ (funext fun w => ?_))
  exact (congrArg (lazyT Λ.ν · fun _ => none) (raise_map (Λ.first (Drawn.of K w.1 w.2).pk)
    fun y => ((y.1, Drawn.of K w.1 w.2), y.2))).trans (lazyT_map ..)
theorem plain_val (i : I) (k : Drawn N) (z) : Hop.val (given N K Λ).law (given N K Λ).fin ((plain N K nb f B).run A (i, k)) z =
    mean (runs (U := under (started Λ k.pk) S) 0 K nb (f k.pk) k.sk k.pk (k.table · |>.1) false false (A (i, k.pk)) .init
      ((B.notes i, z), .empty, fun _ => none)) fun r => ending (started Λ k.pk) r.1 r.2.2.1.2 true := by
  have : (plain N K nb f B).run A (i, k) = aside (fun y : Ora N T => unif y.Reply)
      ((A (i, k.pk)).serve (plainHost K nb f) (k, .init, B.notes i, .empty) >>= fun r => pure r.1) := by
    rw [← plain_host (α := α)]; rfl
  rw [this, val_aside]
  exact plain_run K nb f (Λ := started Λ k.pk) S ..
theorem lazy_le (hP : HopPads)
    (hL : ∀ p, ∃ g : Ghost S.tabled, Lawful (below (started Λ p)) 0 g ∧ ∀ a z, g.lost z → (started Λ p).fin a z = 1) :
    lazy K f 0 (called (N := N) K nb S A) 3 ≤ (given N K Λ).chance ((plain N K nb f B).run A) := by
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 ?_
  refine le_of_le_of_eq ?_ (valued _ _ _ _ (given N K Λ) _).symm
  refine le_of_le_of_eq ?_ ((congrArg (avg · _) (given_first K)).trans (avg_bind' ..)).symm
  rw [lazy, PrM, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), lawM_setup_bind]
  refine Shared.Gauss.Tool.Hyb.avg_mono _ fun w => ?_
  obtain ⟨g, hL, hl⟩ := hL (Drawn.of K w.1 w.2).pk
  let _ := under (started Λ (Drawn.of K w.1 w.2).pk) S
  have hi : distM 0 B.init = _ := Bridge.lawM_ofLaw _ _
  refine ((caller_val ..).trans ((congrArg (mean · _) hi).trans (mean_map ..))).trans_le (le_of_le_of_eq ?_ (Shared.Gauss.Tool.Hyb.avg_map ..).symm)
  refine mean_mono _ fun y hy => le_of_le_of_eq (joins K nb _ _ _ _ _ hP (g := g) hL hl _ ?_) (plain_val K nb f S A ..).symm
  rw [hi]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩
theorem linked_of (hP : HopPads) : Linked := fun G T I Q₀ α R₀ N Λ B S K nb f A hL => by
  have a1 := hopDecaps G T N K f 0 (called K nb S A)
  have a2 := hopKem G T N K f 0 (called K nb S A)
  have a3 := hopTable G T N K f 0 (called K nb S A)
  have a4 := Pair.hopPair G T N K f 0 (called K nb S A)
  have a5 := hopNamed G T N K f 0 (called K nb S A)
  have a6 := hopGuess G T N K f 0 (called K nb S A) nb fun pk => fails_caller (U := under (started Λ pk) S) K nb _ A pk
  have a7 := lazy_le (N := N) K nb f S A hP hL
  unfold links
  simp only [keyed_eq, kem_eq, table_eq, pair_eq]
  dsimp only at a1 a2 a3 a4 a5
  linarith
theorem linked : Linked := linked_of (hopPads keeps_hold)
end MoulinUnaided.Whole.Pairwise.OnHosts
