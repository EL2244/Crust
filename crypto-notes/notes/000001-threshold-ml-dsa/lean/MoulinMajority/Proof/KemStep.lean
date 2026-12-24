import Moulin.Proof.Layer.Prim.PairTop
import MoulinMajority.Proof.KemBefore
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (n : ℕ) (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool)

def hybrid (own : ℕ → Bool) : Game (Party G → Bytes) (KemCall.Reply (G := G)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (KemState.first k) (KemCall.answer k true own) fun b _ => pure b
def noted (own : ℕ → Bool) (E : Option (Party G)) : ℝ≥0∞ :=
  avg (unif (Party G → Dig)) fun x => Hop.val (law k true own) (notedAs n E) (B (keysOf k x)) (x, [])

theorem noted_ne (own : ℕ → Bool) (E : Option (Party G)) : noted k n B own E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => ind_le _) _ _)

theorem chance_hybrid (own : ℕ → Bool) : Game.chance (hybrid k own) B = ∑ E, (noted k n B own E).toReal := by
  rw [← ENNReal.toReal_sum fun E _ => noted_ne k n B own E, hybrid, chance_ring]
  simp only [noted, ← avg_sum]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun _ => ?_))
  have split (b : Bool) (s : KemState G) : ∑ E, notedAs n E b s = indB b := by
    rw [Finset.sum_eq_single (s.2[n]?.map (·.1)) (fun E _ e => by simp [notedAs, indB, Ne.symm e]) (by simp)]
    simp [notedAs]
  simp only [Hop.val, ← avg_sum, split]

theorem noted_none_eq : noted k n B (ownAt n true) none = noted k n B (ownAt n false) none :=
  congrArg (avg _) (funext fun _ => noted_none _ _)

theorem noted_off (own : ℕ → Bool) {h : Party G} (hh : k.host h ≠ h) : noted k n B own (some h) = 0 := by
  refine (congrArg (avg _) (funext fun x => noted_host _ hh (s := (x, [])) (by simp))).trans (Shared.Gauss.Tool.Hyb.avg_const _ 0)

theorem keysOf_update (w : Party G → Dig) (h : Party G) (d : Dig) :
    keysOf k (update w h d) = update (keysOf k w) h (k.K.gen d).1 := by
  funext j
  by_cases e : j = h
  · subst e; simp [keysOf]
  · simp [keysOf, update_of_ne e]

theorem start_pk (K : Kem) (own : Bool) (x : Dig × Coins × Coins) : (start K own x).1 = (K.gen x.1).1 := rfl

theorem chance_toKem (β : Bool) (h : Party G) :
    Game.chance (k.K.game β) ((toKem k n h).run B) = (noted k n B (ownAt n β) (some h)).toReal := by
  rw [chance_game]
  refine congrArg ENNReal.toReal ?_
  rw [avg_prod, noted, ← avg_update h]
  refine congrArg _ (funext fun d => ?_)
  refine (congrArg _ (funext fun c => run_toKem k n h B _ _)).trans ?_
  rw [avg_comm]
  refine congrArg _ (funext fun w => ?_)
  simp only [start_pk]
  rw [keysOf_update]
  exact before _ β d (s := (w, [])) (Nat.zero_le n)
end MoulinMajority.KemHyb
