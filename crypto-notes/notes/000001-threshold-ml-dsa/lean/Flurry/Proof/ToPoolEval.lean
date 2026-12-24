import Flurry.Proof.ToPoolStep
import Common.MLDSA
import Common.Basic
import Common.Prog
import Common.Dist
import Common.Tools.Mean
import Common.Oracle
import Common.Laws
/-! # The values of the simulator's reads of its own oracles -/
noncomputable section
open Common
namespace Flurry.ToPool
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Z σ τ α : Type} {V : Z → Type}

/-- The game h answers each call of the reduction's own oracles by g, and keeps its state. -/
def Reads (h : Kernel (Over G V) τ) (g : (o : Own G) → o.Ans) : Prop := ∀ o t, h (.inr o) t = .pure (g o, t)
variable (g : (o : Own G) → o.Ans)
def pairV (m : Mem G) (i j : Party G) (x : Paired G) : x.Ans :=
  if j ∈ G.C then g (.g (.pair (m.named i j) x)) else g (.hidden (min i j) (max i j) x)
def turnV (k : Key G) : Party G → ZMod 512 := byPlace k.D (g (.g (.turn k.kid)))
def spinV (ct : Request G) : Party G → ZMod 512 := byPlace ct.S (g (.g (.spin ct.kid ct.mu ct.salt ct.S ct.L)))
def baseV (m : Mem G) (k : Key G) (r : Party G → ZMod 512) (u : Share) : Share :=
  u + ∑ j ∈ k.D ∩ G.C, rot (r j) (if j ∈ k.D ∩ G.C then pairV g m k.i j (.deal k.grp j k.i (k.ds j)) else 0)
def maskV (m : Mem G) (k : Key G) (J : Finset (Party G)) (b : Dig) : Party G → Share := fun j =>
  if j ∈ J then pairV g m k.i j (.mask k.kid b (min k.i j) (max k.i j)) else 0
def padV (k : Key G) (ct : Request G) (K : Kept G) : Party G → Cover := fun j =>
  if j ∈ ct.S ∩ G.C then g (.pad (k.token j) (ct.L j)) else K.pads ct j
def pointLaw (m : Mem G) (grp : Bytes) (i : Party G) (d : Dig) : PMF (Party G → Share) :=
  each G.N fun j => if j ∈ G.C then pure (pairV g m i j (.deal grp i j d)) else unif Share
def cellV : (x : GIn G) → Kept G → x.Ans
  | .commit st sd, K => (K.cells (st, sd)).getD ((g (.g (.commit st sd))).1, g (.pad st (g (.g (.commit st sd))).1))
  | x, _ => g (.g x)
variable {g} {h : Kernel (Over G V) τ} (e : Reads h g)
include e
theorem run_own (o : Own G) (t : τ) : run h (own o) t = .pure (g o, t) := (run_call h _ t).trans (e o t)
theorem after_own (o : Own G) (F) (s : σ × τ) : after h (up (own o)) F s = F (some (g o)) s := after_known h F s (run_own e o)
theorem after_byPair (m : Mem G) (i j : Party G) (x : Paired G) (F) (s : σ × τ) :
    after h (byPair m i j x) F s = F (some (pairV g m i j x)) s := by
  refine after_known h F s fun t => ?_
  unfold pairV; split_ifs <;> exact run_own e _ t
theorem after_turns (k : Key G) (F) (s : σ × τ) : after h (turnsOf k) F s = F (some (turnV g k)) s := by
  rw [turnsOf, after_map]; exact after_own e _ _ s
theorem after_spins (ct : Request G) (F) (s : σ × τ) : after h (spinsOf ct) F s = F (some (spinV g ct)) s := by
  rw [spinsOf, after_map]; exact after_own e _ _ s
theorem after_base (m : Mem G) (k : Key G) (r u) (F) (s : σ × τ) :
    after h (baseOf m k r u) F s = F (some (baseV g m k r u)) s := by
  rw [baseOf, after_bind, after_each (fun j => if j ∈ k.D ∩ G.C then pairV g m k.i j (.deal k.grp j k.i (k.ds j)) else 0) s]
  · exact after_pure ..
  · intro j F; split_ifs; exacts [after_byPair e .., after_pure ..]
theorem after_masks (m : Mem G) (k : Key G) (J : Finset (Party G)) (b : Dig) (F) (s : σ × τ) :
    after h (each G.N fun j => if j ∈ J then byPair m k.i j (.mask k.kid b (min k.i j) (max k.i j)) else pure (0 : Share))
      F s = F (some (maskV g m k J b)) s :=
  after_each _ s (fun j F => by unfold maskV; split_ifs; exacts [after_byPair e .., after_pure ..]) F
theorem after_padsOf (k : Key G) (ct : Request G) (F) (s : Kept G × τ) :
    after h (padsOf k ct) F s = F (some (padV g k ct s.1)) s :=
  after_each _ s (fun j F => by unfold padV; split_ifs; exacts [after_own e .., by simp]) F
theorem after_pads (k : Key G) (ct : Request G) (K : Kept G) (F) (s : σ × τ) :
    after h (each G.N fun j => if j ∈ ct.S ∩ G.C then up (own (.pad (k.token j) (ct.L j))) else pure (K.pads ct j)) F s =
      F (some (padV g k ct K)) s :=
  after_each _ s (fun j F => by unfold padV; split_ifs; exacts [after_own e .., after_pure ..]) F
theorem after_piecePads (k : Key G) (w : Party G → Cover) (F) (s : σ × τ) :
    after h (each G.N fun j => if j ∈ k.D ∩ G.C then up (own (.pad (.piece k.grp j) (k.ds j))) else pure (w j)) F s =
      F (some fun j => if j ∈ k.D ∩ G.C then g (.pad (.piece k.grp j) (k.ds j)) else w j) s :=
  after_each _ s (fun j F => by split_ifs; exacts [after_own e .., after_pure ..]) F
theorem after_points (m : Mem G) (grp : Bytes) (i : Party G) (d : Dig) (F) (s : σ × τ) :
    after h (each G.N fun j => if j ∈ G.C then byPair m i j (.deal grp i j d) else up (sample (unif Share))) F s =
      mean (pointLaw g m grp i d) fun u => F (some u) s := by
  refine Free.each (fun j F s => ?_) F s
  split_ifs
  · exact (after_byPair e ..).trans (mean_pure _ fun a => F (some a) s).symm
  · exact after_sample ..
theorem run_readH (x : GIn G) (K : Kept G) (t : τ) : run h (readG x K) t = .pure (cellV g x K, t) := by
  cases x with
  | commit st sd =>
    rw [readG, cellV]
    cases K.cells (st, sd) with
    | some v => rfl
    | none => simp only [Option.elim, run_bind, run_own e, PMF.pure_bind, run_pure, Option.getD]
  | _ => exact run_own e _ t
omit e in
theorem run_readF {f : Bytes → Prog (Z ⊕ Own G) (Over G V) Out} {v : Bytes → Out} (ef : ∀ y t, run h (f y) t = .pure (v y, t))
    (y : Bytes) (K : Kept G) (t : τ) : run h (readH f y K) t = .pure ((K.set y).getD (v y), t) := by
  rw [readH]; cases K.set y; exacts [ef y t, rfl]
end Flurry.ToPool
