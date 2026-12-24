import SpongeEnd.EndOneOracle
import SpongeEnd.TimeJoin
import SpongeKem.TimeUses
/-! The uses of the table of SampleInBall in the game with the clock. -/
namespace Threshold.Moulin.Perm.OneOracle
open Skel Processor Sponge
open Moulin.OneOracle (reads)
open Ora (costT)

theorem timed_wrap {ι R : Type} {f : Cmd XQ → Nat} {a n an} {A : AdvP (Adaptive (TimedOn ι)) R} (h : A.Budget (onCmd (Adaptive.cost (untimed (f ·.1)) a)) n)
    (e : ∀ p e d a b i s s', f (.start p e d a b i s) = f (.start p e d a b i s')) : (wrapP On.bare an A).Budget (onCmd (costT f a)) n :=
  widened_eq e a ▸ wrapP_cmd (fun | .base c => Nat.le_of_eq (untimed_eq (f ·.1) c).symm | .corrupt _ => Nat.le_refl _) h
theorem usesT {m l : Nat} {W : Num → Com} {z : Size} (hW : ∀ d, (W d).Fit) (C : Clock) {A}
    (h : Keeps (moulin JCode.entry) JCode.entry (fun f => Adaptive.cost (untimed f)) A z l) :
    reads (3 * (z.q + 2 ^ 34 * (z.n + 1))) (reduceT showsOn JCode.entry fits m W C A z l).solve :=
  have ⟨_, b0, b, b1, _⟩ := ticking_le carried hW C h
  Ora.reduceT_reads cost m W C b0 b b1 fun xa O => Ora.padT_rp xa fits C O cost_le W _ _ _ (perm_wrap h.2.2.1)
    (timed_wrap h.2.2.2.2.1 fun _ _ _ _ _ _ _ _ => rfl) (timed_wrap h.2.2.2.2.2.1 fun _ _ _ _ _ _ _ _ => rfl)
end Threshold.Moulin.Perm.OneOracle
