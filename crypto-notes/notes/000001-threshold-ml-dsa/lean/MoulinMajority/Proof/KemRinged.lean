import MoulinMajority.Proof.KemApartTop
import MoulinMajority.Proof.KemSpec
import MoulinMajority.Proof.LinkPlan
open Common.Hop
noncomputable section
namespace MoulinMajority.KemHyb
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb
open Common (Game Nothing Layer)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem chance_ring' (table : Bool) (own : ℕ → Bool) (g : Bool → KemState G → Bool)
    (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool) :
    Game.chance (Game.on (Z := Empty) (V := Nothing) (fun e => e.elim) (KemState.first k) (KemCall.answer k table own)
      fun b s => pure (g b s)) B =
    (avg (unif (Party G → Dig)) fun x => Hop.val (law k table own) (fun b s => indB (g b s)) (B (keysOf k x)) (x, [])).toReal := by
  rw [Shared.Gauss.Tool.Hyb.chance_on fixes, play, val_bind, KemState.first, val_map, val_sample]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun x => ?_))
  rw [val_bind]
  simp only [val_pure]
  exact val_project (h' := law k table own) (fun s _ => s)
    (fun y s t G => val_answer k _ table own y s _ t) (fun b s => indB (g b s)) _ _ _

theorem col_mean : avg (unif Dig) (col k) = (unif (Dig × Coins × Coins)).toOuterMeasure
    {x | (k.K.enc (k.K.gen x.1).1 x.2.1).1 = (k.K.enc (k.K.gen x.1).1 x.2.2).1} := by
  rw [PMF.toOuterMeasure_apply]
  have e : avg (unif (Dig × Coins × Coins))
      (fun x => indB (decide ((k.K.enc (k.K.gen x.1).1 x.2.1).1 = (k.K.enc (k.K.gen x.1).1 x.2.2).1))) =
      avg (unif Dig) (col k) :=
    (avg_prod _).trans (congrArg _ (funext fun d => (avg_prod _).trans rfl))
  rw [← e]
  unfold avg
  refine tsum_congr fun x => ?_
  by_cases hx : (k.K.enc (k.K.gen x.1).1 x.2.1).1 = (k.K.enc (k.K.gen x.1).1 x.2.2).1
  · simp [hx, indB]
  · simp [hx, indB]

variable {k}
theorem uniform_le (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool) :
    Game.chance (uniformRing k) B ≤ Game.chance (Linking.apartRing k) B + k.m ^ 2 * #{h | k.host h = h} * k.K.clash := by
  rw [uniformRing, Linking.apartRing, chance_ring, chance_ring']
  have hp : avg (unif (Party G → Dig)) (fun x => pot2 k (x, [])) =
      (k.m : ℝ≥0∞) ^ 2 * (#{h | k.host h = h} : ℕ) * avg (unif Dig) (col k) := by
    simp only [pot2, phi, cols, List.map_nil, List.sum_nil, mul_zero, zero_add, List.length_nil, Nat.sub_zero]
    rw [avg_mul_left', avg_fsum]
    simp only [avg_at', Finset.sum_const, nsmul_eq_mul]
    ring
  have fin1 : avg (unif (Party G → Dig)) (fun x => Hop.val (law k true fun _ => false)
      (fun b s => indB (b && decide (s.2.map fun y => (y.1, y.2.1)).Nodup)) (B (keysOf k x)) (x, [])) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => ind_le _) _ _)
  have fin2 : avg (unif Dig) (col k) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => avg_le_one _ fun _ => avg_le_one _ fun _ => ind_le _)
  have fin3 : (k.m : ℝ≥0∞) ^ 2 * (#{h | k.host h = h} : ℕ) * avg (unif Dig) (col k) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)) fin2
  have le := avg_mono (unif (Party G → Dig)) fun x => apart_le (k := k) (fun _ => false) (B (keysOf k x)) (x, [])
    (by simp [Apart])
  rw [avg_add, hp] at le
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin1, fin3⟩) le).trans_eq ?_
  rw [ENNReal.toReal_add fin1 fin3, Kem.clash, ← col_mean, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
end MoulinMajority.KemHyb
