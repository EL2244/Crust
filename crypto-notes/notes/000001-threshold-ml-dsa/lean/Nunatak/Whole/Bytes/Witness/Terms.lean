import Nunatak.Whole.Bytes.Statement
import Nunatak.Engine.Keygen.Witness.Field
import Common.Tools.Law
import Common.Tools.Prog
import Common.Tools.Mean
/-! # The joined records are told from random ones, and the sizes of the terms -/
noncomputable section
namespace Nunatak.Whole.Bytes.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 1024

/-- One call for a record, and a test of the answer. -/
def probe {X Y : Type} (x : X) (P : Y → Prop) : Prog (Empty ⊕ Unit × X) (Two (fun _ => Unit) fun _ => Y) Prop :=
  P <$> call (R := Two (fun _ : Empty => Unit) fun _ : Unit × X => Y) (.inr ((), x))
theorem probe_adv {K X Y : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (F : K → X → Y) (x : X) (P : Y → Prop)
    (h : ∀ k, P (F k x)) : Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (probe x P) =
      1 - (mean (unif Y) fun y => ind (P y)).toReal := by
  unfold Channels.prfMany Env.Pr
  have e1 : (Prod.fst <$> (probe x P).serve (Channels.underKeys (O := Empty) (RO := fun _ => Unit) F) fun _ => none) =
      (fun k => P (F k x)) <$> sample (unif K) := by
    simp only [probe, serve_map, serve_call, Channels.underKeys, Channels.Suite.lookup, Functor.map_map]
  have e2 : aside (fun _ => unif Y) (probe x P) = P <$> sample (unif Y) := by
    simp only [probe, aside, serve_map, serve_call, keeps, Functor.map_map]
  rw [e1, e2, Env.law_map, Env.law_map, Env.law_sample, Env.law_sample, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
  have : (fun k => ind (P (F k x))) = fun _ => 1 := funext fun k => by simp [ind, h k]
  rw [this, mean_const, ENNReal.toReal_one]
/-- **The joined records are no PRF as one record**: one call at the name of a batch, with a test of an entry that no game reads
there, tells them from random ones, for every `K` and `kg`. -/
theorem told {G : Keygen.FieldQ} (L L' : ℕ) (K : PairKey → Bytes × ℕ → Fin 256)
    (kg : PairKey → Keygen.Str64 → Keygen.Wire.Link L' × Keygen.KRec G) :
    1 - 1 / 2 ^ 256 ≤ Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed (joint L K kg)
      (probe (.inl 0) fun y => y.2 = Classical.arbitrary _) := by
  rw [probe_adv _ _ _ fun _ => rfl, mean_unif_prod]
  have c : 2 ^ 256 ≤ Fintype.card (Keygen.KRec G) := by
    have := Fintype.card_le_of_injective
      (fun x : Keygen.Str32 => ({ (Classical.arbitrary (Keygen.KRec G)) with pair := x } : Keygen.KRec G))
      fun a b h => congrArg Keygen.KRec.pair h
    have e : Fintype.card Keygen.Str32 = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact e ▸ this
  have s := mean_unif_set ({Classical.arbitrary _} : Set (Keygen.KRec G)) 1 (by simp)
  have t : (mean (unif (Both L L')) fun _ => mean (unif (Keygen.KRec G)) fun b => ind (b = Classical.arbitrary _)) ≤ 1 / 2 ^ 256 := by
    rw [mean_const]
    refine le_trans s ?_
    rw [Nat.cast_one]
    refine ENNReal.div_le_div_left ?_ _
    have c' : ((2 ^ 256 : ℕ) : ℝ≥0∞) ≤ (Fintype.card (Keygen.KRec G) : ℝ≥0∞) := Nat.cast_le.2 c
    rwa [Nat.cast_pow, Nat.cast_ofNat] at c'
  have := ENNReal.toReal_mono (by simp) t
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at this
  linarith
/-- **The statistical part of `keygenLoss`** at the design's field, with `2^64` deliveries and `2^128` calls, lies between `2^-120`
and `2^-119`. -/
theorem slack_design :
    let x := (2 ^ 64 : ℕ) / (2 : ℝ) ^ 256 + Keygen.slack Keygen.Witness.design 1 (2 ^ 64) (2 ^ 128 + 301 * 2 ^ 64)
    1 / 2 ^ 120 ≤ x ∧ x ≤ 1 / 2 ^ 119 := by
  unfold Keygen.slack
  rw [Keygen.Witness.design_card.1]
  norm_num [q]
/-- **The size of a record**: its part for the batches and the links has `5,123,456 + 2050 L + 27 (32 + L')` bytes, which is
723,665,253 at `L = 350,053` and `L' = 34,529`. -/
theorem card_both (L L' : ℕ) : Nat.card (Both L L') = 256 ^ (5123456 + 2050 * L + 27 * (32 + L')) := by
  have p : Nat.card Labels.Place = 5123456 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin]
    decide +kernel
  have k : Nat.card Keygen.Str32 = Nat.card (Fin 256) ^ 32 := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]; norm_num
  have l : Nat.card Keygen.Wire.Place = 27 := by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have a : Nat.card (Keygen.Wire.Link L') = Nat.card (Fin 256) ^ (27 * (32 + L')) := by
    rw [Nat.card_prod, Nat.card_fun, k, Nat.card_fun, Nat.card_fun, l, Nat.card_fin L', ← mul_pow, ← pow_add, ← pow_mul, mul_comm]
  have b : Nat.card (Wire.Pads L) = Nat.card (Fin 256) ^ (2050 * L) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_fin L, Nat.card_fin 1025, Nat.card_fin 2, ← pow_mul, ← pow_mul, mul_comm]
  rw [Nat.card_prod, Nat.card_prod, a, b, Nat.card_fun, p, ← pow_add, ← pow_add, Nat.card_fin]
end Nunatak.Whole.Bytes.Witness
