import Graupel.Flat.Proof.Plan.Smudge
import Graupel.Proof.UpMoreLaw
import Graupel.Proof.UpSumLaw
/-! # Flat Graupel: the ideal draw of each sum, in the form in which the ideal signer draws it -/
noncomputable section
namespace Graupel.Flat.Known
open Classical Finset Function Common Common.Hop
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Lock (each_pmf_map each_bind)
open Graupel.Proof.Figures (gaussAt)
open Graupel.Proof.Sign (Fine raised)
open Graupel.Proof.Up.Sums (avg_moved avg_halves avg_gaussAt summed_ne rest_pos wrapped_add dev_pos)
open Graupel.Flat.Sums (draw)
open scoped ENNReal

theorem avg_front {β : Type} {n N : ℕ} (h : n ≤ N) (p : Fin N → PMF β) (G : (Fin n → β) → ℝ≥0∞) :
    avg (each N p) (fun y => G fun i => y (i.castLE h)) = avg (each n fun i => p (i.castLE h)) G := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (avg_halves p _ _ (fun _ => rfl) (fun _ => rfl) fun a _ => G a).trans (congrArg _ (funext fun _ => Hyb.avg_const ..))
theorem val_lift {n : ℕ} [NeZero n] (x : ℤ) : ∃ j : ℤ, ((x : ZMod n).val : ℤ) = x + n * j :=
  ⟨-(x / n), by rw [ZMod.val_intCast, Int.emod_def]; ring⟩
theorem val_real {n : ℕ} [NeZero n] (a : ℕ) (x : ℤ) : ∃ j : ℤ, (((a : ZMod n) + x).val : ℝ) = a + x + n * j := by
  obtain ⟨j, h⟩ := val_lift (n := n) (a + x)
  rw [Int.cast_add, Int.cast_natCast] at h
  exact ⟨j, by exact_mod_cast h⟩
theorem split_pos {η : ℕ} (h : 0 < η) : 0 < √((NoiseDraw.deviation .two * √η) ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2) := by
  have one : 1 ≤ √(η : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast h)
  have two : 2 ≤ NoiseDraw.deviation .two := (Round.two_le_least _).trans (Round.dev_range _).1
  have : (216 * 2 ^ 8 * q / P4 : ℝ) ^ 2 < 2 ^ 2 := by norm_num [q]
  exact Real.sqrt_pos.2 (sub_pos.2 (this.trans_le (pow_le_pow_left₀ zero_le_two (by nlinarith) 2)))

/-- A has the law of one ideal draw for each value, at the plaintext r less the amount that U gives, modulo the modulus. -/
def Ideal (bits η : ℕ) (m : Masked) (A : PMF (Fin m.size → ℤ)) (U : PMF (Fin m.size → ℝ)) (r : Fin m.size → ℝ) : Prop :=
  ∃ z : Fin m.size → ℤ, ∀ G, avg A G = avg U fun u => avg (each _ fun i =>
    Flood.one bits m (draw m i).deviation η (m.modulus * r i - u i + (m.modulus * z i : ℤ))) G
theorem ideal_law {E : Evaluator} {C : Finset Party} {d : Dealt} {S : Finset Party} {m : Masked} {v r b k}
    (h : Centred E C d S m v r b k (flood E C d S m v r b k).centre) (bits : ℕ) :
    Ideal bits #(S \ C) m (((flood E C d S m v r b k).ideal bits).map fun y i => (y i).2) (Sums.known C S d.z m v) r := by
  choose z hz using h.2
  refine ⟨z, fun G => ?_⟩
  simp only [Flood.ideal, coined, Sums.known, each_bind, each_pmf_map, Hyb.avg_map, Hyb.avg_bind']
  refine congrArg _ (funext fun e => congrArg (avg · G) (congrArg _ (funext fun i => congrArg _ ?_)))
  refine (congrArg (· + _) (hz i)).trans ?_
  have (a b c d : ℝ) : a - b + c + d = a - (b - d) + c := by ring
  rw [Int.cast_mul, Int.cast_natCast]; exact this ..

/-- Noise of the summed width at minus the amount that U gives. -/
def noise {n : ℕ} (η : ℕ) (U : PMF (Fin n → ℝ)) : PMF (Fin n → ℤ) :=
  U.bind fun u => each n fun i => gauss (NoiseDraw.deviation .two * √η) (-u i)
variable {bits η : ℕ} (pos : 0 < η)
include pos
theorem Ideal.plain {m A U r} (f : Ideal bits η m A U r)
    (two : ∀ i c, Flood.one bits m (draw m i).deviation η c = gauss (NoiseDraw.deviation .two * √η) c) (t : Fin m.size → ℕ)
    (e : ∀ i, m.modulus * r i = t i) (G : (Fin m.size → ZMod m.modulus) → ℝ≥0∞) :
    avg A (fun y => G fun i => y i) = avg (noise η U) fun y => G fun i => t i + y i := by
  obtain ⟨z, h⟩ := f
  refine (h _).trans (Eq.trans (congrArg _ (funext fun u => ?_)) (Hyb.avg_bind' ..).symm)
  refine (avg_moved _ _ (fun i => t i + m.modulus * z i) (fun i => ?_) _).trans
    (congrArg _ (funext fun y => congrArg G (funext fun i => ?_)))
  · rw [two, Proof.Flood.gauss_add (summed_ne _ pos), e]
    congr 1; push_cast; ring
  · rw [Pi.add_apply, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self]
    ring
theorem Ideal.key {A U} {gk : GateKey} (f : Ideal bits η .key A U fun n => (gk n).val / P) (G : KeyShare → ℝ≥0∞) :
    avg A (fun y => G fun i => y i) = avg (noise η U) fun y => G fun n => (2 ^ 8 * (gk n).val : ℕ) + y n :=
  Ideal.plain pos f (fun _ _ => rfl) (fun n => 2 ^ 8 * (gk n).val) (fun _ => by
    simp only [Masked.modulus]; push_cast; field_simp) G
theorem Ideal.value {A U} {l : Fin P4} (f : Ideal bits η .value A U fun _ => l.val / P4) (G : ValueShare → ℝ≥0∞) :
    avg A (fun y => G (y 0)) = avg (noise η U) fun y => G ((2 ^ 8 * l.val : ℕ) + y 0) :=
  Ideal.plain pos f (fun _ _ => rfl) (fun _ => 2 ^ 8 * l.val) (fun _ => by
    simp only [Masked.modulus]; push_cast; field_simp) fun y => G (y 0)
theorem Ideal.lock {A U M} (f : Ideal bits η .lock A U M) {n : ℕ} (h : n ≤ 1408) (G : (Fin n → Lock.Symbol) → ℝ≥0∞) :
    avg A (fun y => G fun π => y (π.castLE h)) = avg U fun u => avg (each n fun π => (wrappedDraw (2 ^ bits)
      (restDeviation (NoiseDraw.deviation .place) η) (M (π.castLE h) - u (π.castLE h) / 2 ^ 11)).map Int.cast) G := by
  obtain ⟨z, e⟩ := f
  refine (e _).trans (congrArg _ (funext fun u => ?_))
  rw [each_pmf_map, Hyb.avg_map]
  refine (avg_front h _ fun y : Fin n → ℤ => G fun π => y π).trans ?_
  refine (avg_moved _ _ (fun π => 2 ^ 11 * z (π.castLE h)) (fun π => ?_) _).trans
    (congrArg _ (funext fun y => congrArg G (funext fun π => ?_)))
  · rw [← wrapped_add (rest_pos pos).ne']
    refine congrArg (wrappedDraw _ _) ?_
    simp only [Masked.modulus]; push_cast; ring
  · have m : ((2 ^ 11 : ℕ) : Lock.Symbol) = 0 := ZMod.natCast_self _
    rw [Pi.add_apply]; push_cast at m ⊢
    linear_combination z (π.castLE h) * m
theorem Ideal.response {A U} {w : Vec 5 ℤ} {M uk} (f : Ideal bits η .response A U fun i => w i / q + (zProduct M uk i).val / P4)
    (y : Vec 5 Fq) (G : Fine → ℝ≥0∞) : avg A (fun z => G fun i => (2 ^ 8 * (y i).val : ℕ) + z i) = avg U fun u =>
      avg (unlockMasks bits M uk) fun b => avg (each _ fun i => gauss √((NoiseDraw.deviation .two * √η) ^ 2 - (216 * 2 ^ 8 * q / P4) ^ 2)
        (2 ^ 8 * (b i).val / (2 ^ bits * P4) - u i)) fun e => G fun i => raised (y + modq w) i + e i := by
  obtain ⟨z, h⟩ := f
  refine (h _).trans (congrArg _ (funext fun u => ?_))
  refine ((congrArg (avg · _) (each_bind ..)).trans (Hyb.avg_bind' ..)).trans (Eq.trans (congrArg _ (funext fun e => ?_))
    (Hyb.avg_map ..).symm)
  choose j hj using fun i => val_real (n := q * 2 ^ bits * P4) (q * 2 ^ bits * (zProduct M uk i).val) (e i)
  refine (avg_moved _ _ (fun i => 2 ^ 8 * w i + 2 ^ 8 * q * (z i - j i)) (fun i => ?_) _).trans
    (congrArg _ (funext fun x => congrArg G (funext fun i => ?_)))
  · rw [Proof.Flood.gauss_add (split_pos pos).ne']
    refine congrArg (fun c => gauss _ c) ?_
    rw [hj]
    simp only [Masked.modulus]; push_cast; field_simp; ring
  · obtain ⟨k, hk⟩ := val_lift (n := q) ((y i).val + w i)
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at hk
    have m : ((2 ^ 8 * q : ℕ) : ZMod (2 ^ 8 * q)) = 0 := ZMod.natCast_self _
    simp only [raised, modq, Pi.add_apply]
    rw [← Int.cast_natCast (2 ^ 8 * (y i + (w i : Fq)).val), Nat.cast_mul (2 ^ 8) (y i + (w i : Fq)).val, hk]
    push_cast at m ⊢
    linear_combination (z i - j i - k) * m
theorem Ideal.w {A U} {c : RealPair} {W gk} (f : Ideal bits η .w A U fun i => Fin.append c.1 c.2 i / q +
      Fin.append (0 : Vec 5 ℝ) (fun i => ((wProduct W gk i).val : ℝ) / P) i) (G : Vec 5 Fq → Vec 6 Fq → ℝ≥0∞) :
    avg A (fun y => G (modq (halved y).1) (modq (halved y).2)) = avg U fun u =>
      avg (gaussAt (NoiseDraw.deviation .wide * √η) (NoiseDraw.deviation .narrow * √η)
        (c - ((fun i => u (i.castAdd _), fun i => u (i.natAdd _)) - (0, wFraction W gk)))) fun y =>
        G (modq y.1) (modq y.2 + wMask W gk) := by
  obtain ⟨z, h⟩ := f
  refine (h _).trans (congrArg _ (funext fun u => ?_))
  refine (avg_halves _ _ _ (fun _ => rfl) (fun _ => rfl) fun a b => G (modq a) (modq b)).trans (Eq.trans ?_ (avg_gaussAt ..).symm)
  refine (avg_moved _ _ (fun i => q * z (i.castAdd _)) (fun i => ?_) _).trans (congrArg _ (funext fun a => ?_))
  · rw [show draw .w (i.castAdd (6 * 256)) = .wide from if_pos i.2, Proof.Flood.gauss_add (summed_ne _ pos)]
    refine congrArg (fun c => gauss _ c) ?_
    simp only [Masked.modulus, Fin.append_left, Prod.fst_sub, Pi.sub_apply, Pi.zero_apply]
    field_simp; ring
  refine (avg_moved _ _ (fun i => (q * (wProduct W gk i).val / P : ℕ) + q * z (i.natAdd _)) (fun i => ?_) _).trans
    (congrArg _ (funext fun b => congrArg₂ G (funext fun i => ?_) (funext fun i => ?_)))
  · rw [show draw .w (i.natAdd (5 * 256)) = .narrow from if_neg (Nat.not_lt.2 (Nat.le_add_right ..)),
      Proof.Flood.gauss_add (summed_ne _ pos)]
    refine congrArg (fun c => gauss _ c) ?_
    have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.div_add_mod (q * (wProduct W gk i).val) P)
    simp only [Masked.modulus, Fin.append_right, Prod.snd_sub, Pi.sub_apply, wFraction, Int.cast_add, Int.cast_natCast]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at a
    field_simp
    linear_combination -a
  · simp only [modq, Pi.add_apply]; rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  · simp only [modq, Pi.add_apply, wMask]
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
end Graupel.Flat.Known
