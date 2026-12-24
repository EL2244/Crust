import Graupel.Proof.UpMoreClose
import Graupel.Proof.UpMoreLaw
import Graupel.Proof.UpSumLaw
open Graupel.Lock
noncomputable section
namespace Graupel.Proof.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Graupel (Key)
open Graupel.Proof.Hops.Tool
open Graupel.Lock (each_pmf_map)
open Graupel.Proof.Figures (gaussAt)
open Graupel (RealPair)
open Graupel.Proof.Sign (Engine Top Fine raised)
open Graupel.Proof.Up.Sums (avg_moved avg_halves avg_gaussAt summed_ne rest_pos wrapped_add shut joined shut_first)
open scoped ENNReal
variable {n : ℕ}

def Ideal (N : ℕ) [NeZero N] (η : ℕ) (k : SmudgeStep) (A : PMF (Fin n → ℤ)) (U : PMF (Fin n → ℝ)) (r : Fin n → ℝ) : Prop :=
  ∃ z : Fin n → ℤ, ∀ G, avg A G = avg U fun u => avg (each n fun i =>
    idealSum N (k.draw i) (NoiseDraw.deviation (k.draw i)) η (modulus k * r i - u i + (modulus k * z i : ℤ))) G
def noise (η : ℕ) (U : PMF (Fin n → ℝ)) : PMF (Fin n → ℤ) := U.bind fun u => each n fun i => gauss (NoiseDraw.deviation .two * √η) (-u i)
variable {N η : ℕ} [NeZero N] {A : PMF (Fin n → ℤ)} {U : PMF (Fin n → ℝ)} (pos : 0 < η)
include pos
theorem Ideal.flood {k r} (f : Ideal N η k A U r) (two : ∀ i, k.draw i = .two) (t : Fin n → ℤ) (e : ∀ i, modulus k * r i = t i) :
    ∃ z : Fin n → ℤ, ∀ G, avg A G = avg (noise η U) fun y => G (y + fun i => t i + modulus k * z i) := by
  obtain ⟨z, h⟩ := f
  refine ⟨z, fun G => (h G).trans (Eq.trans (congrArg _ (funext fun u => avg_moved _ _ _ (fun i => ?_) G)) (Hyb.avg_bind' ..).symm)⟩
  rw [two, idealSum, if_neg nofun, Flood.gauss_add (summed_ne _ pos), e]
  congr 1; push_cast; ring
theorem Ideal.told {A : PMF (Fin 1 → ℤ)} {U} {l : Fin P4} (f : Ideal N η .value A U fun _ => l.val / P4) (G : Told → ℝ≥0∞) :
    avg A (fun y => G (y 0)) = avg (noise η U) fun y => G ((2 ^ 8 * l.val : ℕ) + y 0) := by
  obtain ⟨z, h⟩ := Ideal.flood pos f (fun _ => rfl) (fun _ => (2 ^ 8 * l.val : ℕ)) fun _ => by
    simp only [modulus]; push_cast; field_simp
  refine (h _).trans (congrArg _ (funext fun y => congrArg G ?_))
  rw [Pi.add_apply, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, modulus, ZMod.natCast_self]
  ring
theorem Ideal.z {A : PMF (Vec 5 ℤ)} {U} {w : Vec 5 ℤ} (f : Ideal N η .response A U fun i => w i / q) (y : Vec 5 Fq) (G : Fine → ℝ≥0∞) :
    avg A (fun z => G (raised y + fine z)) = avg (noise η U) fun z => G (raised (y + modq w) + fine z) := by
  obtain ⟨z, h⟩ := Ideal.flood pos f (fun _ => rfl) (fun i => 2 ^ 8 * w i) fun _ => by
    simp only [modulus]; push_cast; field_simp
  refine (h _).trans (congrArg _ (funext fun u => congrArg G (funext fun i => ?_)))
  have e : (((y i + (w i : Fq)).val : ℤ) : Fq) = ((y i).val + w i : ℤ) := by simp
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 e
  have e' : ((y i + (w i : Fq)).val : ℤ) = (y i).val + w i - q * j := by linarith
  have m : ((2 ^ 8 * q : ℕ) : ZMod (2 ^ 8 * q)) = 0 := ZMod.natCast_self _
  simp only [raised, fine, modq, modulus, Pi.add_apply]
  rw [← Int.cast_natCast (2 ^ 8 * (y i + (w i : Fq)).val), Nat.cast_mul (2 ^ 8) (y i + (w i : Fq)).val, e']
  push_cast at m ⊢
  linear_combination (z i + j) * m
theorem Ideal.lock {M : Fin n → ℝ} (f : Ideal N η .lock A U M) (s : Fin n → ℕ) (G : (Fin n → Lock.Symbol) → ℝ≥0∞) :
    avg A (fun y => G fun π => y π + s π) = avg U fun u =>
      avg (each n fun π => (wrappedDraw N (restDeviation (NoiseDraw.deviation .place) η) (M π + (s π - u π) / 2 ^ 11)).map Int.cast) G := by
  obtain ⟨z, h⟩ := f
  refine (h _).trans (congrArg _ (funext fun u => ?_))
  rw [each_pmf_map, Hyb.avg_map]
  refine (avg_moved _ _ (fun π => 2 ^ 11 * z π - s π) (fun π => ?_) _).trans (congrArg _ (funext fun y => congrArg G (funext fun π => ?_)))
  · rw [← wrapped_add (rest_pos pos).ne']
    refine (if_pos rfl).trans (congrArg _ ?_)
    simp only [modulus]; push_cast; ring
  · have m : ((2 ^ 11 : ℕ) : Lock.Symbol) = 0 := ZMod.natCast_self _
    rw [Pi.add_apply]; push_cast at m ⊢
    linear_combination z π * m
theorem Ideal.x {A : PMF (Fin (5 * 256 + 6 * 256) → ℤ)} {U} {r : RealPair} (f : Ideal N η .nonce A U (Fin.append r.1 r.2 · / q))
    (G : Vec 5 Fq → Vec 6 Fq → ℝ≥0∞) :
    avg A (fun y => G (modq (halves y).1) (modq (halves y).2)) =
      avg U fun u => avg (gaussAt (NoiseDraw.deviation .wide * √η) (NoiseDraw.deviation .narrow * √η) (r - halves u)) fun y => G (modq y.1) (modq y.2) := by
  obtain ⟨z, h⟩ := f
  refine (h _).trans (congrArg _ (funext fun u => ?_))
  refine (avg_moved _ (fun i => gauss (NoiseDraw.deviation (SmudgeStep.nonce.draw i) * √η) (Fin.append r.1 r.2 i - u i))
    (fun i => q * z i) (fun i => ?_) _).trans ?_
  · rw [idealSum, if_neg (by simp only [SmudgeStep.draw]; split_ifs <;> nofun), Flood.gauss_add (summed_ne _ pos)]
    congr 2; simp only [modulus]; field_simp
  · have drop {m : ℕ} (a b : Vec m ℤ) : modq (fun i => a i + q * b i) = modq a := funext fun i => by
      simp only [modq]; rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    refine (congrArg _ (funext fun y => congrArg₂ G (drop (halves y).1 (halves z).1) (drop (halves y).2 (halves z).2))).trans ?_
    refine Eq.trans ?_ (avg_gaussAt ..).symm
    refine avg_halves _ _ _ (fun i => ?_) (fun i => ?_) fun a b => G (modq a) (modq b)
    · rw [Fin.append_left, show SmudgeStep.nonce.draw (i.castAdd (6 * 256)) = .wide from if_pos i.2]; rfl
    · rw [Fin.append_right, show SmudgeStep.nonce.draw (i.natAdd (5 * 256)) = .narrow from if_neg (Nat.not_lt.2 (Nat.le_add_right ..))]; rfl
omit pos
theorem close_law {E : Engine} {S : Setup E} (g : (z : Sign.Top) → z.Ans E) {h : Kept (Vec 5 Fq)} (pos : 0 < #(h.x.set \ S.bad))
    {A U M A' U'} {w : Vec 5 ℤ} (f : Ideal N #(h.x.set \ S.bad) .lock A U M)
    (f' : Ideal N #(h.x.set \ S.bad) .response A' U' fun i => w i / q) (Φ : Closed → ℝ≥0∞) : let j := S.hon h.x.set ⟨0, pos⟩
    (avg (each _ fun _ => unif Key) fun sd => avg A fun y => avg A' fun z => Φ (shut g S h sd y z)) =
    avg (each _ fun _ => unif Key) fun sd => avg U fun u => avg (unif Key) fun b =>
      avg (each _ fun π => (wrappedDraw N (restDeviation (NoiseDraw.deviation .place) #(h.x.set \ S.bad))
        (M π + (encodeString h.x.set j b (.ofNat _ π) - u π) / 2 ^ 11)).map Int.cast) fun y =>
      avg (noise #(h.x.set \ S.bad) U') fun z => Φ (joined g S h sd y (raised (h.y + modq w) + maskOf g h.x.τ j b + fine z)) := by
  intro j
  rw [← unif_each, ← Hyb.avg_update (d := inferInstance) ⟨0, pos⟩, Hyb.avg_comm]
  refine congrArg _ (funext fun sd => Eq.trans (congrArg _ (funext fun b => ?_)) (Hyb.avg_comm ..))
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (Ideal.lock pos f (fun π => encodeString h.x.set j b (.ofNat _ π)) _)
  simp only [shut_first g pos, add_right_comm _ (maskOf g h.x.τ j b)]
  exact Ideal.z pos f' h.y fun x => Φ (joined g S h sd _ (x + maskOf g h.x.τ j b))
end Graupel.Proof.Up.Held
