import Common.Tools.Ring
import Graupel.Proof.TwoUpHeldLaw
import Graupel.Proof.UpHeldMoreLaw
import Graupel.Turns.Count.Proof.Guess
import Graupel.Turns.Whole.Proof.SmudgePlan
/-! Requests to the box of smudging at any modulus: their fit, and their real and ideal answers. -/
open Common.Hop Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up.Tokens.Held
export Graupel.Proof.Two.Up.Held (flooding reads_up val_asked val_listing blinded_real blinded_ideal hop6 listed)
end Graupel.Proof.Two.Up.Tokens.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Lock (each_pmf_map each_pmf_pure each_bind)
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.NoiseDraw (bits)
open Graupel.Proof.Up.Sums (up sum_hon avg_moved summed_ne)
open Graupel.Proof.Up.Held (noise)
open Graupel.Turns (Token places lockLength)
open Graupel.Turns.Whole (ownPlaces weight)
open scoped ENNReal
variable {E : Sign.Engine} {S : Setup E} {T : ℕ} {P : Finset Party} {m : ℕ} {k : SmudgeStep} {n : ℕ} {v : Party → Fin n → ZQ}
  {K : Fin n → ZQ} {r : Fin n → ℝ}

/-- A fit passes to fewer values and to a smaller modulus. -/
theorem Fit.cut {n' : ℕ} (l : n' ≤ n) (hm : m ≤ modulus k) (f : Up.Held.Fit S T P k v K r) :
    Fit S T P m k (fun j i => v j (i.castLE l)) (fun i => K (i.castLE l)) fun i => r (i.castLE l) := by
  obtain ⟨e, he, a⟩ := f
  refine ⟨fun i => e (i.castLE l), le_trans ?_ he, fun i => a _⟩
  refine (sum_le_sum fun i _ => ?_).trans ((sum_map univ (Fin.castLEEmb l) fun i => (modulus k * e i) ^ 2).symm.trans_le
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _))
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hm) 2) (sq_nonneg _)
theorem ask_centred (aims : ∀ d x, EqModOne x ((S.cut d m x).1.1 / m)) (m0 : m ≠ 0) (f : Fit S T P m k v K r) :
    Centred S T P m k v K r (ask S T P m k v K r).centre := by
  have : ∃ c, Centred S T P m k v K r c := by
    obtain ⟨e, he, a⟩ := f
    have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
    refine ⟨fun i => ∑ a, (inputs S P m k v i a).1.1 - m * e i, by simpa only [sub_sub_cancel] using he, fun i => ?_⟩
    have := (EqModOne.sum univ fun b _ => aims (k.draw i) (v (S.hon P b) i)).add (aims_val (K i))
    rw [sum_hon fun j => v j i] at this
    obtain ⟨z, hz⟩ := this.differ (a i)
    refine ⟨z, ?_⟩
    rw [← sum_div, ← eq_sub_iff_add_eq, div_eq_iff m0] at hz
    unfold inputs; linarith
  simp only [ask, dif_pos this]; exact this.choose_spec
theorem ask_fits (h : S.Fits) (aims : ∀ d x, EqModOne x ((S.cut d m x).1.1 / m)) (m0 : m ≠ 0) (t : S.Takes P) (l : S.n ≤ T)
    (f : Fit S T P m k v K r) (z : n ≤ k.size T) : (ask S T P m k v K r).Fits (SmudgeStep.cap T) T :=
  ⟨z, card_pos.2 (h.nonempty t), ((card_le_card sdiff_subset).trans t.card_le).trans
    (by cases k <;> first | exact l | exact h.room.2), (ask_centred aims m0 f).1⟩
theorem real_law (G : (Fin n → ℤ) → ℝ≥0∞) : avg (ask S T P m k v K r).real (fun y => G fun i => (y i).2) =
    avg (each _ fun _ => each n fun i => NoiseDraw.noise (k.draw i)) fun d => G (∑ a, noisy S m k (v (S.hon P a)) (d a)) := by
  simp only [SumRequest.real, ask, shownSum, tableSampler, roundedDraw, each_pmf_map, PMF.map_comp, Hyb.avg_map]
  refine (Hops.Core.Late.mean_each_swap ..).trans (congrArg _ (funext fun d => congrArg G (funext fun i => ?_)))
  rw [Finset.sum_apply]; rfl
theorem val_sought (g : (z : Sign.Top) → z.Ans E) (H : ℕ) (law : (x : SumRequest tableSampler) → PMF x.Value) {c : SmudgeStep → ℕ}
    (f : (ask S T P m k v K r).Fits (SmudgeStep.cap T) T) (l : c k < k.count H) (fin) :
    Hop.val (flooding T g H law) fin (sought S T P m k v K r) c =
      avg (law (ask S T P m k v K r)) fun y => fin (fun i => (y i).2) (update c k (c k + 1)) :=
  (val_map ..).trans (val_asked g H law _ f l _)

def Ideal (N : ℕ) [NeZero N] (η m : ℕ) (k : SmudgeStep) (A : PMF (Fin n → ℤ)) (U : PMF (Fin n → ℝ)) (r : Fin n → ℝ) : Prop :=
  ∃ z : Fin n → ℤ, ∀ G, avg A G = avg U fun u => avg (each n fun i =>
    idealSum N (k.draw i) (NoiseDraw.deviation (k.draw i)) η (m * r i - u i + (m * z i : ℤ))) G
theorem ideal_law {v : (Party → S.Share) → Party → Fin n → ZQ} {f off} (aims : ∀ d x, EqModOne x ((S.cut d m x).1.1 / m)) (m0 : m ≠ 0)
    (fit : Fit S T P m k (v f) (missing S P v off) r) (N : ℕ) [NeZero N] : Ideal N #(P \ S.bad) m k
    (((ask S T P m k (v f) (missing S P v off) r).ideal N).map fun y i => (y i).2) (known S P m k v off) r := by
  choose z hz using (ask_centred aims m0 fit).2
  refine ⟨z, fun G => (Hyb.avg_map ..).trans ?_⟩
  simp only [SumRequest.ideal, coined, known, each_bind, each_pmf_map, Hyb.avg_map, Hyb.avg_bind']
  refine congrArg _ (funext fun e => congrArg (avg · G) (congrArg _ (funext fun i => congrArg _ ?_)))
  refine (congrArg (· + _) (hz i)).trans ?_
  have (a b c d : ℝ) : a - b + c + d = a - (b - d) + c := by ring
  rw [Int.cast_mul, Int.cast_natCast]; exact this ..
theorem Ideal.old {N η : ℕ} [NeZero N] {A : PMF (Fin n → ℤ)} {U r} (k) (f : Ideal N η (modulus k) k A U r) :
    Proof.Up.Held.Ideal N η k A U r := f
theorem lift_add {p D : ℕ} [NeZero p] (y : ZMod p) (w u z : ℤ) :
    ((D * y.val : ℕ) : ZMod (p * D)) + ((u + (D * w + (p * D : ℕ) * z) : ℤ) : ZMod (p * D)) =
      ((D * (y + w).val : ℕ) : ZMod (p * D)) + (u : ZMod (p * D)) := by
  have e : (((y + (w : ZMod p)).val : ℤ) : ZMod p) = (y.val + w : ℤ) := by simp
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 e
  have e' : ((y + (w : ZMod p)).val : ℤ) = y.val + w - p * j := by linarith
  have m : ((p * D : ℕ) : ZMod (p * D)) = 0 := ZMod.natCast_self _
  rw [← Int.cast_natCast (D * (y + (w : ZMod p)).val), Nat.cast_mul D (y + (w : ZMod p)).val, e']
  push_cast at m ⊢
  linear_combination (z + j) * m
theorem Ideal.z {N η : ℕ} [NeZero N] (pos : 0 < η) {g : Fin 9} {A : PMF (Vec 5 ℤ)} {U} {w : Vec 5 ℤ}
    (f : Ideal N η (q * 2 ^ g.val) .response A U fun i => w i / q) (y : Vec 5 Fq) (G : Responses → ℝ≥0∞) :
    avg A (fun z => G (raisedAt g y + fineAt g z)) = avg (noise η U) fun z => G (raisedAt g (y + modq w) + fineAt g z) := by
  obtain ⟨z, h⟩ := f
  refine (h _).trans (Eq.trans (congrArg _ (funext fun u => ?_)) (Hyb.avg_bind' ..).symm)
  refine (avg_moved _ _ (fun i => (2 ^ g.val : ℕ) * w i + (q * 2 ^ g.val : ℕ) * z i) (fun i => ?_) _).trans
    (congrArg _ (funext fun u => congrArg G ?_))
  · rw [show SmudgeStep.response.draw i = .two from rfl, idealSum, if_neg nofun, Flood.gauss_add (summed_ne _ pos)]
    have : (q : ℝ) ≠ 0 := by norm_num
    congr 1; generalize q = p at this ⊢; push_cast; field_simp; ring
  · simp only [raisedAt, fineAt, ← Pi.single_add]
    exact congrArg _ (funext fun i => lift_add (y i) (w i) (u i) (z i))

/-- The draw of all tokens, with that of party j apart. -/
theorem lot_apart {B : Finset Party} {j : Party} (h : j ∈ B) (G : Token T → (Party → Token T) → ℝ≥0∞) :
    avg (lot T B) (fun tk => G (tk j) (update tk j 0)) = avg (unif (Token T)) fun a => avg (lot T (B.erase j)) (G a) := by
  have one (B : Finset Party) : lot T B = (unif (Party → Token T)).map fun tk i => if i ∈ B then tk i else 0 := by
    rw [Lock.unif_each, ← each_pmf_map _ fun i a => if i ∈ B then a else 0]
    refine congrArg _ (funext fun i => ?_)
    split_ifs
    exacts [(PMF.map_id _).symm, (PMF.map_const ..).symm]
  simp only [one, Hyb.avg_map]
  rw [← Hyb.avg_update (d := inferInstance) j]
  refine congrArg _ (funext fun a => congrArg _ (funext fun tk => congrArg₂ G (by simp [h]) (funext fun i => ?_)))
  by_cases e : i = j <;> simp [e]
theorem val_lot {Q σ : Type} {V : Q → Type} (H : (x : Q) → σ → PMF (V x × σ)) (B : Finset Party) (fin s) :
    Hop.val H fin (each 128 fun j => if j ∈ B then sample (unif (Token T)) else pure 0) s = avg (lot T B) (fin · s) := by
  have all : ∀ (n : ℕ) (f : Fin n → Prog Q V (Token T)) (p : Fin n → PMF (Token T)) (fin : (Fin n → Token T) → σ → ℝ≥0∞),
      (∀ i fin, Hop.val H fin (f i) s = avg (p i) (fin · s)) → Hop.val H fin (each n f) s = avg (each n p) (fin · s) := fun n => by
    induction n with
    | zero => exact fun _ _ fin _ => (val_pure ..).trans (avg_pure _ (fin · s)).symm
    | succ n ih =>
      intro f p fin h
      simp only [Lock.each_cons, Hyb.avg_bind', Hyb.avg_map]
      simp only [each, val_bind, val_pure, h, ih _ _ _ fun i => h i.succ]
  refine all _ _ _ _ fun i fin => ?_
  split_ifs
  exacts [val_sample .., (val_pure ..).trans (avg_pure _ (fin · s)).symm]
theorem own_past {j : Party} (h : j ∈ P) (tk : Token #P) {π : ℕ} (e : lockLength #P ≤ π) : ownPlaces P j tk π = 0 := by
  have : #{i ∈ P | i < j} + 1 ≤ #P := card_lt_card (filter_ssubset.2 ⟨j, h, lt_irrefl j⟩)
  have := Nat.mul_le_mul_left (places #P) this
  refine dif_neg ?_
  unfold lockLength at e
  rw [Nat.mul_add] at this
  omega
/-- The honest members' weights times the values that vanish at the corrupt parties add up to 1. -/
theorem weights_away {B : Finset Party} (h : #B < #P) : ∑ j ∈ P \ B, weight P j * away B j = 1 := by
  have : Fact q.Prime := ⟨by norm_num⟩
  let x (j : Party) : Fq := (j.val + 1 : ℕ)
  have small (j : Party) : (x j).val = j.val + 1 := ZMod.val_cast_of_lt (by have := j.2; unfold q; omega)
  have inj : Injective x := fun a b e => Fin.ext (by have := congrArg ZMod.val e; rw [small, small] at this; omega)
  have ne (j) : x j ≠ 0 := fun e => by have := small j; rw [e, ZMod.val_zero] at this; omega
  let p : Polynomial Fq := ∏ k ∈ B, (1 - Polynomial.X * Polynomial.C (x k)⁻¹)
  have ev (j) : p.eval (x j) = away B j := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    rfl
  have deg : p.degree < #P := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.2 (lt_of_le_of_lt ?_ h))
    refine (Polynomial.natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans_eq (by simp))
    exact (Polynomial.natDegree_sub_le ..).trans (max_le (by simp) ((Polynomial.natDegree_mul_C_le ..).trans Polynomial.natDegree_X_le))
  have := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (s := P) inj.injOn deg)
  rw [show p.eval 0 = 1 by simp [p, Polynomial.eval_prod], Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at this
  refine Eq.trans ?_ ((sum_subset (sdiff_subset (s := P) (t := B)) fun j _ hj => ?_).trans this.symm)
  · refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, ev, mul_comm, Lagrange.basis, Polynomial.eval_prod]
    refine congrArg _ (prod_congr rfl fun k _ => ?_)
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
    rw [← neg_sub (x k), inv_neg, neg_mul_neg, mul_comm]
  · have b : j ∈ B := by simp_all
    rw [Polynomial.eval_mul, Polynomial.eval_C, ev, away, prod_eq_zero b (by rw [mul_inv_cancel₀ (ne j), sub_self]), zero_mul]
end Graupel.Proof.Two.Up.Tokens.Held
