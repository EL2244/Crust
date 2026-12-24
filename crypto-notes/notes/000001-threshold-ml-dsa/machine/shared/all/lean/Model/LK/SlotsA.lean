import Model.Sign.Slots
import Model.Sign.Fp
/-! The inverse transform at a root of order 648, in any field. -/
namespace LK.Dft
open Lean.Grind
open Sig (NP sumTo sumTo_congr sumTo_add sumTo_sub sumTo_mul_left sumTo_mul_right sumTo_comm sumTo_single sumTo_const sumTo_eq_zero pow_mul')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
variable {F : Type} [Field F] {ω : F}

def sl (ω : F) (k : Nat) (a : Nat → F) : F := sumTo 256 fun j => ω ^ (k * j) * a j
def lr (ω : F) (val : Nat → F) (m : Nat) : F := (648 : F)⁻¹ * sumTo 648 fun k => ω ^ (k * (648 - m)) * val k
structure Root (ω : F) : Prop where
  one : ω ^ 648 = 1
  ne : ∀ e, 0 < e → e < 648 → ω ^ e ≠ 1
  n0 : (648 : F) ≠ 0
  cast : ((648 : Nat) : F) = 648

theorem Root.mod (h : Root ω) (n : Nat) : ω ^ n = ω ^ (n % 648) := by
  have e : n = 648 * (n / 648) + n % 648 := by omega
  have : ω ^ n = ω ^ (648 * (n / 648) + n % 648) := congrArg _ e
  rw [this, Semiring.pow_add, pow_mul', h.one, Semiring.one_pow, Semiring.one_mul]
theorem Root.congr (h : Root ω) {a b : Nat} (e : a % 648 = b % 648) : ω ^ a = ω ^ b := by
  rw [h.mod a, h.mod b, e]
theorem Root.orth (h : Root ω) (e : Nat) : sumTo 648 (fun k => ω ^ (k * e)) = if e % 648 = 0 then 648 else 0 := by
  have p : ∀ k, ω ^ (k * e) = (ω ^ (e % 648)) ^ k := fun k => by rw [← h.mod, ← pow_mul', Nat.mul_comm]
  rw [sumTo_congr fun k _ => p k]
  split
  · next c =>
    rw [c, Semiring.pow_zero, sumTo_congr (g := fun _ => (1 : F)) fun k _ => Semiring.one_pow k, sumTo_const, h.cast, Semiring.mul_one]
  · next c =>
    have g := Sig.NP.geom (ω ^ (e % 648)) 648
    have o : (ω ^ (e % 648)) ^ 648 = 1 := by rw [← pow_mul', Nat.mul_comm, pow_mul', h.one, Semiring.one_pow]
    have n := h.ne (e % 648) (by omega) (by omega)
    rw [o] at g
    generalize sumTo 648 (fun k => (ω ^ (e % 648)) ^ k) = S at g
    generalize ω ^ (e % 648) = w at g n
    have g' : (w - 1) * S = 0 := by rw [g]; grind
    rcases Field.of_mul_eq_zero g' with x | x
    · exact absurd (by grind) n
    · exact x

theorem Root.term (h : Root ω) {k : Nat} (hk : k < 648) (m i j : Nat) :
    ω ^ (k * (648 - m)) * (ω ^ (k * i) * ω ^ ((648 - k) % 648 * j)) = ω ^ (k * (648 - m + i + 647 * j)) := by
  have a : ω ^ ((648 - k) % 648 * j) = ω ^ (k * (647 * j)) := by
    rw [pow_mul', h.congr (show (648 - k) % 648 % 648 = k * 647 % 648 by omega), ← pow_mul', Nat.mul_assoc]
  rw [a, ← Semiring.pow_add, ← Semiring.pow_add, Nat.mul_add, Nat.mul_add, Nat.add_assoc]

theorem Root.lr_one (h : Root ω) (a c : Nat → F) (m : Nat) :
    lr ω (fun k => sl ω k a * sl ω ((648 - k) % 648) c) m =
      sumTo 256 fun i => a i * sumTo 256 fun j => if (648 - m + i + 647 * j) % 648 = 0 then c j else 0 := by
  unfold lr
  have e : ∀ k, k < 648 → ω ^ (k * (648 - m)) * (sl ω k a * sl ω ((648 - k) % 648) c) =
      sumTo 256 fun i => sumTo 256 fun j => a i * c j * ω ^ (k * (648 - m + i + 647 * j)) := fun k hk => by
    unfold sl
    rw [← sumTo_mul_right, ← sumTo_mul_left]
    refine sumTo_congr fun i _ => ?_
    rw [← sumTo_mul_left, ← sumTo_mul_left]
    refine sumTo_congr fun j _ => ?_
    rw [← h.term hk m i j]
    generalize ω ^ (k * (648 - m)) = x
    generalize ω ^ (k * i) = y
    generalize ω ^ ((648 - k) % 648 * j) = z
    grind
  rw [sumTo_congr e, sumTo_comm, ← sumTo_mul_left]
  refine sumTo_congr fun i _ => ?_
  rw [sumTo_comm, ← sumTo_mul_left, ← sumTo_mul_left]
  refine sumTo_congr fun j _ => ?_
  rw [sumTo_mul_left, h.orth]
  have i0 := Field.mul_inv_cancel h.n0
  generalize (648 : F)⁻¹ = u at i0
  split
  · calc u * (a i * c j * 648) = (648 * u) * (a i * c j) := by grind
      _ = a i * c j := by rw [i0, Semiring.one_mul]
  · grind

theorem lr_sum (n : Nat) (w : Nat → F) (x : Nat → Nat → F) (m : Nat) :
    lr ω (fun k => sumTo n fun b => w b * x b k) m = sumTo n fun b => w b * lr ω (x b) m := by
  unfold lr
  rw [sumTo_congr (g := fun k => sumTo n fun b => w b * (ω ^ (k * (648 - m)) * x b k)) fun k _ => by
    rw [← sumTo_mul_left]; exact sumTo_congr fun b _ => by grind, sumTo_comm, ← sumTo_mul_left]
  refine sumTo_congr fun b _ => ?_
  rw [sumTo_mul_left]; grind

theorem cond (x : Nat) {j : Nat} (hj : j < 256) : (x + 647 * j) % 648 = (x + 648 - j) % 648 := by
  rw [← Nat.add_mod_right, show x + 647 * j + 648 = x + 648 - j + 648 * j by omega, Nat.add_mul_mod_self_left]
theorem pick (c : NP F) {m i : Nat} (hm : m < 256) (hi : i < 256) :
    sumTo 256 (fun j => if (648 - m + i + 647 * j) % 648 = 0 then c.coeff j else 0) -
      sumTo 256 (fun j => if (648 - (m + 392) + i + 647 * j) % 648 = 0 then c.coeff j else 0) = c.conj.f (m - i) := by
  rw [Sig.NP.conj_f]
  by_cases x : m ≤ i
  · rw [sumTo_single 256 (i - m) _ (by omega) fun j hj hne => if_neg (by omega), if_pos (by omega),
      sumTo_eq_zero fun j hj => if_neg (by rw [cond _ hj]; omega), Sig.NP.coeff, show ((i - m : Nat) : Int) = -((m : Int) - i) by omega]
    grind
  · rw [sumTo_single 256 (i + 256 - m) (fun j => if (648 - (m + 392) + i + 647 * j) % 648 = 0 then c.coeff j else 0) (by omega)
        fun j hj hne => if_neg (by omega), if_pos (by omega),
      sumTo_eq_zero fun j hj => if_neg (by rw [cond _ hj]; omega), Sig.NP.coeff, show ((i + 256 - m : Nat) : Int) = -((m : Int) - i) + 256 by omega,
      c.anti]
    grind

theorem Root.main (h : Root ω) (n : Nat) (w : Nat → F) (a c : Nat → NP F) {m : Nat} (hm : m < 256) :
    let val := fun k => sumTo n fun b => w b * sl ω k (a b).coeff * sl ω ((648 - k) % 648) (c b).coeff
    lr ω val m - lr ω val (m + 392) = (sumTo n fun b => NP.C (w b) * (a b * (c b).conj)).coeff m := by
  intro val
  have v : val = fun k => sumTo n fun b => w b * (sl ω k (a b).coeff * sl ω ((648 - k) % 648) (c b).coeff) :=
    funext fun k => sumTo_congr fun b _ => Semiring.mul_assoc _ _ _
  rw [v, lr_sum n w (fun b k => sl ω k (a b).coeff * sl ω ((648 - k) % 648) (c b).coeff),
    lr_sum n w (fun b k => sl ω k (a b).coeff * sl ω ((648 - k) % 648) (c b).coeff), ← sumTo_sub, Sig.NP.coeff, Sig.NP.sumTo_f]
  refine sumTo_congr fun b _ => ?_
  rw [Sig.NP.C_mul_f, Sig.NP.mul_f, h.lr_one, h.lr_one,
    sumTo_congr (g := fun i => (a b).coeff i * sumTo 256 (fun j => if (648 - m + i + 647 * j) % 648 = 0 then (c b).coeff j else 0) -
      (a b).coeff i * sumTo 256 (fun j => if (648 - (m + 392) + i + 647 * j) % 648 = 0 then (c b).coeff j else 0))
      (f := fun i => (a b).f i * (c b).conj.f (m - i)) fun i hi => by rw [← pick (c b) hm hi, Sig.NP.coeff]; grind, sumTo_sub]
  grind
end LK.Dft
