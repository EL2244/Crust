import Aggregate.Inner.Proof.RingCheckBase.BAlg
import Aggregate.Inner.Proof.RingCheckBase.Num
import Aggregate.Inner.Statement.RingCheck
open Aggregate.Iop.Decode Aggregate.Iop.Inner.FrontProof

open Finset Polynomial
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt
open Aggregate.Iop.Inner.FrontProof hiding coef gv tv Phi rhs mix mk
open scoped Classical

namespace Aggregate.Iop.Mod.FrontA

variable {s : Shape} {F : Type} [CommRing F]

theorem eleven_le (hw : 0 < s.w) : 11 ≤ s.g * s.w := by
  have h1 := Nat.div_add_mod (10 + s.w) s.w
  have h2 := Nat.mod_lt (10 + s.w) hw
  unfold Shape.g
  rw [Nat.mul_comm]
  omega

theorem place_mod {γ : ℕ} (hγ : γ < s.g) (c : ℕ) : (γ + s.g * c) % s.g = γ := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hγ]

theorem place_div {γ : ℕ} (hγ : γ < s.g) (c : ℕ) : (γ + s.g * c) / s.g = c := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hγ, Nat.zero_add]

theorem sum_digits {M : Type} [AddCommMonoid M] (hw : 0 < s.w) (G : ℕ → M) :
    ∑ i ∈ range 11, G i =
      ∑ γ ∈ range s.g, ∑ c ∈ range s.w, if γ + s.g * c < 11 then G (γ + s.g * c) else 0 := by
  have h : ∑ i ∈ range 11, G i = ∑ i ∈ range (s.g * s.w), if i < 11 then G i else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    have := eleven_le hw
    simp only [mem_range, mem_filter]
    omega
  rw [h, sum_blocks, sum_comm]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun c _ => by rw [Nat.add_comm]

theorem sum_elems (hw : 0 < s.w) (wR : F) (Y : ℕ → ℕ → F) :
    ∑ ρ ∈ range s.E, wR ^ (7 + ρ) * Y (s.group ρ) (s.row ρ) =
      ∑ γ ∈ range s.g, ∑ t ∈ range (s.k + s.w), weight s wR γ t * Y γ t := by
  have h1 : ∑ ρ ∈ range (s.g * s.k), wR ^ (7 + ρ) * Y (s.group ρ) (s.row ρ) =
      ∑ γ ∈ range s.g, ∑ t ∈ range s.k, weight s wR γ t * Y γ t := by
    rw [Nat.mul_comm, sum_blocks]
    refine sum_congr rfl fun γ hγ => sum_congr rfl fun t ht => ?_
    have hγ' := mem_range.1 hγ
    have ht' := mem_range.1 ht
    have hlt : s.k * γ + t < s.g * s.k := by nlinarith
    rw [Shape.group, Shape.row, if_pos hlt, if_pos hlt, weight, if_pos ht',
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht', Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht']
  have h2 : ∑ i ∈ range 11, wR ^ (7 + (s.g * s.k + i)) *
      Y (s.group (s.g * s.k + i)) (s.row (s.g * s.k + i)) =
      ∑ γ ∈ range s.g, ∑ c ∈ range s.w, weight s wR γ (s.k + c) * Y γ (s.k + c) := by
    rw [sum_digits hw]
    refine sum_congr rfl fun γ hγ => sum_congr rfl fun c _ => ?_
    have hγ' := mem_range.1 hγ
    rw [weight, if_neg (show ¬ s.k + c < s.k by omega), Nat.add_sub_cancel_left]
    split_ifs with h
    · rw [Shape.group, Shape.row, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left,
        place_mod hγ', place_div hγ']
    · rw [zero_mul]
  rw [Shape.E, sum_range_add, h1, h2, ← sum_add_distrib]
  exact sum_congr rfl fun γ _ => (sum_range_add _ _ _).symm

theorem regroup (hw : 0 < s.w) (wR : F) (X : ℕ → ℕ → F) (D : ℕ → F) (hD : ∀ i, 11 ≤ i → D i = 0) :
    ∑ i ∈ range 11, (∑ t ∈ range (s.k + s.w), weight s wR (i % s.g) t * X t (i / s.g)) * D i =
      ∑ ρ ∈ range s.E, wR ^ (7 + ρ) *
        ∑ c ∈ range s.w, X (s.row ρ) c * D (s.group ρ + s.g * c) := by
  rw [sum_elems hw wR fun γ t => ∑ c ∈ range s.w, X t c * D (γ + s.g * c), sum_digits hw]
  refine sum_congr rfl fun γ hγ => ?_
  have hγ' := mem_range.1 hγ
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [place_mod hγ', place_div hγ', sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · rw [hD _ (by omega)]
    simp

theorem sum_parity {M : Type} [AddCommMonoid M] (H : ℕ → M) (E : ℕ) :
    ∑ ρ ∈ range E, H ρ =
      ∑ x ∈ range ((E + 1) / 2), H (2 * x) + ∑ x ∈ range (E / 2), H (2 * x + 1) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd' E with ⟨a, rfl | rfl⟩
    · rw [show (2 * a + 1) / 2 = a by omega, show (2 * a + 1 + 1) / 2 = a + 1 by omega,
        show 2 * a / 2 = a by omega, sum_range_succ]
      abel
    · rw [show (2 * a + 1 + 1) / 2 = a + 1 by omega, show (2 * a + 1 + 1 + 1) / 2 = a + 1 by omega,
        show (2 * a + 1) / 2 = a by omega, sum_range_succ (n := a) (f := fun x => H (2 * x + 1))]
      abel

theorem valueAt_eq (r : F) (f : ℕ → ℤ) : valueAt r f = ev f r := rfl

theorem ringAt_eq (i32 wR r : F) (L : ℕ → BitVec 64) (R : ℕ → ℕ → ℤ) (σ : ℤ) :
    ringAt i32 wR r L R σ = ringT L R σ i32 wR r := by
  have h : ∀ m, (fun u => Z L m u - 524091 * σ) = zc L σ m := fun m => funext fun u => by
    unfold zc; ring
  unfold ringAt ringT
  simp only [h, valueAt_eq]
  rfl

def digestD (s : Shape) (n : ℕ) (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (ρ u : ℕ) : ℤ :=
  ∑ j ∈ range (2 ^ n), s.dot (fun t c => Rs j (37 + s.w * t + c)) (digit (blk (T j)))
    (s.group ρ) (s.row ρ) u - held (blk (T (ρ / 2))) ρ u

def coef (s : Shape) (n m : ℕ) (on i32 wR : F) (tf : ℕ → F) (T : ℕ → ℕ → BitVec 64)
    (Rs : ℕ → ℕ → ℕ → ℤ) (u : ℕ) : F :=
  on * ∑ j ∈ range (2 ^ n), eqZ n tf j * ∑ k ∈ range 7,
      wR ^ k * ringD (blk (T j)) (Rs j) (if j < m then 1 else 0) i32 k u +
    ∑ ρ ∈ range s.E, wR ^ (7 + ρ) * (digestD s n T Rs ρ u : F)

theorem ev_digit_high (L : ℕ → BitVec 64) (r : F) (i : ℕ) (hi : 11 ≤ i) :
    ev (digit L i) r = 0 :=
  sum_eq_zero fun u _ => by
    rw [digit, if_neg (by omega), if_neg (by omega), if_neg (by omega), Int.cast_zero, zero_mul]

theorem red_numerator (hw : 0 < s.w) (n m : ℕ) (on i32 wR : F) (tf : ℕ → F)
    (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) :
    Red (numerator s n m on i32 wR tf T Rs) (coef s n m on i32 wR tf T Rs) := by
  have A := (Red.sum (range (2 ^ n)) fun j _ => (red_ringT (blk (T j)) (Rs j)
    (if j < m then 1 else 0) i32 wR).smul (eqZ n tf j)).smul on
  have B := Red.sum (range s.E) fun ρ _ => ((Red.sum (range (2 ^ n)) fun j _ =>
    Red.sum (range s.w) fun c _ => Red.mulX (F := F) (Rs j (37 + s.w * s.row ρ + c))
      (digit (blk (T j)) (s.group ρ + s.g * c))).sub
      (red_ev (held (blk (T (ρ / 2))) ρ))).smul (wR ^ (7 + ρ))
  refine (A.add B).congr (fun r => ?_) (fun u _ => ?_)
  · unfold numerator factorAt
    simp only [ringAt_eq, valueAt_eq]
    rw [sum_congr rfl fun j _ => regroup hw wR (fun t c => ev (Rs j (37 + s.w * t + c)) r)
      (fun i => ev (digit (blk (T j)) i) r) (ev_digit_high _ r), sum_comm, add_sub_assoc,
      ← sum_sub_distrib]
    refine congrArg _ (sum_congr rfl fun ρ _ => ?_)
    rw [← mul_sum, mul_sub]
  · unfold coef digestD Shape.dot
    push_cast
    rfl

def rhs (s : Shape) (V : ValsA F) (n m : ℕ) (on i32 : F) (T : ℕ → ℕ → BitVec 64) : F :=
  ∑ l ∈ range 64, V.r ^ l * ∑ x ∈ range 19, ws s V n on i32 x * V.ls n T x l +
    V.et n on * (V.wR ^ 6 * V.v 17 - (∑ j ∈ range m, eqZ n V.xs j) * (∑ u ∈ range 256, V.r ^ u) *
      (524091 * ∑ p ∈ range 5, V.v (11 + p) + ∑ k ∈ range 6, V.wR ^ k * i32))

def gv (s : Shape) (wR r : F) (E : ℕ → F) (v : ℕ) : F :=
  if v < 11 then ∑ t ∈ range (s.k + s.w), weight s wR (v % s.g) t * E (37 + s.w * t + v / s.g)
  else FrontProof.gv wR r E v

theorem gv_high (wR r : F) (E : ℕ → F) {v : ℕ} (hv : 11 ≤ v) :
    gv s wR r E v = FrontProof.gv wR r E v := if_neg (by omega)

theorem wc_sum (hw : 0 < s.w) (V : ValsA F) (E : ℕ → F) :
    ∑ x ∈ range (37 + (s.k + s.w) * s.w), wc s V x * E x =
      ∑ v ∈ range 18, V.phi ^ v * gv s V.wR V.r E v := by
  have a1 : ∑ c ∈ range 37, V.wc c * E c =
      ∑ v ∈ range 7, V.phi ^ (11 + v) * FrontProof.gv V.wR V.r E (11 + v) := by
    simp [sum_range_succ, ValsA.wc, FrontProof.gv]
    ring
  have a2 : ∑ y ∈ range ((s.k + s.w) * s.w), wc s V (37 + y) * E (37 + y) =
      ∑ v ∈ range 11, V.phi ^ v * gv s V.wR V.r E v := by
    rw [Nat.mul_comm, sum_blocks, sum_digits hw]
    have e : ∀ t, ∀ c ∈ range s.w, wc s V (37 + (s.w * t + c)) * E (37 + (s.w * t + c)) =
        ∑ γ ∈ range s.g, if γ + s.g * c < 11 then
          V.phi ^ (γ + s.g * c) * (weight s V.wR γ t * E (37 + s.w * t + c)) else 0 := by
      intro t c hc
      have hc' := mem_range.1 hc
      rw [wc, if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_add_mod, Nat.mod_eq_of_lt hc',
        Nat.mul_add_div hw, Nat.div_eq_of_lt hc', Nat.add_zero, sum_mul, Nat.add_assoc]
      refine sum_congr rfl fun γ _ => ?_
      simp only
      split_ifs <;> ring
    rw [sum_congr rfl fun t _ => sum_congr rfl (e t), sum_congr rfl fun t _ => sum_comm, sum_comm]
    refine sum_congr rfl fun γ hγ => ?_
    have hγ' := mem_range.1 hγ
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [gv, if_pos h, place_mod hγ', place_div hγ', mul_sum]
    · exact sum_const_zero
  have a0 : ∑ x ∈ range 37, wc s V x * E x = ∑ c ∈ range 37, V.wc c * E c :=
    sum_congr rfl fun x hx => by rw [wc, if_pos (mem_range.1 hx)]
  rw [sum_range_add, a2, show range 18 = range (11 + 7) from rfl, sum_range_add, add_comm, a0, a1]
  exact congrArg _ (sum_congr rfl fun v _ => by rw [gv_high _ _ _ (Nat.le_add_right _ _)])

def tv (s : Shape) (n : ℕ) (Rs : ℕ → ℕ → ℕ → ℤ) (wR r : F) (p : ℕ → F) (v : ℕ) : F :=
  ∑ j ∈ range (2 ^ n), eqZ n p j * gv s wR r (fun c => ev (Rs j c) r) v

def Phi (s : Shape) (n m : ℕ) (on i32 : F) (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : F)
    (tf : ℕ → F) (r : F) (p : ℕ → F) : F := rhs s (FrontProof.mk wR tf r p (tv s n Rs wR r p)) n m on i32 T

theorem deg_tv (n : ℕ) (Rs : ℕ → ℕ → ℕ → ℤ) (wR r : F) (v : ℕ) :
    Deg 1 (fun p => tv s n Rs wR r p v) := Deg.sum _ fun j _ => (Deg.eqZ n j).mul_const _

theorem deg_Phi {n m e : ℕ} {on i32 : F} (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : F)
    (tf : ℕ → F) (r : F) (he : e = 1 ∨ on = 0) : Deg (e + 2) (Phi s n m on i32 T Rs wR tf r) := by
  have het : Deg e (fun p => (FrontProof.mk wR tf r p (tv s n Rs wR r p)).et n on) := by
    rcases he with rfl | rfl
    · have := (Deg.prod_affine n (fun k => 1 - tf k) (fun k => 2 * tf k - 1)).const_mul on
      refine fun p k => (this p k).imp fun h hh => ⟨hh.1, fun y => ?_⟩
      rw [← hh.2]
      exact congrArg (on * ·) (prod_congr rfl fun i _ => by simp only [FrontProof.mk]; ring)
    · simpa [ValsA.et] using Deg.const e (0 : F)
  have hv := deg_tv (s := s) n Rs wR r
  have h1 : Deg 1 (fun p => sw1 s (FrontProof.mk wR tf r p (tv s n Rs wR r p)) n) :=
    Deg.sum _ fun k _ => ((Deg.eqZ n k).mul_const (r ^ (64 * 0))).const_mul (wR ^ (7 + 2 * k))
  have h2 : Deg 1 (fun p => sw2 s (FrontProof.mk wR tf r p (tv s n Rs wR r p)) n) :=
    Deg.sum _ fun k _ => ((Deg.eqZ n k).mul_const (r ^ (64 * 0))).const_mul (wR ^ (7 + (2 * k + 1)))
  have hsl : ∀ i, Deg 1 (fun p => sl s (FrontProof.mk wR tf r p (tv s n Rs wR r p)) n i) := fun i => by
    rcases i with _ | _ | _ | _ | _ | i
    exacts [h1, h1.const_mul _, h1.const_mul _, h2.const_mul _, h2.const_mul _, Deg.const 1 0]
  have hsh : ∀ i, Deg 1 (fun p => sh s (FrontProof.mk wR tf r p (tv s n Rs wR r p)) n i) := fun i => by
    unfold sh; split
    exacts [h2, (hsl i).const_mul _]
  have up : ∀ {G : (ℕ → F) → F}, Deg 1 G → Deg (e + 1) G := fun h => h.mono (by omega)
  have up' : ∀ {G : (ℕ → F) → F}, Deg e G → Deg (e + 1) G := fun h => h.mono (by omega)
  have hws : ∀ x, Deg (e + 1) (fun p => ws s (FrontProof.mk wR tf r p (tv s n Rs wR r p)) n on i32 x) :=
    fun x => by
    unfold ws
    by_cases h5 : x < 5
    · simp only [if_pos h5]
      exact ((het.mul (hv _)).add (up (hv _))).sub (up (hsl _))
    · by_cases h14 : x < 14
      · simp only [if_neg h5, if_pos h14]
        unfold ValsA.ws
        simp only [if_neg h5]
        split_ifs
        · exact het.mul (hv _)
        · exact up (hv _)
        · exact up' ((het.mul_const (wR ^ (x - 7))).mul_const i32).neg
        · exact up' (het.mul_const (wR ^ 6)).neg
        · omega
      · simp only [if_neg h5, if_neg h14]
        exact (((het.const_mul _).mul (hv _)).add (up (hv _))).sub (up (hsh _))
  have e1 : Phi s n m on i32 T Rs wR tf r = fun p =>
      (∑ x ∈ range 19, ws s (FrontProof.mk wR tf r p (tv s n Rs wR r p)) n on i32 x *
        ∑ j ∈ range (2 ^ n), eqZ n p j * ev (seg (blk (T j)) x) r) +
      (FrontProof.mk wR tf r p (tv s n Rs wR r p)).et n on * (wR ^ 6 * tv s n Rs wR r p 17 -
        (∑ j ∈ range m, eqZ n p j) * (∑ u ∈ range 256, r ^ u) *
        (524091 * ∑ q ∈ range 5, tv s n Rs wR r p (11 + q) + ∑ k ∈ range 6, wR ^ k * i32)) := by
    funext p; unfold Phi rhs; rw [ls_sum]; rfl
  rw [e1]
  refine (Deg.sum _ fun x _ => (hws x).mul (e := 1)
    (Deg.sum _ fun j _ => (Deg.eqZ n j).mul_const _)).add (het.mul (e := 2) ?_)
  exact (((hv 17).const_mul _).mono (by norm_num)).sub
    (((Deg.sum _ fun j _ => Deg.eqZ n j).mul_const _).mul
      (((Deg.sum _ fun q _ => hv _).const_mul _).add (Deg.const 1 _)))

end Aggregate.Iop.Mod.FrontA
