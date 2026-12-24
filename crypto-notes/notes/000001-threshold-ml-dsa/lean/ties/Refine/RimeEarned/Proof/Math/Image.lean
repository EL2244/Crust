import Refine.RimeEarned.Proof.Math.Names
import Fips204.Proof.Transform
/-! # Images of offsets, on the specification alone -/
noncomputable section
namespace Refine.RimeEarned.Images
open Classical Finset Rust Fips204 RimeCapped
open RimeCapped.Group (rot)

theorem rot_low (a : Rq) (e k : Fin 256) : rot a e k = if e ≤ k then a.get (k - e) else -a.get (k - e) := by
  have := e.2; have := k.2
  unfold rot
  by_cases c : e ≤ k
  · have c' : e.val ≤ k.val := c
    have s : (k.val + 512 - e.val) % 512 = (k - e).val := by rw [Fin.sub_val_of_le c]; omega
    simp only [s]
    rw [if_pos (k - e).2, if_pos c, getElem!_pos a _ (k - e).2]; rfl
  · have c' : ¬ e.val ≤ k.val := c
    have s : (k.val + 512 - e.val) % 512 = (k - e).val + 256 := by rw [Fin.val_sub]; omega
    simp only [s]
    rw [if_neg (by omega), if_neg c, Nat.add_sub_cancel, getElem!_pos a _ (k - e).2]; rfl
theorem rot_high (a : Rq) {e i : ℕ} (h : 256 ≤ e) (he : e < 512) (hi : i < 256) : rot a e i = -rot a (e - 256) i := by
  unfold rot
  dsimp only
  split_ifs with c d d
  · omega
  · rw [neg_neg, show (i + 512 - (e - 256)) % 512 - 256 = (i + 512 - e) % 512 by omega]
  · rw [show (i + 512 - (e - 256)) % 512 = (i + 512 - e) % 512 - 256 by omega]
  · omega
theorem rot_single (a : Rq) (e k : Fin 256) : mul1 a.get (Pi.single e 1) k = rot a e k := by
  rw [rot_low, mul1, sum_eq_single e (fun b _ hb => by simp [hb]) (by simp)]
  simp
theorem mul1_assoc (a b c : Fin 256 → Fq) : mul1 a (mul1 b c) = mul1 (mul1 a b) c :=
  Ntt.ntt_injective (by simp only [ntt_mul1, mul_assoc])
theorem mul1_add (a b c : Fin 256 → Fq) (k) : mul1 a (fun e => b e + c e) k = mul1 a b k + mul1 a c k := by
  simp only [mul1, mul_add, sum_add_distrib]
theorem mul1_neg (a b : Fin 256 → Fq) (k) : mul1 a (fun e => -b e) k = -mul1 a b k := by
  simp only [mul1, mul_neg, sum_neg_distrib]
theorem mul1_zero (a : Fin 256 → Fq) (k) : mul1 a (fun _ => 0) k = 0 := by
  simp only [mul1, mul_zero, sum_const_zero]
/-- A product with a turned polynomial is the turned product. -/
theorem rot_product (a v : Rq) {t : ℕ} (ht : t < 512) (i : Fin 256) :
    mul1 a.get (fun k => rot v t k) i = rot (ringProduct a v) t i := by
  have low (e : Fin 256) : mul1 a.get (fun k => rot v e k) i = rot (ringProduct a v) e i := by
    rw [← rot_single, ringProduct_get, ← mul1_assoc]
    exact congrFun (congrArg _ (funext fun k => (rot_single v e k).symm)) i
  by_cases c : t < 256
  · exact low ⟨t, c⟩
  · rw [rot_high _ (by omega) ht i.2, ← low ⟨t - 256, by omega⟩, ← mul1_neg]
    exact congrFun (congrArg _ (funext fun k => rot_high v (by omega) ht k.2)) i

variable {P : Params}
theorem times_get (A : Matrix P) (v : ℕ → ℤ) {r : ℕ} (hr : r < P.k) (i : Fin 256) :
    (A.times v)[r]!.get i = ∑ j ∈ range P.l, mul1 (intt (A[r]!)[j]!).get (fun e => (v (256 * j + e) : Fq)) i := by
  rw [getElem!_pos (A.times v) r hr, getElem!_pos A r hr, ← Fin.sum_univ_eq_sum_range
    (fun j => mul1 (intt (A[r])[j]!).get (fun e => (v (256 * j + e) : Fq)) i)]
  show (A.times v)[r][i.val] = _
  rw [Matrix.times, matrixVectorNTT_intt, matrixVector, Vector.getElem_map, Vector.getElem_ofFn]
  refine sum_congr rfl fun j _ => (congrFun (ringProduct_get _ _) i).trans ?_
  congr 1
  · rw [getElem!_pos A[r] j.val j.2]; simp [untransform]
  · funext e
    show ((modq (polys P.l v))[j.val])[e.val] = _
    simp [modq, toRq, polys]
/-- The first 256 values of u as a polynomial mod q. -/
def poly (u : ℕ → ℤ) : Rq := .ofFn fun i => (u i : Fq)
theorem poly_get (u : ℕ → ℤ) : (poly u).get = fun i : Fin 256 => (u i : Fq) := funext fun _ => Vector.getElem_ofFn ..
theorem times_first (A : Matrix P) (hl : 0 < P.l) (u : ℕ → ℤ) {r : ℕ} (hr : r < P.k) :
    (A.times fun i => if i < 256 then u i else 0)[r]! = ringProduct (intt (A[r]!)[0]!) (poly u) := by
  refine get_ext (funext fun i => ?_)
  rw [times_get _ _ hr, sum_eq_single 0 (fun j _ hj => ?_) (fun c => absurd (mem_range.2 hl) c), ringProduct_get, poly_get]
  · congr 2; funext e; simp
  · rw [← mul1_zero (intt (A[r]!)[j]!).get i]
    congr 1; funext e
    rw [if_neg (by omega), Int.cast_zero]
theorem times_lift (A : Matrix P) (hl : 1 < P.l) (u : ℕ → ℤ) {b r : ℕ} (hb : b < 256) (hr : r < P.k) (i : Fin 256) :
    (A.times (RimeCappedLevers.File.lift u b))[r]!.get i =
      mul1 (intt (A[r]!)[0]!).get (fun e => (u e : Fq)) i + rot (intt (A[r]!)[1]!) b i := by
  rw [times_get _ _ hr, sum_eq_add 0 1 (by decide) (fun j _ hj => ?_) (fun c => absurd (mem_range.2 (by omega)) c)
    (fun c => absurd (mem_range.2 hl) c), ← rot_single _ ⟨b, hb⟩]
  · congr 2
    · funext e; simp [RimeCappedLevers.File.lift]
    · funext e
      have := e.2
      rw [RimeCappedLevers.File.lift, if_neg (by simp), Pi.single_apply]
      simp [Fin.ext_iff]
  · rw [← mul1_zero (intt (A[r]!)[j]!).get i]
    congr 1; funext e
    rw [RimeCappedLevers.File.lift, if_neg (by omega), if_neg (by omega), Int.cast_zero]
theorem image_lt (F : File) (g u p) : F.image g u p < q := by
  have := Int.emod_lt_of_pos ((entries (g.A.times u) p : ℤ) - F.high p) (show (0 : ℤ) < q by decide)
  have hq : 0 < q := by decide
  unfold File.image; omega
theorem image_cast (F : File) (g : Group) (u p) :
    (F.image g u p : Fq) = (g.A.times u)[p / 256]!.get ⟨p % 256, Nat.mod_lt _ (by norm_num)⟩ - F.high p := by
  have : NeZero q := ⟨by decide⟩
  rw [File.image, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), ZMod.intCast_mod, Int.cast_sub,
    Int.cast_natCast, entries, ZMod.natCast_zmod_val, getElem!_pos _ (p % 256) (by omega)]
  rfl
theorem turned_cast (F : File) (t : ℕ) (i : ℕ) : (F.turned t i : Fq) = rot (poly F.v0) t i := by
  unfold RimeCappedLevers.File.turned rot
  dsimp only
  split_ifs with c
  · rw [getElem!_pos (poly F.v0) _ c, poly, Vector.getElem_ofFn]
  · rw [getElem!_pos (poly F.v0) _ (by omega), poly, Vector.getElem_ofFn, Int.cast_neg]
theorem off_image (F : File) (g : Group) (hl : 1 < g.ρ.l) (e : ℕ) (he : e < 65536) (base) {p} (hp : p < g.ρ.nP) :
    ((F.off g e base).2 p : Fq) = F.image g (RimeCappedLevers.File.lift (F.centred g (e / 512) base) (e / 512)) p +
      rot (g.A.times fun i => if i < 256 then F.v0 i else 0)[p / 256]! (e % 512) (p % 256) := by
  show (F.image g _ p : Fq) = _
  have hr : p / 256 < g.ρ.P.k := Nat.div_lt_of_lt_mul hp
  rw [image_cast, image_cast, times_lift _ hl _ (by omega) hr, times_lift _ hl _ (by omega) hr, times_first _ (Nat.zero_lt_of_lt hl) _ hr,
    ← rot_product _ _ (Nat.mod_lt _ (by norm_num)) ⟨p % 256, Nat.mod_lt _ (by norm_num)⟩]
  simp only [Int.cast_add, mul1_add, turned_cast]
  ring
end Refine.RimeEarned.Images
