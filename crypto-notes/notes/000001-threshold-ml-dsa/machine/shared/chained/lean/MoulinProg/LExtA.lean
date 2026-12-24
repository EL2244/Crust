import MoulinProg.LPoly
import MoulinProg.LExtCode
/-! Limbs, and the coefficients of products in the extensions. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

theorem le_x_zcomm {R : Type} [Lean.Grind.CommRing R] (a b : R) : a * b = b * a := by grind
/-- lo and hi hold the limbs of 22 bits of the values f, times c. -/
def IsLimbs (lo hi : Vec) (n : Nat) (c : Nat → Nat) (f : Nat → Zp p) : Prop :=
  Is lo n (fun i => (f i).val % 2 ^ 22 * c i) ∧ Is hi n fun i => (f i).val / 2 ^ 22 * c i
theorem split_spec (hp : Md p) {lo hi a : Vec} {n c : Nat} {f : Nat → Zp p} (ha : IsV a n f) (h0 : lo.size = n) (h1 : hi.size = n) (hc : c ≤ 17) :
    j_split.Does O [c] [lo, hi, a] fun _ out => IsLimbs (out 0) (out 1) n (fun _ => c) f := by
  have := hp.lt
  have sa := ha.size
  vc_start
  vc_for Fill lo lo₀ (fun i => (f i).val % 2 ^ 22 * c) i ∧ Fill hi hi₀ (fun i => (f i).val / 2 ^ 22 * c) i
  · exact ⟨Fill.start, Fill.start⟩
  · have := ha.bnd i
    have : rd a i % 2 ^ 22 * c ≤ 2 ^ 22 * 17 := Nat.mul_le_mul (by omega) hc
    have : rd a i / 2 ^ 22 * c ≤ 2 ^ 22 * 17 := Nat.mul_le_mul (by omega) hc
    vc!
    · exact ⟨inv.1.wr (by omega) (by rw [ha.get (by omega)]), inv.2.wr (by omega) (by rw [ha.get (by omega)])⟩
    all_goals omega
  · vc; exact ⟨inv.1.is (by omega), inv.2.is (by omega)⟩
theorem dotl_spec (hp : Md p) {w0 w1 x0 x1 : Vec} {m C : Nat} {c : Nat → Nat} {u f : Nat → Zp p} (hw : IsLimbs w0 w1 m c u)
    (hx : IsLimbs x0 x1 m (fun _ => 1) f) (hc : ∀ k, k < m → c k ≤ C) (hC : C ≤ 17) (hm : m * C ≤ if p = 8380417 then 256 else 272) :
    j_dotl.Does O [p] [w0, w1, x0, x1] fun r _ => r < p ∧ (nat r : Zp p) * sc p = lsum (List.range m) fun k => nat (c k) * u k * f k := by
  have s0 := hw.1.1; have s1 := hw.2.1; have s2 := hx.1.1; have s3 := hx.2.1
  have hm' : m * C ≤ 272 := by split at hm <;> omega
  vc_start; vc
  vc_for t0 ≤ k * C * 2 ^ 44 ∧ t1 ≤ k * C * 2 ^ 45 ∧ t2 ≤ k * C * 15085456 ∧ (p = 8380417 → t0 + t1 * 2 ^ 22 + t2 * 2 ^ 44 ≤ k * C * 2 ^ 46) ∧
    (nat (t0 + t1 * 2 ^ 22 + t2 * 2 ^ 44) : Zp p) = lsum (List.range k) fun k => nat (c k) * u k * f k
  · exact ⟨by omega, by omega, by omega, by omega, rfl⟩
  · have km : k < m := by omega
    have kc : (k + 1) * C ≤ m * C := Nat.mul_le_mul_right _ km
    have ck := hc k km
    have l := limbs (f k).val (u k).val
    obtain ⟨p0, p1, p2, p3, p4⟩ := limb_le hp (val_lt (f k)) (val_lt (u k))
    have e0 := hw.1.2 k km; have e1 := hw.2.2 k km; have e2 := hx.1.2 k km; have e3 := hx.2.2 k km
    simp only [Nat.mul_one] at e2 e3
    have q0 : rd x0 k * rd w0 k = (f k).val % 2 ^ 22 * ((u k).val % 2 ^ 22) * c k := by rw [e0, e2, Nat.mul_assoc]
    have q1 : rd x0 k * rd w1 k = (f k).val % 2 ^ 22 * ((u k).val / 2 ^ 22) * c k := by rw [e1, e2, Nat.mul_assoc]
    have q2 : rd x1 k * rd w0 k = (f k).val / 2 ^ 22 * ((u k).val % 2 ^ 22) * c k := by rw [e0, e3, Nat.mul_assoc]
    have q3 : rd x1 k * rd w1 k = (f k).val / 2 ^ 22 * ((u k).val / 2 ^ 22) * c k := by rw [e1, e3, Nat.mul_assoc]
    have r0 : rd x0 k * rd w0 k ≤ 2 ^ 44 * C := q0 ▸ Nat.mul_le_mul p0 ck
    have r1 : rd x0 k * rd w1 k ≤ 2 ^ 44 * C := q1 ▸ Nat.mul_le_mul p1 ck
    have r2 : rd x1 k * rd w0 k ≤ 2 ^ 44 * C := q2 ▸ Nat.mul_le_mul p2 ck
    have r3 : rd x1 k * rd w1 k ≤ 15085456 * C := q3 ▸ Nat.mul_le_mul p3 ck
    have l' : rd x0 k * rd w0 k + (rd x0 k * rd w1 k + rd x1 k * rd w0 k) * 2 ^ 22 + rd x1 k * rd w1 k * 2 ^ 44 = (f k).val * (u k).val * c k := by
      rw [q0, q1, q2, q3, ← l]; generalize 2 ^ 22 = A; generalize 2 ^ 44 = B; grind
    have r4 : p = 8380417 → (f k).val * (u k).val * c k ≤ 2 ^ 46 * C := fun e => Nat.mul_le_mul (p4 e) ck
    have := hp.lt
    have := val_lt (f k); have := val_lt (u k)
    have : rd w0 k ≤ 2 ^ 22 * 17 := e0 ▸ Nat.mul_le_mul (by omega) (by omega)
    have : rd w1 k ≤ 2 ^ 22 * 17 := e1 ▸ Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨j0, j1, j2, j3, j4⟩ := inv
    clear q0 q1 q2 q3 p0 p1 p2 p3 p4 l e0 e1
    rw [Nat.add_mul] at kc
    vc!
    · rw [Nat.add_mul k 1 C]
      refine ⟨by omega, by omega, by omega, fun e => by have := j3 e; have := r4 e; omega, ?_⟩
      rw [lsum_range_succ, ← j4, show nat (c k) * u k * f k = nat ((f k).val * (u k).val * c k) by
        rw [nat_mul, nat_mul, nat_val, nat_val]; grind, ← nat_add, ← l']
      congr 1; omega
    all_goals omega
  · obtain ⟨j0, j1, j2, j3, j4⟩ := inv
    have k2 : t2 ≤ 11000000000 := by
      clear j4
      by_cases e : p = 8380417
      · have := j3 e; omega
      · rw [if_neg e] at hm; clear j3; omega
    vc_call red_spec O hp _ _ _ (by omega) (by omega) k2 (fun e => by have := j3 e; omega)
    vc
    exact ⟨h_j_red.1, h_j_red.2.trans j4⟩

section
variable {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E}
theorem le_x_shift_coords {z : Zp p} (hZ : X.Z ^ X.dim = X.emb z) (b : Nat → Zp p) {i : Nat} (hi : i < X.dim) :
    X.Z ^ i * X.ofCoords b = X.ofCoords fun k => if i ≤ k then b (k - i) else z * b (X.dim + k - i) := by
  unfold Ext.ofCoords
  have e1 : X.dim = (X.dim - i) + i := by omega
  have e2 : X.dim = i + (X.dim - i) := by omega
  conv => lhs; rw [e1, lsum_range_add]
  conv => rhs; arg 1; rw [e2]
  rw [lsum_range_add, Semiring.left_distrib, ← lsum_mul_left, ← lsum_mul_left, Semiring.add_comm]
  congr 1
  · refine lsum_congr fun k hk => ?_
    have := List.mem_range.1 hk
    have u : X.Z ^ i * X.Z ^ (X.dim - i + k) = X.emb z * X.Z ^ k := by
      rw [← hZ, ← Semiring.pow_add, ← Semiring.pow_add]; congr 1; omega
    beta_goal
    rw [if_neg (by omega), X.hom.mul, show X.dim + k - i = X.dim - i + k by omega]
    grind
  · refine lsum_congr fun k _ => ?_
    beta_goal
    rw [if_pos (by omega), show i + k - i = k by omega, Semiring.pow_add]; grind
theorem le_x_coord_mul {z : Zp p} (hZ : X.Z ^ X.dim = X.emb z) (x y : E) {k : Nat} (hk : k < X.dim) :
    X.coord (x * y) k = lsum (List.range X.dim) fun i => X.coord x i * if i ≤ k then X.coord y (k - i) else z * X.coord y (X.dim + k - i) := by
  have e : x * y = X.ofCoords fun k => lsum (List.range X.dim) fun i =>
      X.coord x i * if i ≤ k then X.coord y (k - i) else z * X.coord y (X.dim + k - i) := by
    rw [X.ofCoords_lsum]
    conv => lhs; rw [← X.span x, ← lsum_mul_right]
    refine lsum_congr fun i hi => ?_
    rw [X.ofCoords_smul, ← le_x_shift_coords hZ _ (List.mem_range.1 hi), X.ofCoords_coord, Semiring.mul_assoc]
  rw [e, X.coord_ofCoords _ k hk]
theorem le_x_lsum_range_rev {R : Type} [Lean.Grind.CommRing R] (n : Nat) (g : Nat → R) :
    lsum (List.range n) g = lsum (List.range n) fun i => g (n - 1 - i) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [lsum_range_succ', lsum_range_succ, ih, Semiring.add_comm]
    congr 1
    · exact lsum_congr fun i hi => by have := List.mem_range.1 hi; congr 1; omega
    · congr 1; omega
theorem ExtOk.pos (hX : ExtOk X) : 0 < X.dim := by obtain ⟨k, h⟩ := hX.pow; rw [h]; exact Nat.two_pow_pos k
theorem ExtOk.le32 (hX : ExtOk X) : X.dim ≤ 32 := by have := hX.le; split at this <;> omega
theorem IsE.size {a : Vec} {x : E} (h : IsE X a x) : a.size = X.dim := h.1
theorem IsE.bnd {a : Vec} {x : E} (h : IsE X a x) : Bnd a p := IsV.bnd h
theorem IsE.cast {a : Vec} {x y : E} (h : IsE X a x) (e : x = y) : IsE X a y := e ▸ h
theorem le_x_coord_emb (hX : ExtOk X) (c : Zp p) {k : Nat} (hk : k < X.dim) : X.coord (X.emb c) k = if k = 0 then c else 0 := by
  have e : X.emb c = X.ofCoords fun k => if k = 0 then c else 0 := by
    unfold Ext.ofCoords
    obtain ⟨d, hd⟩ : ∃ d, X.dim = d + 1 := ⟨X.dim - 1, by have := hX.pos; omega⟩
    rw [hd, lsum_range_succ', lsum_eq_zero fun k _ => by beta_goal; rw [if_neg (by omega), X.hom.zero]; grind]
    beta_goal; rw [if_pos rfl, Semiring.pow_zero]; grind
  rw [e, X.coord_ofCoords _ k hk]
theorem IsE.const (hX : ExtOk X) {r : Nat} {c : Zp p} (h : r = c.val) : IsE X (wr (Lang.zeros X.dim) 0 r) (X.emb c) :=
  ⟨by simp, fun k hk => by
    beta_goal
    rw [le_x_coord_emb hX c hk, rd_wr]
    by_cases e : k = 0
    · rw [if_pos e, if_pos ⟨e, by have := hX.pos; simpa⟩, h]
    · rw [if_neg e, if_neg fun c => e c.1, rd_zeros]; rfl⟩
end
end Threshold.JPf
