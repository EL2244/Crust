import MoulinProg.LExtA
/-! Contracts for products and powers in the extensions. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

theorem le_x_two_halves {A a b : Vec} {d k : Nat} {f g : Nat → Nat} (ha : Is a d f) (hb : Is b d g) (hA : 2 * d ≤ A.size) (hk : k < d) :
    Is (Lang.slice (Lang.splice (Lang.splice A 0 a) d b) (k + 1) d) d fun i => if k + 1 + i < d then f (k + 1 + i) else g (k + 1 + i - d) := by
  have := ha.1; have := hb.1
  refine ⟨size_slice (by simp; omega), fun i hi => ?_⟩
  beta_goal
  rw [rd_slice, if_pos hi, rd_splice, rd_splice, size_splice]
  split
  · rw [if_neg (by omega), hb.2 _ (by omega)]
  · rw [if_pos (by omega), if_pos (by omega), Nat.sub_zero, ha.2 _ (by omega)]
section
variable (hp : Md p) {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} (hX : ExtOk X) {r a b : Vec} {x y : E}
include hp hX
theorem IsE.add {a' : Vec} (h : IsV a' X.dim fun k => X.coord x k + X.coord y k) : IsE X a' (x + y) :=
  h.congr fun k hk => (X.coord_add x y k hk).symm
theorem IsE.sub {a' : Vec} (h : IsV a' X.dim fun k => X.coord x k - X.coord y k) : IsE X a' (x - y) :=
  h.congr fun k hk => (X.coord_sub x y k hk).symm
theorem IsE.smul {a' : Vec} {c : Zp p} (h : IsV a' X.dim fun k => c * X.coord x k) : IsE X a' (X.emb c * x) :=
  h.congr fun k hk => (X.coord_smul c x k hk).symm
theorem IsE.inj (ha : IsE X a x) (hb : IsE X b y) : a = b ↔ x = y :=
  ⟨fun e => by
    rw [← X.ofCoords_coord x, ← X.ofCoords_coord y]
    exact X.ofCoords_congr fun k hk => val_inj (by rw [← IsV.get ha hk, ← IsV.get hb hk, e]),
   fun e => Is.eq ha (e ▸ hb)⟩
theorem emont_spec (hr : r.size = X.dim) (ha : IsE X a x) (hb : IsE X b (X.emb (sc p) * y)) :
    j_emont.Does O [p] [r, a, b] fun _ out => IsE X (out 0) (x * y) := by
  have := hp.lt; have := hX.pos; have := hX.le32
  have sa := ha.size; have sb := hb.size; have ba := ha.bnd
  have hz : (if p = 8380417 then 5 else 17) ≤ 17 := by split <;> omega
  have zz : (nat (if p = 8380417 then 5 else 17) : Zp p) = if p = 8380417 then 5 else 17 := by
    split <;> rw [nat_cast] <;> rfl
  have hm : X.dim * (if p = 8380417 then 5 else 17) ≤ if p = 8380417 then 256 else 272 := by have := hX.le; split at this <;> simp [*] <;> omega
  vc_start; vc_step 1; subst hd
  vc_for Fill x0 x0₀ (fun i => (X.coord x (X.dim - 1 - i)).val % 2 ^ 22 * 1) i ∧ Fill x1 x1₀ (fun i => (X.coord x (X.dim - 1 - i)).val / 2 ^ 22 * 1) i
  · exact ⟨Fill.start, Fill.start⟩
  · have := ba (X.dim - 1 - i)
    vc!
    · exact ⟨inv.1.wr (by omega) (by rw [IsV.get ha (by omega), Nat.mul_one]), inv.2.wr (by omega) (by rw [IsV.get ha (by omega), Nat.mul_one])⟩
    all_goals omega
  · have L : IsLimbs (Lang.slice x0 0 X.dim) (Lang.slice x1 0 X.dim) X.dim (fun _ => 1) fun i => X.coord x (X.dim - 1 - i) :=
      ⟨⟨size_slice (by omega), fun i hi => by rw [rd_slice, if_pos hi, Nat.zero_add, inv.1.on hi]⟩,
       ⟨size_slice (by omega), fun i hi => by rw [rd_slice, if_pos hi, Nat.zero_add, inv.2.on hi]⟩⟩
    vc_call split_spec O hp hb (by first | exact size_zeros | assumption | (apply size_slice; omega)) (by first | exact size_zeros | assumption | (apply size_slice; omega)) hz
    have S := h_j_split
    vc_call split_spec O hp hb (by first | exact size_zeros | assumption | (apply size_slice; omega)) (by first | exact size_zeros | assumption | (apply size_slice; omega)) (by omega : 1 ≤ 17)
    have S' := h_j_split
    vc_for Fill r r₀ (fun k => (X.coord (x * y) k).val) k
    · exact Fill.start
    · vc_call dotl_spec O hp (c := fun i => if k + 1 + i < X.dim then (if p = 8380417 then 5 else 17) else 1)
        (u := fun i => X.coord (X.emb (sc p) * y) (if k + 1 + i < X.dim then k + 1 + i else k + 1 + i - X.dim))
        ⟨(le_x_two_halves S.1 S'.1 (by simp; omega) hi_k).congr fun i _ => by beta_goal; split <;> rfl,
         (le_x_two_halves S.2 S'.2 (by simp; omega) hi_k).congr fun i _ => by beta_goal; split <;> rfl⟩ L (C := if p = 8380417 then 5 else 17) (fun i _ => by by_cases e : p = 8380417 <;> simp only [e, if_true, if_false] <;> split <;> omega) hz hm
      vc
      refine inv.wr (by omega) (eq_val h_j_dotl.1 (cancel_sc hp ?_))
      rw [h_j_dotl.2, le_x_zcomm _ (sc p), ← X.coord_smul _ _ _ hi_k, show X.emb (sc p) * (x * y) = x * (X.emb (sc p) * y) by grind,
        le_x_coord_mul hX.root _ _ hi_k, le_x_lsum_range_rev]
      refine lsum_congr fun i hi => ?_
      have := List.mem_range.1 hi
      rw [show X.dim - 1 - (X.dim - 1 - i) = i by omega]
      by_cases c : i ≤ k
      · rw [if_pos c, if_neg (by omega), if_neg (by omega), nat_one, show k + 1 + (X.dim - 1 - i) - X.dim = k - i by omega]; grind
      · have u : k + 1 + (X.dim - 1 - i) < X.dim := by omega
        rw [if_neg c, if_pos u, if_pos u, zz, show k + 1 + (X.dim - 1 - i) = X.dim + k - i by omega]; grind
    · vc; exact inv.is (by omega)
theorem eby_spec (ha : IsE X a x) (hb : IsE X b (X.emb (sc p) * y)) : j_eby.Does O [p] [a, b] fun _ out => IsE X (out 0) (x * y) := by
  have := hX.le32; have sa := ha.size
  vc_start; vc
  vc_call emont_spec O hp hX sa ha hb
  vc; exact h_j_emont
theorem emul_spec (hr : r.size = X.dim) (ha : IsE X a x) (hb : IsE X b y) : j_emul.Does O [p] [r, a, b] fun _ out => IsE X (out 0) (x * y) := by
  have z := X.hom.ne_zero (sc_ne hp)
  vc_start
  vc_call emont_spec O hp hX hr ha (y := (X.emb (sc p))⁻¹ * y) (hb.cast (by grind))
  vc_call vup_spec O hp h_j_emont
  vc
  exact (IsE.smul hp hX h_j_vup).cast (by grind)
theorem epow_spec {e : Nat} (hr : r.size = X.dim) (ha : IsE X a x) (he : e < 2 ^ 32) :
    j_epow.Does O [e, p] [r, a] fun _ out => IsE X (out 0) (X.emb (sc p) * x ^ e) := by
  have := hp.lt; have := hX.pos; have := hX.le32; have sa := ha.size
  vc_start; vc_step 1; subst hd
  vc
  vc_call vup_spec O hp ha
  have B := IsE.smul hp hX h_j_vup
  vc
  vc_for IsE X r (X.emb (sc p) * x ^ (e / 2 ^ (32 - i)))
  · rw [hr]
    refine (IsE.const hX (eq_val h_j_up.1 h_j_up.2)).cast ?_
    rw [Nat.div_eq_of_lt he, Semiring.pow_zero, nat_one, zmul_one]; grind
  · have d : e / 2 ^ (32 - i) = e / 2 ^ (31 - i) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
    have d' : 32 - (i + 1) = 31 - i := by omega
    have sr := inv.size
    rw [d']
    vc_split
    · vc
      vc_call eby_spec O hp hX inv inv
      have R := h_j_eby
      vc_split
      · vc_call eby_spec O hp hX R B
        vc
        refine h_j_eby.cast ?_
        rw [show e / 2 ^ (31 - i) = e / 2 ^ (32 - i) + e / 2 ^ (32 - i) + 1 by omega, Semiring.pow_succ, Semiring.pow_add]; grind
      · vc
        refine R.cast ?_
        rw [show e / 2 ^ (31 - i) = e / 2 ^ (32 - i) + e / 2 ^ (32 - i) by omega, Semiring.pow_add]; grind
    · vc
      rwa [show e / 2 ^ (31 - i) = e / 2 ^ (32 - i) by omega]
  · vc; simpa using inv
end
end Threshold.JPf
