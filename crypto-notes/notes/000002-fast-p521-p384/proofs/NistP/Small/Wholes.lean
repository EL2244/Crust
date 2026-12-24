import NistP.Small.Verify
import NistP.Small.Comb
/-! # What the trees over whole multiplications give -/
namespace NistP.Small
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real RTree)
set_option exponentiation.threshold 600
variable [rt : Routines] {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

namespace Expect.Whole
variable {r : Whole}
theorem fn_label : (ideal C R).fn r.label = Routines.fn r.label := by unfold label; split <;> rfl

theorem affine_real (g : r.Gives C) (k : K.Of C R) {m : ℕ} {pt : ℕ → ℕ} {P : C.Point} (m0 : 0 < m) (m1 : m < C.n)
    (hP : if r.point then (∀ i < 3, pt i < C.p) ∧ Rep.jac P (pt 0 : C.F) (pt 1) (pt 2) else P = C.G) (div : Bool) {args} (ea : args = [ones] :: [m] :: if r.point then [[pt 0], [pt 1], [pt 2]] else []) :
    (∀ x ∈ r.needs (S) K div args, (D).pre x.1 x.2) ∧ r.guard (S) K [ones] args = [ones] ∧
      ∃ x y : C.F, IsAff ((m : C.S) • P) x y ∧ r.affine (S) K div args = ([x.val], [y.val]) ∧ r.abscissa (S) K div args = [x.val] ∧
        ∃ a b : ℕ, r.divisor (S) K args = [a] ∧ r.coordinate (S) K args 0 = [b] ∧ ((0 < a ∧ a < C.p) ∧ b < C.p) ∧ (b : C.F) / a = x := by
  obtain ⟨t, u, h, form⟩ := g m pt P m0 m1 hP
  rw [← ea] at h
  have pos := C.p_prime.pos
  have cl (j) (hj : j < 3) : (S).call r.label j args = [t j] := (congrFun (congrFun (congrArg (fun f a j => List.getD (f a) j []) fn_label) args) j).trans (h j hj).1
  have co (j) (hj : j < 3) : r.coordinate (S) K args j = [(u j).val] := by rw [coordinate, cl j hj, k.p, ← (h j hj).2.2, ZMod.val_natCast]; rfl
  have st (j) (hj : j < 3) : set (S) (r.coordinate (S) K args j) = u j := by rw [co j hj, set_real, ZMod.natCast_zmod_val]
  have ov : f (S) (r.inverted (S) K args).1 (r.inverted (S) K args).2 = [(u 2)⁻¹.val] := by
    unfold inverted; rw [co 2 (by decide)]; exact inverse_real k.p _
  have so : set (S) (f (S) (r.inverted (S) K args).1 (r.inverted (S) K args).2) = (u 2)⁻¹ := by rw [ov, set_real, ZMod.natCast_zmod_val]
  obtain ⟨z, x, y, a, af, w, wz, dv, e⟩ : u 2 ≠ 0 ∧ ∃ x y : C.F, IsAff ((m : C.S) • P) x y ∧ r.affine (S) K div args = ([x.val], [y.val]) ∧ ∃ w : C.F, w ≠ 0 ∧ r.divisor (S) K args = [w.val] ∧ u 0 / w = x := by
    simp only [affine, divisor, so, st 0 (by omega), st 1 (by omega), st 2 (by omega)]
    cases hf : r.jac <;> rw [hf] at form <;> simp only [Bool.false_eq_true, if_true, if_false] at form ⊢ <;> obtain ⟨x, y, a, z, e, e'⟩ := form; swap
    · exact ⟨z, x, y, a, Prod.ext (congrArg ([ZMod.val ·]) (by show _ * (_ * _) = x; rw [e]; field_simp)) (congrArg ([ZMod.val ·]) (by show _ * (_ * (_ * _)) = y; rw [e']; field_simp)),
        u 2 * u 2, mul_ne_zero z z, rfl, by rw [e]; field_simp⟩
    · exact ⟨z, x, y, a, Prod.ext (congrArg ([ZMod.val ·]) (by show _ * _ = x; rw [e]; field_simp)) (congrArg ([ZMod.val ·]) (by show _ * _ = y; rw [e']; field_simp)), u 2, z, co 2 (by decide), by rw [e]; field_simp⟩
  have vp {v : C.F} (h : v ≠ 0) : 0 < v.val ∧ v.val < C.p := ⟨(ZMod.val_pos).2 h, ZMod.val_lt _⟩
  have q : (((u 0).val : ℕ) : C.F) / (w.val : ℕ) = x := by rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  refine ⟨?_, ?_, x, y, a, af, ?_, _, _, dv, co 0 (by decide), ⟨vp wz, ZMod.val_lt _⟩, q⟩
  · simp only [needs, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range]
    refine ⟨⟨⟨by unfold label; split <;> simp [ideal, asks], fun j hj => ?_⟩, fun j hj => ?_⟩, ?_, ?_, ?_, nofun⟩
    · rw [cl j hj, k.p]; exact (h j hj).2.1
    · rw [co j hj]; exact ZMod.val_lt _
    · unfold inverted; rw [co 2 (by decide), k.p]; exact ⟨.inr rfl, ZMod.val_lt _⟩
    · rw [ov]; exact ZMod.val_lt _
    · rw [dv, co 0 (by decide)]; exact ⟨vp wz, ZMod.val_lt _⟩
  · rw [guard, co 2 (by decide), k.p]
    exact congrArg ([·]) (if_pos (vp z))
  · unfold abscissa; split
    · rw [dv, co 0 (by decide)]; exact congrArg ([ZMod.val ·]) q
    · rw [af]

theorem key_real (g : r.Gives C) (q : r.point = false) (k : K.Of C R) (div) {d : Bytes} (e : ι 0 = values d) (l : d.length = C.bytes) (v : 0 < beNat d ∧ beNat d < C.n) :
    ∃ x y : C.F, IsAff ((beNat d : C.S) • C.G) x y ∧ (r.key (S) K div).Holds (D) ([0] :: shown (beBytes C.bytes x.val ++ beBytes C.bytes y.val)) := by
  obtain ⟨n, gd, x, y, a, ex, -⟩ := affine_real (ι := ι) g k (pt := fun _ => 0) (P := C.G) v.1 v.2 (by simp [q]) div (args := [[ones], [beNat d]]) (by simp [q])
  have o : ones ≠ 0 := by decide
  refine ⟨x, y, a, ?_⟩
  simp only [key, load_real e (l.trans k.size.symm), all_real, check_real, k.n, v.1, v.2, and_self, if_true, gd, ex, bytes_real, status_real, if_neg o, k.size, num_real]
  exact ⟨by simp only [List.forall_mem_append]; exact ⟨⟨by simp [pre_status, pre_store], opening_real⟩, n⟩, by simp [shown]⟩

theorem shared_real (g : r.Gives C) (q : r.point = true) (k : K.Of C R) (div) {d : Bytes} {a b F : ℕ} {P : C.Point} (e : ι 0 = values d) (l : d.length = C.bytes) (ea : ι 16 = [a]) (eb : ι 17 = [b]) (ef : ι 12 = [F])
    (a1 : a < C.p) (b1 : b < C.p) (f0 : 0 < F) (f1 : F < C.p) (hP : IsAff P (a : C.F) b) (v : 0 < beNat d ∧ beNat d < C.n) :
    ∃ z : C.F, C.EcdhSecret (beNat d) P z ∧ (r.shared (S) K div).Holds (D) ([0] :: shown (beBytes C.bytes z.val)) := by
  have sm := k.small
  have p2 := C.p_lt_two_n
  have nz : (F : C.F) ≠ 0 := fun z => absurd (Nat.le_of_dvd f0 ((ZMod.natCast_eq_zero_iff _ _).1 z)) (by omega)
  let X : C.F := a * (F * F)
  let Y : C.F := b * (F * (F * F))
  obtain ⟨n, gd, x, y, af, -, ex, -⟩ := affine_real (ι := ι) g k (pt := fun | 0 => X.val | 1 => Y.val | _ => F) (P := P) v.1 v.2 (by
    rw [if_pos q]
    exact ⟨fun i hi => by interval_cases i; exacts [ZMod.val_lt _, ZMod.val_lt _, f1], a, b, hP, nz, by simp [X]; ring_nf; simp, by simp [Y]; ring_nf; simp⟩) div
    (args := [[ones], [beNat d], [X.val], [Y.val], [F]]) (by simp [q])
  have o : ones ≠ 0 := by decide
  refine ⟨x, ⟨y, af⟩, ?_⟩
  have ar : (S).get ((S).mul (set (S) [a]) (factor (S)).1) = [X.val] ∧ (S).get ((S).mul (set (S) [b]) (factor (S)).2) = [Y.val] := by simp only [factor, inp_real, ef]; exact ⟨rfl, rfl⟩
  simp only [shared, load_real e (l.trans k.size.symm), all_real, num_real]
  simp only [check_real, k.n, v.1, v.2, and_self, if_true, inp_real, ea, eb, ef, ar, add_real, add_zero,
    Nat.mod_eq_of_lt (show F < 2 ^ 576 by omega), gd, ex, bytes_real, status_real, if_neg o, k.size]
  exact ⟨by simp only [List.forall_mem_append]; exact ⟨⟨by simp [pre_status, pre_store, pre_set, a1, b1, f1, ZMod.val_lt], opening_real⟩, n⟩, rfl⟩

theorem signed_real (g : r.Gives C) (pt : r.point = false) (k : K.Of C R) (div) {a b : Bytes} {e : ℕ} (e0 : ι 0 = values a) (e1 : ι 1 = values b) (e2 : ι 12 = [e])
    (la : a.length = C.bytes) (lb : b.length = C.bytes) (he : e < 2 * C.n) (a0 : 0 < beNat a) (a1 : beNat a < C.n) (b0 : 0 < beNat b) (b1 : beNat b < C.n) :
    ∃ out, (r.sign (S) K div).Holds (D) out ∧
      ((∃ r σ, r < C.n ∧ σ < C.n ∧ C.EcdsaSigns (beNat a) (beNat b) e r σ ∧ out = [0] :: shown (beBytes C.bytes r ++ beBytes C.bytes σ)) ∨
        out = [1] :: shown (NistP.zeros C.bytes ++ NistP.zeros C.bytes) ∧ ¬ ∃ r σ, C.EcdsaSigns (beNat a) (beNat b) e r σ) := by
  have hR := k.ne
  have sm := k.small
  have pos := C.n_prime.pos
  have p2 := C.p_lt_two_n
  have i2 : (S).inp 12 = [e] := e2
  have kz := (Curve.natCast_S_ne_zero_iff b1).2 b0
  obtain ⟨n, gd, x, y, aff, -, m, dv, nu, ed, en, bd, ex⟩ := affine_real (ι := ι) g k (pt := fun _ => 0) (P := C.G) b0 b1 (by simp [pt]) div (args := [[ones], [beNat b]]) (by simp [pt])
  obtain ⟨h, w, eh, ⟨h0, lh⟩, lw, hw, ew, xe⟩ : ∃ h w : ℕ, (if div then wmul (S) K [beNat b] [K.half] else wmul (S) K [K.half] [beNat b]) = [h] ∧ (0 < h ∧ h < C.n) ∧ w < C.n ∧ (w : C.S) * beNat b = R ∧
      (if div then (S).call "pair" 1 [[dv], [nu], [h]] else f (S) "inverse" [[C.n], [h]]) = [w] ∧ (if div then (S).call "pair" 0 [[dv], [nu], [h]] else [x.val]) = [x.val] := by
    cases div
    · obtain ⟨q, nz⟩ := halved k b0 b1 ((mont hR (K.half : C.S) (beNat b)).trans (mul_comm ..))
      refine ⟨_, _, rfl, ⟨Nat.pos_of_ne_zero nz, ZMod.val_lt _⟩, ZMod.val_lt _, ?_, invn_real _, rfl⟩
      generalize ((K.half : C.S) * beNat b / R).val = h at q
      have : (h : C.S) ≠ 0 := fun z => kz (by rw [← q, z, mul_zero])
      rw [ZMod.natCast_zmod_val, ← q]; field_simp [two_S]
    · obtain ⟨q, nz⟩ := halved k b0 b1 (mont hR (beNat b) (K.half : C.S))
      refine ⟨_, _, rfl, ⟨Nat.pos_of_ne_zero nz, ZMod.val_lt _⟩, ZMod.val_lt _, ?_, rfl, congrArg ([ZMod.val ·]) ex⟩
      generalize ((beNat b : C.S) * K.half / R).val = h at q
      have : (h : C.S) ≠ 0 := fun z => kz (by rw [← q, z, mul_zero])
      rw [ZMod.natCast_zmod_val, ← q]; field_simp [two_S]
  have sw (c : ℕ) : (if div then wmul (S) K [w] [c] else wmul (S) K [c] [w]) = [((c : C.S) * w / R).val] := by split <;> simp only [wmul_real, mul_comm]
  simp only [sign, load_real e0 (la.trans k.size.symm), load_real e1 (lb.trans k.size.symm), num_real, all_real, check_real, k.n, a0, a1, b0, b1, and_self, if_true,
    eh, ed, en, add_real, add_zero, Nat.mod_eq_of_lt (show h < 2 ^ 576 by omega), m, xe, ew, gd, reduce_real, i2, wmul_real K.rr]
  set dr := ((K.rr : C.S) * beNat a / R).val
  set ρ := x.val % C.n with hr
  simp only [wmul_real dr, add_real, reduce_real, k.n, sw, check_real, bytes_real, status_real, k.size]
  set u := ((dr : C.S) * ρ / R).val
  have lu : u < C.n := ZMod.val_lt _
  have le : e % C.n < C.n := Nat.mod_lt _ pos
  rw [Nat.mod_eq_of_lt (show u + e % C.n < 2 ^ 576 by omega)]
  set σ := ((((u + e % C.n) % C.n : ℕ) : C.S) * w / R).val
  have lr : ρ < C.n := Nat.mod_lt _ pos
  have lσ : σ < C.n := ZMod.val_lt _
  have xm : C.XModN ((beNat b : C.S) • C.G) ρ := ⟨x, y, aff, by rw [hr, ZMod.natCast_mod]⟩
  have eσ : (σ : C.S) = (beNat b : C.S)⁻¹ * (e + ρ * beNat a) := by
    have m1 : (dr : C.S) * R = K.rr * beNat a := mont hR ..
    have m2 : (u : C.S) * R = dr * ρ := mont hR ..
    have m3 : (σ : C.S) * R = ((u + e % C.n) % C.n : ℕ) * w := mont hR ..
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod] at m3
    have m5 : (dr : C.S) = R * beNat a := by apply mul_right_cancel₀ hR; rw [m1, k.rr.2]; ring
    have m6 : (u : C.S) = ρ * beNat a := by apply mul_right_cancel₀ hR; rw [m2, m5]; ring
    rw [eq_inv_mul_iff_mul_eq₀ kz]; apply mul_right_cancel₀ hR
    linear_combination (beNat b : C.S) * m3 + (u + e) * hw + R * m6
  have o : ones ≠ 0 := by decide
  refine ⟨_, ⟨?_, rfl⟩, ?_⟩
  · simp only [List.forall_mem_append]
    refine ⟨⟨?_, opening_real⟩, n⟩
    have := ZMod.val_lt x
    have ok : ∀ c d : Prop, ∀ [Decidable c] [Decidable d], (if c then if d then ones else 0 else 0) = 0 ∨ (if c then if d then ones else 0 else 0) = ones := by
      intro c d _ _; split_ifs <;> simp
    have lc := Nat.mod_lt (u + e % C.n) pos
    cases div <;> simp only [List.forall_mem_cons, pre_mul, pre_reduce, pre_inverse, pre_status, pre_store, true_and, true_or, Bool.false_eq_true, if_true, if_false]
    · exact ⟨⟨k.rr.1, a1⟩, ⟨k.half.1, b1⟩, by omega, ⟨ZMod.val_lt _, lr⟩, he, by omega, lh, ⟨lc, lw⟩, ok .., ok .., ok .., by simp⟩
    · exact ⟨⟨k.rr.1, a1⟩, ⟨b1, k.half.1⟩, by omega, ⟨ZMod.val_lt _, lr⟩, he, by omega, ⟨bd.1, bd.2, h0, lh⟩, ⟨lw, lc⟩, ok .., ok .., ok .., by simp⟩
  by_cases c : 0 < ρ ∧ 0 < σ
  · exact .inl ⟨ρ, σ, lr, lσ, ⟨xm, eσ, (Curve.natCast_S_ne_zero_iff lr).2 c.1, (Curve.natCast_S_ne_zero_iff lσ).2 c.2⟩, by simp [c, lr, lσ, o, shown]⟩
  · refine .inr ⟨by rw [not_and_or] at c; rcases c with c | c <;> simp [c, shown], fun ⟨r', σ', ⟨x', y', a', e'⟩, e3, r0, s0⟩ => c ?_⟩
    obtain ⟨x2, y2, a2, e4⟩ := xm
    have : r' = ρ := by rw [← e', ← e4, (a'.unique a2).1]
    subst this
    exact ⟨(Curve.natCast_S_ne_zero_iff lr).1 r0, (Curve.natCast_S_ne_zero_iff lσ).1 (by rw [eσ, ← e3]; exact s0)⟩

end Expect.Whole

theorem away_real {x y : ℕ} (k : K.Of C R) (ex : ι 16 = [x]) (ey : ι 17 = [y]) (eb : ι 13 = [K.b]) : away (S) = offBy C x y := by
  simp only [away, inp_real, ex, ey, eb, set_real, k.b, ZMod.natCast_zmod_val, ops_real, ops, ringOps, offBy]; ring

theorem lies_real {x y : ℕ} (k : K.Of C R) (ex : ι 16 = [x]) (ey : ι 17 = [y]) (eb : ι 13 = [K.b]) : lies (S) = [if offBy C x y = 0 then ones else 0] := by
  have := k.small
  have := C.p_lt_two_n
  have := ZMod.val_lt (offBy C x y)
  simp only [lies, away_real k ex ey eb, get_real, num_real, add_real, all_real, Nat.mod_eq_of_lt (show (offBy C x y).val + 1 < 2 ^ 576 by omega)]
  refine congrArg ([·]) (if_congr ?_ rfl rfl)
  rw [← ZMod.val_eq_zero]; simp only [List.headD_cons]; norm_num

theorem raised_real (k : K.Of C R) {name hom args A} (n : name ∈ ["base", "times", "open base", "open times"]) (h : Raises C name hom args A) :
    ∃ E v, E ≠ 0 ∧ Over E A v ∧ raisedBy (S) K name hom args = (v, E ^ 2, E ^ 3) ∧ ∀ x ∈ raisedNeeds (S) K name args, (D).pre x.1 x.2 := by
  obtain ⟨t, g, o⟩ := h
  have c (j) (hj : j < 3) : (S).call name j args = [t j] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at n; rcases n with rfl | rfl | rfl | rfl <;> exact (g j hj).1
  have rd (m) : f (S) "reduce" [[C.p], [m]] = [m % C.p] := rfl
  have pos := C.p_prime.pos
  refine ⟨t 2, (raisedBy (S) K name hom args).1, ?_, ?_, ?_, ?_⟩
  · cases hom <;> obtain ⟨_, _, -, z, -⟩ := o <;> exact z
  · cases hom <;> obtain ⟨a, b, i, -, x, y⟩ := o <;> refine ⟨a, b, i, ?_⟩ <;>
      simp only [raisedBy, num_real, k.p, c 0 (by decide), c 1 (by decide), c 2 (by decide), rd, set_real, ZMod.natCast_mod, ops_real, ops, ringOps, if_true, Bool.false_eq_true, if_false, x, y, Prod.mk.injEq, true_and] <;>
      (try constructor) <;> ring
  · simp only [raisedBy, num_real, k.p, c 2 (by decide), rd, set_real, ZMod.natCast_mod, ops_real, ops, ringOps, Prod.mk.injEq, true_and]
    constructor <;> ring
  · simp only [raisedNeeds, List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.forall_mem_cons, num_real, k.p,
      c 0 (by decide), c 1 (by decide), c 2 (by decide), rd, pre_reduce, pre_set, (g 0 (by decide)).2, (g 1 (by decide)).2, (g 2 (by decide)).2, Nat.mod_lt _ pos, true_and]
    exact ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at n; rcases n with rfl | rfl | rfl | rfl <;> simp [ideal, asks], nofun⟩

/-- STATUS: ROUTINE_SUM gives X and F² of [2 k₁] G + [2 k₂] Q, unless F is zero. -/
theorem routineSum_real (k : K.Of C R) {k₁ k₂ x y z : ℕ} {Q : C.Point} (e1 : ι 12 = [k₁]) (e2 : ι 11 = [k₂]) (ex : ι 16 = [x]) (ey : ι 17 = [y]) (ez : ι 18 = [z]) (h₁ : k₁ < C.n) (h₂ : k₂ < C.n)
    (b : Raises C "base" K.hom [[ones], [(k₁ + k₁) % C.n]] ((((k₁ + k₁) % C.n : ℕ) : C.S) • C.G)) (t : Raises C "times" false [[ones], [(k₂ + k₂) % C.n], [x], [y], [z]] ((((k₂ + k₂) % C.n : ℕ) : C.S) • Q)) :
    ∃ X ZZ : C.F, (routineSum (S) K).Holds (D) [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides ((2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • Q) X ZZ := by
  have sm := k.small
  obtain ⟨G, g, G0, ob, eg, ng⟩ := raised_real (ι := ι) k (by simp) b
  obtain ⟨E, r, E0, o, er, nr⟩ := raised_real (ι := ι) k (by simp) t
  rw [ZMod.natCast_mod, Nat.cast_add, ← two_mul] at ob o
  simp only [routineSum, inp_real, e1, e2, ex, ey, ez, add_real, Nat.mod_eq_of_lt (show k₁ + k₁ < 2 ^ 576 by omega), Nat.mod_eq_of_lt (show k₂ + k₂ < 2 ^ 576 by omega), reduce_real, k.n, all_real, eg, er,
    ops_real, get_real, num_real]
  have ok : Expect.f (S) "check" [[ones], [((ops C).raise (E ^ 2, E ^ 3) (G ^ 2, G ^ 3)).1.val], [K.p]] = [ones] := congrArg ([·]) (if_pos
    ⟨Nat.pos_of_ne_zero fun z => mul_ne_zero (pow_ne_zero 2 E0) (pow_ne_zero 2 G0) ((ZMod.val_eq_zero _).1 z), (ZMod.val_lt _).trans_eq k.p.symm⟩)
  rw [ok, status_real, if_neg (by decide)]
  refine ⟨_, _, ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨by simp [pre_reduce, pre_status]; omega, ng⟩, nr⟩, rfl⟩, ?_⟩
  have pa : Over (E * G) _ ((ops C).raise r (G ^ 2, G ^ 3)) := o.raise
  have pb : Over (E * G) _ ((ops C).raise g (E ^ 2, E ^ 3)) := mul_comm G E ▸ ob.raise
  generalize (ops C).raise r _ = a at pa
  generalize (ops C).raise g _ = b at pb
  obtain ⟨ez, l, H⟩ := adds_spec (K := C.F) (a := -3) (b := C.b) two_ne false (ps := [(a, b)]) (by simp) [(ops C).raise (E ^ 2, E ^ 3) (G ^ 2, G ^ 3)]
  obtain ⟨-, f2⟩ := H _ _ _ (mul_ne_zero E0 G0) (holds_one.2 pa) (holds_one.2 pb)
  generalize (ringOps C.F).adds _ _ _ = T at ez l f2
  obtain ⟨v, ev⟩ := List.length_eq_one_iff.1 l
  have zz : (head (S) T.2.1).1 = (E * G * T.2.2) ^ 2 := by rw [ez]; simp only [head, List.map_cons, List.headD_cons, Ops.raise, ops, ringOps]; ring
  rw [zz, ev, add_comm]
  exact .of fun z => by simpa [ev, head] using (f2 (right_ne_zero_of_mul z)).2 0 (by simp [ev])

omit rt in
theorem twice_pos {u : ℕ} (h : u < C.n) (z : u ≠ 0) : 0 < (u + u) % C.n := Nat.pos_of_ne_zero fun c => by
  have : (2 : C.S) * u = 0 := by rw [two_mul, ← Nat.cast_add, ← ZMod.natCast_mod, c, Nat.cast_zero]
  exact mul_ne_zero two_S ((Curve.natCast_S_ne_zero_iff h).2 (Nat.pos_of_ne_zero z)) this

theorem pointCheck_real {x y : ℕ} (k : K.Of C R) (ex : ι 16 = [x]) (ey : ι 17 = [y]) (eb : ι 13 = [K.b]) (hx : x < C.p) (hy : y < C.p) :
    (pointCheck (S)).Holds (D) [[if offBy C x y = 0 then 0 else 1]] := by
  have bp : K.b < C.p := k.b ▸ ZMod.val_lt _
  have o : ones ≠ 0 := by decide
  simp only [pointCheck, lies_real k ex ey eb, status_real]
  exact ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨by rw [pre_status]; split <;> simp, opening_real⟩, by simp [liesNeeds, inp_real, ex, ey, eb, pre_set, hx, hy, bp]⟩, by split <;> simp [*]⟩

/-- STATUS: ROUTINE_SUM for halves other than zero and a point of the curve. -/
theorem summed_real (k : K.Of C R) (w : K.base ∧ K.times) {k₁ k₂ x y : ℕ} {Q : C.Point} (e1 : ι 12 = [k₁]) (e2 : ι 11 = [k₂]) (ex : ι 16 = [x]) (ey : ι 17 = [y]) (ez : ι 18 = [1])
    (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) (z₁ : k₁ ≠ 0) (z₂ : k₂ ≠ 0) (hx : x < C.p) (hy : y < C.p) (hQ : IsAff Q (x : C.F) y) :
    ∃ X ZZ : C.F, (routineSum (S) K).Holds (D) [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides ((2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • Q) X ZZ := by
  have pn := C.n_prime.pos
  obtain ⟨t, u, a, b⟩ := k.whole.1 w.1 _ (fun _ => 0) C.G (twice_pos h₁ z₁) (Nat.mod_lt _ pn) rfl
  obtain ⟨t', u', a', b'⟩ := k.whole.2.1 w.2 _ (fun | 0 => x | 1 => y | _ => 1) Q (twice_pos h₂ z₂) (Nat.mod_lt _ pn)
    ⟨fun i hi => by interval_cases i; exacts [hx, hy, C.p_prime.one_lt], x, y, hQ, by simp, by simp, by simp⟩
  refine routineSum_real k e1 e2 ex ey ez h₁ h₂ ⟨t, fun j h => ⟨(a j h).1, (a j h).2.1⟩, ?_⟩ ⟨t', fun j h => ⟨(a' j h).1, (a' j h).2.1⟩, ?_⟩
  · rw [(a 0 (by decide)).2.2, (a 1 (by decide)).2.2, (a 2 (by decide)).2.2]; revert b; unfold onBase; cases K.hom <;> exact id
  · rw [(a' 0 (by decide)).2.2, (a' 1 (by decide)).2.2, (a' 2 (by decide)).2.2]; exact b'

/-- STATUS: TIMES_KEY gives [2 k₂] Q as ONCE_KEY does. -/
theorem timesKey_real (k : K.Of C R) (w : K.times) {k₂ x y : ℕ} {Q : C.Point} (e2 : ι 11 = [k₂]) (ex : ι 16 = [x]) (ey : ι 17 = [y]) (ez : ι 18 = [1])
    (h₂ : k₂ < C.n) (z₂ : k₂ ≠ 0) (hx : x < C.p) (hy : y < C.p) (hQ : IsAff Q (x : C.F) y) :
    ∃ (E : C.F) (v : C.F × C.F), E ≠ 0 ∧ Over E ((2 * k₂ : C.S) • Q) v ∧ (timesKey (S) K).Holds (D) [[0], [v.1.val], [v.2.val], [(E ^ 2).val], [(E ^ 3).val]] := by
  have sm := k.small
  obtain ⟨t, u, a, b⟩ := k.whole.2.1 w _ (fun | 0 => x | 1 => y | _ => 1) Q (twice_pos h₂ z₂) (Nat.mod_lt _ C.n_prime.pos)
    ⟨fun i hi => by interval_cases i; exacts [hx, hy, C.p_prime.one_lt], x, y, hQ, by simp, by simp, by simp⟩
  obtain ⟨E, r, E0, o, er, nr⟩ := raised_real (ι := ι) k (hom := false) (args := [[ones], [(k₂ + k₂) % C.n], [x], [y], [1]]) (name := "times") (by simp) ⟨t, fun j h => ⟨(a j h).1, (a j h).2.1⟩,
    by rw [(a 0 (by decide)).2.2, (a 1 (by decide)).2.2, (a 2 (by decide)).2.2]; exact b⟩
  rw [ZMod.natCast_mod, Nat.cast_add, ← two_mul] at o
  refine ⟨E, r, E0, o, ?_⟩
  simp only [timesKey, inp_real, e2, ex, ey, ez, add_real, Nat.mod_eq_of_lt (show k₂ + k₂ < 2 ^ 576 by omega), reduce_real, k.n, all_real, er, get_real, num_real, status_real, if_neg (show ones ≠ 0 by decide)]
  exact ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨by rw [pre_reduce]; omega, fine_real⟩, nr⟩, rfl⟩

theorem openPair_real (k : K.Of C R) (w : K.opens) {k₁ k₂ x y : ℕ} {Q : C.Point} (e1 : ι 12 = [k₁]) (e2 : ι 11 = [k₂]) (ex : ι 16 = [x]) (ey : ι 17 = [y]) (ez : ι 18 = [1])
    (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) (z₁ : k₁ ≠ 0) (z₂ : k₂ ≠ 0) (hx : x < C.p) (hy : y < C.p) (hQ : IsAff Q (x : C.F) y) :
    ∃ a b c d e f : C.F, (openPair (S) K).Holds (D) [[0], [a.val], [b.val], [c.val], [d.val], [e.val], [f.val]] ∧ Rep.jac ((2 * k₁ : C.S) • C.G) a b c ∧ Rep.jac ((2 * k₂ : C.S) • Q) d e f := by
  have sm := k.small
  have pn := C.n_prime.pos
  have b := (k.whole.2.2 w _ (twice_pos h₁ z₁) (Nat.mod_lt _ pn)).1
  have t := (k.whole.2.2 w _ (twice_pos h₂ z₂) (Nat.mod_lt _ pn)).2 x y Q hx hy hQ
  obtain ⟨-, -, -, -, -, nb⟩ := raised_real (ι := ι) k (by simp) b
  obtain ⟨-, -, -, -, -, nt⟩ := raised_real (ι := ι) k (by simp) t
  obtain ⟨u, gu, ju⟩ := b
  obtain ⟨v, gv, jv⟩ := t
  rw [ZMod.natCast_mod, Nat.cast_add, ← two_mul] at ju jv
  refine ⟨u 0, u 1, u 2, v 0, v 1, v 2, ?_, ju, jv⟩
  have cu (j) (hj : j < 3) : (S).call "open base" j [[ones], [(k₁ + k₁) % C.n]] = [u j] := (gu j hj).1
  have cv (j) (hj : j < 3) : (S).call "open times" j [[ones], [(k₂ + k₂) % C.n], [x], [y], [1]] = [v j] := (gv j hj).1
  have rd (m) : f (S) "reduce" [[C.p], [m]] = [m % C.p] := rfl
  simp only [openPair, inp_real, e1, e2, ex, ey, ez, add_real, Nat.mod_eq_of_lt (show k₁ + k₁ < 2 ^ 576 by omega), Nat.mod_eq_of_lt (show k₂ + k₂ < 2 ^ 576 by omega), reduce_real, k.n, all_real, num_real, status_real,
    if_neg (show ones ≠ 0 by decide)]
  refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨by simp [pre_reduce]; omega, fine_real⟩, nb⟩, nt⟩, ?_⟩
  simp [List.range_succ, k.p, cu, cv, rd, ZMod.val_natCast]

/-- STATUS: ROUTINE_SUM behind the routines for public numbers adds the two points. -/
theorem openSum_real (k : K.Of C R) {A B : C.Point} {a b G d e E : C.F} (i : ι 44 = [a.val] ∧ ι 45 = [b.val] ∧ ι 46 = [G.val] ∧ ι 16 = [d.val] ∧ ι 17 = [e.val] ∧ ι 18 = [E.val]) (jb : Rep.jac B a b G) (ja : Rep.jac A d e E) :
    ∃ X ZZ : C.F, (openSum (S) K).Holds (D) [[0], [ZZ.val], [X.val], [ZZ.val]] ∧ Decides (B + A) X ZZ := by
  obtain ⟨x, y, ib, G0, rfl, rfl⟩ := jb
  obtain ⟨x', y', ia, E0, rfl, rfl⟩ := ja
  have ob : Over G B (x * G ^ 2, 2 * y * G ^ 3) := ⟨x, y, ib, rfl⟩
  have o : Over E A (x' * E ^ 2, 2 * y' * E ^ 3) := ⟨x', y', ia, rfl⟩
  have eg : jacobian (S) 44 = ((x * G ^ 2, 2 * y * G ^ 3), G ^ 2, G ^ 3) := by simp only [jacobian, inp_real, i, set_real, ZMod.natCast_zmod_val, ops_real, ops, ringOps, Prod.mk.injEq, true_and]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have er : jacobian (S) 16 = ((x' * E ^ 2, 2 * y' * E ^ 3), E ^ 2, E ^ 3) := by simp only [jacobian, inp_real, i, set_real, ZMod.natCast_zmod_val, ops_real, ops, ringOps, Prod.mk.injEq, true_and]; refine ⟨?_, ?_, ?_⟩ <;> ring
  simp only [openSum, eg, er, all_real, ops_real, get_real, num_real]
  generalize (x * G ^ 2, 2 * y * G ^ 3) = g at ob
  generalize (x' * E ^ 2, 2 * y' * E ^ 3) = r at o
  have ok : Expect.f (S) "check" [[ones], [((ops C).raise (E ^ 2, E ^ 3) (G ^ 2, G ^ 3)).1.val], [K.p]] = [ones] := congrArg ([·]) (if_pos
    ⟨Nat.pos_of_ne_zero fun z => mul_ne_zero (pow_ne_zero 2 E0) (pow_ne_zero 2 G0) ((ZMod.val_eq_zero _).1 z), (ZMod.val_lt _).trans_eq k.p.symm⟩)
  rw [ok, status_real, if_neg (by decide)]
  refine ⟨_, _, ⟨by simp [pre_status, pre_set, inp_real, i, ZMod.val_lt], rfl⟩, ?_⟩
  have pa : Over (E * G) _ ((ops C).raise r (G ^ 2, G ^ 3)) := o.raise
  have pb : Over (E * G) _ ((ops C).raise g (E ^ 2, E ^ 3)) := mul_comm G E ▸ ob.raise
  generalize (ops C).raise r _ = a at pa
  generalize (ops C).raise g _ = b at pb
  obtain ⟨ez, l, H⟩ := adds_spec (K := C.F) (a := -3) (b := C.b) two_ne false (ps := [(a, b)]) (by simp) [(ops C).raise (E ^ 2, E ^ 3) (G ^ 2, G ^ 3)]
  obtain ⟨-, f2⟩ := H _ _ _ (mul_ne_zero E0 G0) (holds_one.2 pa) (holds_one.2 pb)
  generalize (ringOps C.F).adds _ _ _ = T at ez l f2
  obtain ⟨v, ev⟩ := List.length_eq_one_iff.1 l
  have zz : (head (S) T.2.1).1 = (E * G * T.2.2) ^ 2 := by rw [ez]; simp only [head, List.map_cons, List.headD_cons, Ops.raise, ops, ringOps]; ring
  rw [zz, ev, add_comm]
  exact .of fun z => by simpa [ev, head] using (f2 (right_ne_zero_of_mul z)).2 0 (by simp [ev])

end NistP.Small
