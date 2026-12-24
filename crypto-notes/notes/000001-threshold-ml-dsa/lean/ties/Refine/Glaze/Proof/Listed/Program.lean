import Refine.Glaze.Proof.Listed.Model
import Refine.Glaze.Proof.KeyCheck.Gamma
import Refine.Glaze.Proof.Rotation.Quick
/-! # The loops of the check in integers -/
noncomputable section
namespace Refine.Glaze.Listed
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (intProduct par set_get read_spec)
open Nonce (fits128 wideOf)
open KeyCheck (one_spec wide)

abbrev Half := Std.Array I128 128#usize
abbrev Table := Std.Array I128 512#usize
theorem half_spec : check.HALF ⦃ r => r.val = 128 ⦄ := by
  unfold check.HALF
  step as ⟨r, e⟩
  rw [e, N_val]
theorem shl (x : I128) (s : I32) (n : ℕ) (hs : s.val = n) (hn : n < 128) (h : |x.val * 2 ^ n| < 2 ^ 127) :
    (x <<< s : Result I128) ⦃ r => r.val = x.val * 2 ^ n ⦄ := by
  step as ⟨r, e⟩
  rw [e, hs, Int.toNat_natCast, Int.shiftLeft_eq]
  rw [show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]
  exact Fx.bmod128 h
theorem shr (x : I128) (s : I32) (n : ℕ) (hs : s.val = n) (hn : n < 128) : (x >>> s : Result I128) ⦃ r => r.val = x.val / 2 ^ n ⦄ := by
  step as ⟨r, e⟩
  rw [e, hs, Int.toNat_natCast, Int.shiftRight_eq_div_pow]; norm_cast
/-- The table holds the cosines. -/
def Waves (c : Table) : Prop := ∀ i < 512, (c.val[i]!).val = (Rotation.cossin (2 ^ 39 * i)).1
theorem cosines_spec : check.cosines ⦃ Waves ⦄ := by
  have hN := N_val
  unfold check.cosines
  step as ⟨n, en⟩
  have en : n.val = 512 := by rw [en, hN]
  unfold check.cosines_loop
  refine spec_mono (fill_loop _ (fun i (v : I128) => v.val = (Rotation.cossin (2 ^ 39 * i)).1) _ _ _ (by simp) (by simp [en]) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 512 := en ▸ hi
    simp only [check.cosines_loop.body, e, bind_tc_ok, lift]
    have c : (UScalar.hcast .I128 i).val = i.val := by
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
    step with shl _ 39#i32 39 rfl (by norm_num) (by rw [c, abs_lt]; omega) as ⟨v, ev⟩
    step with Rotation.cos_sin_spec v (2 ^ 39 * i.val) (by rw [ev, c]; push_cast; ring) (by omega) as ⟨a, b, ea⟩
    step as ⟨y', ey⟩
    exact ⟨a, by rw [← ea], by rw [ey]⟩
  · intro it it' y e; simp [check.cosines_loop.body, e]
  · exact fun r h i hi => h.1 i (Nat.zero_le _) (en ▸ hi)
theorem wave_spec {c : Table} (hc : Waves c) (t z : Usize) (ht : t.val < 128) (hz : z.val < 128) {β : Type} (k : I128 → Result β) (P : β → Prop)
    (h : ∀ v : I128, v.val = cosine t.val z.val → k v ⦃ P ⦄) : (do
      let i1 ← 2#usize * z
      let i2 ← i1 + 1#usize
      let i3 ← t * i2
      let i4 ← 2#usize * ring.N
      let i5 ← i3 % i4
      let i6 ← Array.index_usize c i5
      k i6) ⦃ P ⦄ := by
  have hN := N_val
  have := usize_big
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  have : t.val * b.val ≤ 128 * 256 := Nat.mul_le_mul ht.le (by omega)
  step as ⟨d, ed⟩
  step as ⟨n, en⟩
  step as ⟨m, em⟩
  have em : m.val = t.val * (2 * z.val + 1) % 512 := by rw [em, ed, eb, ea, en, hN]
  have lt : m.val < 512 := em ▸ Nat.mod_lt _ (by norm_num)
  step with read_spec c m lt as ⟨v, ev⟩
  exact h v (by rw [ev, hc _ lt, em]; rfl)
theorem term_le {a : ℤ} {n : ℕ} (h : |a| ≤ 2 ^ n) (t z : ℕ) : |a * cosine t z| ≤ 2 ^ n * 2 ^ 49 := by
  rw [abs_mul]; exact mul_le_mul h ((cos_le t z).trans (by norm_num)) (abs_nonneg _) (by positivity)
theorem at_spec (p : Half) {c : Table} (hc : Waves c) (f : ℕ → ℤ) (hp : ∀ t < 128, (p.val[t]!).val = f t) (hf : ∀ t < 128, |f t| ≤ 2 ^ 60) :
    check.at p c ⦃ r => ∀ z < 128, (r.val[z]!).val = atRoot f z ⦄ := by
  unfold check.at
  step with half_spec as ⟨n, en⟩
  unfold check.at_loop0
  refine spec_mono (fill_loop _ (fun z (v : I128) => v.val = atRoot f z) _ _ _ (by simp) (by simp [en]) ?_ ?_) ?_
  · intro z it it' y _ hz e _ _
    have hz : z.val < 128 := en ▸ hz
    simp only [check.at_loop0.body, e, bind_tc_ok]
    step with half_spec as ⟨m, em⟩
    have inner : check.at_loop0_loop0 ⟨1#usize, m⟩ p c z 0#i128 ⦃ s => s.val = ∑ t ∈ Ico 1 128, f t * cosine t z.val ∧ |s.val| ≤ 2 ^ 116 ⦄ := by
      unfold check.at_loop0_loop0
      refine index_loop _ (fun u (s : I128) => 1 ≤ u ∧ s.val = ∑ t ∈ Ico 1 u, f t * cosine t z.val ∧ |s.val| ≤ u * 2 ^ 109) _ _ _ _
        (by simp [em]) (by simp) ?_ ?_
      · rintro t it it' s ht e ⟨h0, h1, h2⟩
        have ht : t.val < 128 := em ▸ ht
        simp only [check.at_loop0_loop0.body, e, bind_tc_ok]
        step with read_spec p t ht as ⟨a, ea⟩
        refine wave_spec hc t z ht hz _ _ fun v ev => ?_
        have b := term_le (hf _ ht) t.val z.val
        rw [← hp _ ht, ← ea, ← ev] at b
        step with times_spec a v (b.trans_lt (by norm_num)) as ⟨w, ew⟩
        have sum : |s.val + w.val| ≤ (t.val + 1 : ℕ) * 2 ^ 109 := (abs_add_le _ _).trans (by rw [ew]; push_cast; linarith)
        have := fits128 (sum.trans_lt (by omega))
        step as ⟨s', es⟩
        exact ⟨_, rfl, by omega, by rw [es, h1, ew, ea, hp _ ht, ev, sum_Ico_succ_top h0], es ▸ sum⟩
      · rintro it it' s e ⟨-, h1, h2⟩
        simp only [check.at_loop0_loop0.body, e, bind_tc_ok]
        rw [em] at h1 h2
        exact (spec_ok _).2 ⟨_, rfl, h1, h2.trans (by norm_num)⟩
    step with inner as ⟨s, es, bs⟩
    step with read_spec p 0#usize (by decide) as ⟨a, ea⟩
    have ea : a.val = f 0 := by rw [ea]; exact hp 0 (by norm_num)
    have ba := abs_le.1 (hf 0 (by norm_num))
    rw [abs_le] at bs
    step with shl a 48#i32 48 rfl (by norm_num) (by rw [abs_lt]; omega) as ⟨u, eu⟩
    have := fits128 (x := 2 * s.val) (by rw [abs_lt]; omega)
    step as ⟨w, ew⟩
    have := fits128 (x := u.val + w.val) (by rw [abs_lt]; omega)
    step as ⟨v, ev⟩
    step as ⟨y', ey⟩
    exact ⟨v, by rw [ev, eu, ew, ea, es, atRoot, mul_comm], by rw [ey]⟩
  · intro it it' y e; simp [check.at_loop0.body, e]
  · exact fun r h z hz => h.1 z (Nat.zero_le _) (en ▸ hz)
theorem larger_spec (a b : I128) : fixed.larger a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold fixed.larger
  step as ⟨m, hm⟩
  have h := hm.val
  simp only [lift, bind_tc_ok, spec_ok]
  have e : (UScalar.hcast .I128 m).bv = m.bv := BitVec.setWidth_eq _
  split at h <;> rename_i c
  · have : m.bv = BitVec.allOnes _ := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes]; exact h)
    rw [max_eq_right (le_of_lt (by simpa using c))]
    exact congrArg IScalar.val ((IScalar.eq_equiv_bv_eq _ b).2 (by
      simp only [IScalar.bv_or, IScalar.bv_and, IScalar.bv_not, e, this, BitVec.not_allOnes]
      rw [BitVec.and_allOnes (x := b.bv), BitVec.and_zero (x := a.bv), BitVec.zero_or]))
  · have : m.bv = 0#_ := BitVec.eq_of_toNat_eq h
    rw [max_eq_left (by simpa using c)]
    exact congrArg IScalar.val ((IScalar.eq_equiv_bv_eq _ a).2 (by
      simp only [IScalar.bv_or, IScalar.bv_and, IScalar.bv_not, e, this, BitVec.not_zero]
      rw [BitVec.and_allOnes (x := a.bv), BitVec.and_zero (x := b.bv), BitVec.or_zero]))

theorem or_flag (o : I64) (b : Bool) {P : Prop} (h : (o.val = 0 ∨ o.val = 1) ∧ (o.val ≠ 0 ↔ P)) :
    let r := o ||| IScalar.cast_fromBool .I64 b
    (r.val = 0 ∨ r.val = 1) ∧ (r.val ≠ 0 ↔ P ∨ b = true) := by
  rw [← h.2]
  rcases h.1 with e | e
  · obtain rfl : o = 0#i64 := IScalar.eq_of_val_eq e
    cases b <;> decide
  · obtain rfl : o = 1#i64 := IScalar.eq_of_val_eq e
    cases b <;> decide
theorem long_spec (rest : key.Rest) : check.long rest ⦃ b => b = true ↔ ∃ j < rest.x.length, ∃ i < 256,
    2 ^ 21 ≤ |((rest.x.val[j]!).val[i]!).val| ⦄ := by
  have hN := N_val
  unfold check.long
  let big (j i : ℕ) := 2 ^ 21 ≤ |((rest.x.val[j]!).val[i]!).val|
  have outer : check.long_loop0 ⟨0#usize, rest.x.len⟩ rest.x 0#i64 ⦃ o => o.val ≠ 0 ↔ ∃ j < rest.x.length, ∃ i < 256, big j i ⦄ := by
    unfold check.long_loop0
    refine index_loop _ (fun u (o : I64) => (o.val = 0 ∨ o.val = 1) ∧ (o.val ≠ 0 ↔ ∃ j < u, ∃ i < 256, big j i)) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · intro j it it' o hj e ho
      have hj : j.val < rest.x.val.length := by simpa using hj
      simp only [check.long_loop0.body, e, bind_tc_ok]
      have inner : check.long_loop0_loop0 ⟨0#usize, ring.N⟩ rest.x o j ⦃ r => (r.val = 0 ∨ r.val = 1) ∧
          (r.val ≠ 0 ↔ (∃ j' < j.val, ∃ i < 256, big j' i) ∨ ∃ i < 256, big j.val i) ⦄ := by
        unfold check.long_loop0_loop0
        refine index_loop _ (fun u (r : I64) => (r.val = 0 ∨ r.val = 1) ∧
          (r.val ≠ 0 ↔ (∃ j' < j.val, ∃ i < 256, big j' i) ∨ ∃ i < u, big j.val i)) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
        · intro i it it' r hi e hr
          have hi : i.val < 256 := hN ▸ hi
          simp only [check.long_loop0_loop0.body, e, bind_tc_ok, lift]
          step as ⟨a, ea⟩
          step with read_spec a i hi as ⟨v, ev⟩
          step as ⟨p, ep⟩
          have ep : p.val = 2 ^ 21 := by rw [ep]; simp [I64.size, I64.numBits]; decide
          step as ⟨p1, ep1⟩
          step as ⟨s, es⟩
          have es : s.val = 2 ^ 22 := by rw [es]; simp [U64.size, U64.numBits]
          step as ⟨s1, es1⟩
          refine ⟨_, rfl, ?_⟩
          have test : IScalar.hcast .U64 (core.num.I64.wrapping_add v p1) ≥ s1 ↔ big j.val i.val := by
            have h1 : ((IScalar.hcast .U64 (core.num.I64.wrapping_add v p1)).val : ℤ) = (v.val + p1.val) % 2 ^ 64 := by
              rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), core.num.I64.wrapping_add_val_eq]
              simp only [IScalar.size, IScalarTy.numBits, UScalarTy.numBits]
              exact_mod_cast Int.bmod_emod (x := v.val + p1.val) (m := 2 ^ 64)
            have h2 : -2 ^ 63 ≤ v.val ∧ v.val < 2 ^ 63 := v.hBounds
            simp only [big, ← getElem!_pos rest.x.val j.val hj ▸ ea, ← ev, ge_iff_le, UScalar.le_equiv, le_abs]
            omega
          have := or_flag r (decide (IScalar.hcast .U64 (core.num.I64.wrapping_add v p1) ≥ s1)) hr
          exact ⟨this.1, this.2.trans (by rw [decide_eq_true_iff, test, or_assoc, Nat.exists_lt_succ_right (p := big j.val)])⟩
        · intro it it' r e hr
          simp only [check.long_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, hN ▸ hr⟩
      step with inner as ⟨r, r1, r2⟩
      exact ⟨_, rfl, r1, r2.trans (Nat.exists_lt_succ_right (p := fun j => ∃ i < 256, big j i)).symm⟩
    · intro it it' o e ho
      simp only [check.long_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using ho.2⟩
  step with outer as ⟨o, ho⟩
  rw [← ho]; simp [IScalar.eq_equiv]

theorem Row.In.plain {d : params.Derived} (h : (rowOf d).In) : KeyCheck.RowIn d := by
  have a := h.variances (rowOf d).v₁ (by simp)
  have b := h.variances (rowOf d).v₂ (by simp)
  have c := h.numbers
  simp only [rowOf, KeyCheck.rowOf] at a b c
  refine ⟨c.1, c.2.1, by rw [abs_lt]; omega, fun v hv => ?_⟩
  simp only [pairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> dsimp only <;> omega
theorem two_spec (d : params.Derived) (h : (rowOf d).In) : key.draw_variances d ⦃ a =>
    ((a.val[0]!).1.val, (a.val[0]!).2.val) = (rowOf d).v₁ ∧ ((a.val[1]!).1.val, (a.val[1]!).2.val) = (rowOf d).v₂ ⦄ := by
  refine spec_mono (KeyCheck.variances_spec d h.plain) fun a e => ?_
  obtain ⟨x, y, ea⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  rw [ea] at e ⊢
  exact ⟨(List.cons.inj e).1, (List.cons.inj (List.cons.inj e).2).1⟩
theorem three_spec (d : params.Derived) (h : (rowOf d).In) : key.three_variances d ⦃ a =>
    ((a.val[0]!).1.val, (a.val[0]!).2.val) = (rowOf d).v₁ ∧ ((a.val[1]!).1.val, (a.val[1]!).2.val) = (rowOf d).v₀ ∧
    ((a.val[2]!).1.val, (a.val[2]!).2.val) = (rowOf d).v₂ ⦄ := by
  have h0 := h.variances (rowOf d).v₀ (by simp)
  unfold key.three_variances
  step with two_spec d h as ⟨two, e1, e2⟩
  rw [← e1, ← e2]
  simp only [rowOf] at h0 ⊢
  generalize d.var0 = u at *
  obtain ⟨u1, u2⟩ := u
  dsimp only at h0
  step with read_spec two 0#usize (by decide) as ⟨p, ep⟩
  step as ⟨r, er⟩
  have er' : r.val = 256 := by simpa using er
  step as ⟨a, ea⟩
  rw [er'] at ea
  step as ⟨b, eb⟩
  step with read_spec two 1#usize (by decide) as ⟨q, eq⟩
  have ep : two.val[0]! = p := ep.symm
  have eq : two.val[1]! = q := eq.symm
  rw [ep, eq]
  simp [eb, ea]
theorem cover_spec (d : params.Derived) (h : (rowOf d).In) : check.cover d ⦃ r => r.val = cover (rowOf d) ⦄ := by
  have a := h.variances (rowOf d).v₁ (by simp)
  have b := h.variances (rowOf d).v₂ (by simp)
  obtain ⟨r0, r1⟩ := reserve_le h
  obtain ⟨c0, c1⟩ := cover_le h
  obtain ⟨-, s1, s2⟩ := h.reserve
  have smooth : params.Format.smoothing d.format ⦃ c => c.val = (rowOf d).smooth ∧ 0 ≤ c.val ∧ c.val ≤ 1200 ⦄ := by
    simp only [rowOf]
    cases d.format <;> exact (spec_ok _).2 (by decide)
  have part {n v w : ℤ} (hn : 0 ≤ n) (hw : 0 < w) (h : 8 * n ≤ w) (e : v = n) : |(v * 2 ^ 64).tdiv w| < 2 ^ 127 := by
    rw [e, Int.tdiv_eq_ediv_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact (Int.ediv_le_of_le_mul hw (show _ ≤ 2 ^ 61 * w by linarith)).trans_lt (by norm_num)
  unfold check.cover
  step with two_spec d h as ⟨v, e1, e2⟩
  obtain ⟨e11, e12⟩ := Prod.ext_iff.1 e1
  obtain ⟨e21, e22⟩ := Prod.ext_iff.1 e2
  dsimp only at e11 e12 e21 e22
  step with smooth as ⟨c, ec, c2, c3⟩
  simp only [lift, bind_tc_ok, key.SMOOTHING]
  step as ⟨m, em⟩
  have em : m.val = 1200 ^ 2 := by rw [em]; rfl
  step with read_spec v 1#usize (by decide) as ⟨x1, y1, f1⟩
  have f1 : y1.val = (rowOf d).v₂.2 := by rw [← e22, ← show _ = v.val[1]! from f1]
  have := fits128 (x := (IScalar.cast .I128 m).val * (IScalar.cast .I128 y1).val) (by rw [wide, wide, em, abs_lt]; omega)
  step as ⟨n2, g2⟩
  rw [wide, wide, em, f1] at g2
  step with read_spec v 1#usize (by decide) as ⟨x2, y2, f2⟩
  have f2 : (IScalar.cast .I128 x2).val = (rowOf d).v₂.1 := by rw [wide, ← e21, ← show _ = v.val[1]! from f2]
  step with one_spec as ⟨o, eo⟩
  step with mul_div_spec n2 o _ (by rw [f2]; omega) (by rw [eo, f2]; exact part (by omega) (by omega) s2 g2) as ⟨second, es⟩
  have := fits128 (x := 32 * (IScalar.cast .I128 c).val) (by rw [wide, abs_lt]; omega)
  step as ⟨u, eu⟩
  rw [wide] at eu
  have cc : 0 ≤ c.val * c.val ∧ c.val * c.val ≤ 1200 * 1200 := ⟨by positivity, mul_le_mul c3 c3 c2 (by norm_num)⟩
  have := fits128 (x := u.val * (IScalar.cast .I128 c).val) (by rw [wide, eu, mul_assoc, abs_lt]; omega)
  step as ⟨w, ew⟩
  rw [wide, eu, mul_assoc] at ew
  step with read_spec v 0#usize (by decide) as ⟨x3, y3, f3⟩
  have f3 : (IScalar.cast .I128 y3).val = (rowOf d).v₁.2 := by rw [wide, ← e12, ← show _ = v.val[0]! from f3]
  have g1' : w.val * (IScalar.cast .I128 y3).val = 32 * (rowOf d).smooth ^ 2 * (rowOf d).v₁.2 := by rw [ew, f3, ec, _root_.sq]
  have p0 : 0 ≤ 32 * (rowOf d).smooth ^ 2 * (rowOf d).v₁.2 := mul_nonneg (by positivity) a.1.le
  have := fits128 (x := w.val * (IScalar.cast .I128 y3).val) (by rw [g1', abs_lt]; omega)
  step as ⟨n1, g1⟩
  rw [g1'] at g1
  step with read_spec v 0#usize (by decide) as ⟨x4, y4, f4⟩
  have f4 : (IScalar.cast .I128 x4).val = (rowOf d).v₁.1 := by rw [wide, ← e11, ← show _ = v.val[0]! from f4]
  step with one_spec as ⟨o1, eo1⟩
  step with mul_div_spec n1 o1 _ (by rw [f4]; omega) (by rw [eo1, f4]; exact part p0 (by omega) s1 g1) as ⟨first, ef⟩
  have mx : core.cmp.Ord.max.trait_default core.cmp.OrdI128 first second ⦃ r => r.val = reserve (rowOf d) ⦄ := by
    rw [reserve, ← g1, ← g2, ← f2, ← f4, ← eo]
    rw [eo1, ← eo] at ef
    rw [← ef, ← es]
    step as ⟨r, e⟩
    rw [e, core.cmp.impls.OrdI128.max]
    split <;> scalar_tac
  step with mx as ⟨om, eom⟩
  step with one_spec as ⟨o2, eo2⟩
  have := fits128 (x := o2.val - om.val) (by rw [abs_lt]; omega)
  step as ⟨left, el⟩
  step with one_spec as ⟨o3, eo3⟩
  have e : (o3.val * 2 ^ 64).tdiv left.val = cover (rowOf d) := by rw [eo3, el, eo2, eom]; rfl
  exact spec_mono (div_spec o3 left (by omega) (by rw [e, abs_lt]; omega)) fun r hr => hr.trans e

end Refine.Glaze.Listed
