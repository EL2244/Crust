import Refine.Mldsa.Proof.Basic
import Refine.Mldsa.Proof.Params
import Refine.Mldsa.Proof.Scalar
import Fips204.Proof.Rounding
/-! # Rounding and hints -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust
open Rust.Scalar

theorem rq_getElem (w : Poly) (j : ℕ) (hj : j < 256) : (rq w)[j] = fv w j := by rw [rq, Vector.getElem_ofFn]; rfl
theorem r2_getElem (h : Hint) (j : ℕ) (hj : j < 256) : (r2 h)[j] = h.val[j]! := by rw [r2, Vector.getElem_ofFn]
theorem r2_toList (h : Hint) : (r2 h).toList = h.val :=
  List.ext_getElem (by simp) fun j h1 _ => by rw [Vector.getElem_toList, r2_getElem, getElem!_pos]
theorem word_val {r : U32} (h : r.val < q) : (r.val : Fq).val = r.val := ZMod.val_cast_of_lt h
theorem word_add {x y : U32} (h : x.val + y.val < 2 ^ 32) : (core.num.U32.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, size32]; omega
theorem word_sub {x y : U32} (h : y.val ≤ x.val) : (core.num.U32.wrapping_sub x y).val = x.val - y.val := by
  have : x.val < 2 ^ 32 := x.hBounds
  rw [core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, size32]; omega
theorem word_mul {x y : U32} (h : x.val * y.val < 2 ^ 32) : (core.num.U32.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.U32.wrapping_mul, UScalar.wrapping_mul_val_eq, size32]; omega
theorem signed_val {x : U32} (h : x.val < 2 ^ 31) : (UScalar.hcast .I32 x).val = x.val := by
  simp only [UScalar.hcast_val_eq, Int.bmod_def, IScalarTy.I32_numBits_eq]; split_ifs <;> omega
theorem signed_sub {x y : I32} (h : (x.val - y.val).natAbs < 2 ^ 31) : (core.num.I32.wrapping_sub x y).val = x.val - y.val := by
  simp only [core.num.I32.wrapping_sub, IScalar.wrapping_sub_val_eq, Int.bmod_def, IScalarTy.I32_numBits_eq]
  split_ifs <;> omega
theorem bne_val (x y : U32) : (x != y) = decide ((x.val : ℤ) ≠ y.val) := by
  by_cases h : x = y
  · simp [h]
  · have : x.val ≠ y.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]
/-- The two cases of gamma2, with the numbers that hang on it. -/
theorem ParamsIs.cell_cases {p : params.Params} {P : Fips204.Params} (hp : ParamsIs p P) :
    (p.gamma2.val = 95232 ∧ p.cells.val = 44 ∧ p.cell_inverse.val = 92364889 ∧ P.gamma2 = 95232) ∨
    (p.gamma2.val = 261888 ∧ p.cells.val = 16 ∧ p.cell_inverse.val = 33587233 ∧ P.gamma2 = 261888) := by
  have g := hp.gamma2; have c := hp.cells; have ci := hp.cell_inverse
  rcases hp.stock with rfl | rfl | rfl <;> simp [q_val] at g c ci ⊢ <;> simp [g, c, ci]
theorem power2Round_range (r : Fq) : (power2Round r).1 < 1024 ∧ (power2Round r).2.natAbs ≤ 4096 := by
  have : r.val < 8380417 := r.val_lt
  simp only [power2Round, modpm, d]
  split_ifs <;> omega

@[step] theorem power2round_spec (r : U32) (h : r.val < q) :
    round.power2round r ⦃ a b => ((a.val : ℤ), b.val) = power2Round (r.val : Fq) ⦄ := by
  unfold round.power2round
  simp only [lift, bind_tc_ok]
  step*
  simp only [power2Round, modpm, d, word_val h]
  rw [q_val] at h
  simp only [Nat.shiftRight_eq_div_pow, core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, size32,
    UScalar.ofNatCore_val_eq] at r1_post
  simp only [Nat.shiftLeft_eq, U32.size, U32.numBits, UScalarTy.numBits] at i2_post
  have e1 := signed_val (x := r) (by omega)
  have e2 := signed_val (x := i2) (by omega)
  rw [signed_sub (by omega), Prod.mk.injEq]
  split_ifs <;> omega

/-- The product with cell_inverse and the shift by 44 divide by 2 gamma2. -/
theorem div_by_product {x : ℕ} (h : x < 2 ^ 24) :
    x * 92364889 / 2 ^ 44 = x / 190464 ∧ x * 33587233 / 2 ^ 44 = x / 523776 := by
  constructor <;> apply Nat.div_eq_of_lt_le <;> omega
/-- split is Decompose, with the ranges of its two parts. -/
@[step] theorem split_spec (p : params.Params) (P : Fips204.Params) (hp : ParamsIs p P) (r : U32) (h : r.val < q) :
    round.split p r ⦃ a b => ((a.val : ℤ), b.val) = decompose P (r.val : Fq) ∧ a.val < p.cells.val ∧ b.val.natAbs ≤ P.gamma2 ⦄ := by
  have dc := dec_char (p := P) (by rcases gamma2_cases hp.stock with g | g <;> simp [g]) rfl (r.val : Fq)
  rw [word_val h, highBits, lowBits] at dc
  unfold round.split
  simp only [lift, bind_tc_ok]
  generalize decompose P _ = D at dc ⊢
  rw [q_val] at h
  rcases hp.cell_cases with ⟨g, c, ci, G⟩ | ⟨g, c, ci, G⟩ <;> step*
  all_goals
    simp only [g, c, Nat.reduceSub, Nat.reduceMul] at i_post i5_post i8_post
    have e0 : (core.num.U32.wrapping_add r i).val = r.val + i.val := word_add (by omega)
    rw [Nat.shiftRight_eq_div_pow, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, size64, U32.cast_U64_val_eq, e0,
      ci, Nat.mod_eq_of_lt (by omega)] at i4_post
    have dv := div_by_product (x := r.val + i.val) (by omega)
    first | rw [dv.1, i_post] at i4_post | rw [dv.2, i_post] at i4_post
    clear dv e0
    have ek : (UScalar.cast .U32 i4).val = i4.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
    rw [i4_post] at ek
    clear i4_post
    generalize UScalar.cast .U32 i4 = k at *
    have hk : k.val ≤ p.cells.val := by omega
    rw [Nat.shiftRight_eq_div_pow, core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq, size32] at top_post
    have et : top.val = if k.val = p.cells.val then 1 else 0 := by split_ifs <;> omega
    clear top_post
    have ht : top.val ≤ 1 := by rw [et]; split_ifs <;> omega
    have em : (core.num.U32.wrapping_mul k i8).val = k.val * i8.val := word_mul (by rw [i8_post]; omega)
    have en : (core.num.U32.wrapping_mul p.cells top).val = p.cells.val * top.val := word_mul (by rw [c]; omega)
    rw [i8_post] at em
    rw [c] at en et hk
    have e1 := signed_val (x := r) (by omega)
    have e2 := signed_val (x := core.num.U32.wrapping_mul k i8) (by omega)
    have e3 := signed_val (x := top) (by omega)
    have e4 := signed_sub (x := UScalar.hcast .I32 r) (y := UScalar.hcast .I32 (core.num.U32.wrapping_mul k i8)) (by omega)
    rw [signed_sub (by omega), word_sub (by rw [en, et]; split_ifs <;> omega), e4, e1, e2, e3, em, en, et, c, Prod.ext_iff]
    simp only [G, Nat.cast_ofNat] at dc ⊢
    clear * - h ek dc
    generalize r.val = n at *
    generalize k.val = m at *
    split_ifs <;> omega

@[step] theorem decompose_spec (set : params.Set) (r : U32) (h : r.val < q) :
    round.decompose set r ⦃ a b => ((a.val : ℤ), b.val) = decompose (par set) (r.val : Fq) ⦄ := by
  unfold round.decompose
  step*
@[step] theorem make_hint_spec (set : params.Set) (z r : U32) (hz : z.val < q) (h : r.val < q) :
    round.make_hint set z r ⦃ b => b = makeHint (par set) (z.val : Fq) (r.val : Fq) ⦄ := by
  unfold round.make_hint
  step as ⟨p, hp⟩
  step as ⟨a, b, e, _, _⟩
  step as ⟨s, hs, es⟩
  step as ⟨a', b', e', _, _⟩
  simp only [makeHint, highBits, ← es, ← e, ← e', bne_val]
/-- hinted is UseHint, with the range of its value. -/
@[step] theorem hinted_spec (p : params.Params) (P : Fips204.Params) (hp : ParamsIs p P) (x : Bool) (r : U32) (h : r.val < q) :
    round.hinted p x r ⦃ a => (a.val : ℤ) = useHint P x (r.val : Fq) ∧ a.val < p.cells.val ⦄ := by
  unfold round.hinted
  step as ⟨a, b, e, ha, _⟩
  simp only [useHint, ← e, ← hp.cells]
  rcases hp.cell_cases with ⟨-, c, -⟩ | ⟨-, c, -⟩ <;> cases x <;> step* <;> simp only [c] <;> scalar_tac
@[step] theorem use_hint_spec (set : params.Set) (x : Bool) (r : U32) (h : r.val < q) :
    round.use_hint set x r ⦃ a => (a.val : ℤ) = useHint (par set) x (r.val : Fq) ⦄ := by
  unfold round.use_hint
  step*
@[step] theorem power2rounds_spec (t : Poly) (h : Red t) :
    round.power2rounds t ⦃ a b => Under 1024 a ∧ ri a = (rq t).map (fun r => (power2Round r).1) ∧
      norm1 (si b) ≤ 4096 ∧ si b = (rq t).map fun r => (power2Round r).2 ⦄ := by
  unfold round.power2rounds round.power2rounds_loop
  refine index_loop _ (fun k s => ∀ j < k, (((s.1.val[j]!).val : ℤ), (s.2.val[j]!).val) = power2Round (fv t j)) _ _ _ _
    (by simp) (fun j hj => by simp at hj) ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e hs
    simp only [round.power2rounds_loop.body, e, bind_tc_ok]
    step with read_spec t i hi as ⟨u, eu⟩
    have := eu ▸ h _ hi
    step as ⟨a, b, ea⟩
    step as ⟨x', ex⟩
    step as ⟨y', ey⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    simp only [ex, ey, set_get _ i _ j hi]
    split_ifs with c
    · rw [ea, c, eu, fv]
    · exact hs j (by omega)
  · rintro it it' ⟨x, y⟩ e hs
    simp only [round.power2rounds_loop.body, e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, ?_⟩
    show Under 1024 x ∧ ri x = _ ∧ norm1 (si y) ≤ 4096 ∧ si y = _
    have h1 (j : ℕ) (hj : j < 256) : ((x.val[j]!).val : ℤ) = _ := congrArg Prod.fst (hs j hj)
    have h2 (j : ℕ) (hj : j < 256) : (y.val[j]!).val = _ := congrArg Prod.snd (hs j hj)
    refine ⟨fun j hj => ?_, ri_ext fun j hj => ?_, (norm1_le _ _).2 fun j => ?_, si_ext fun j hj => ?_⟩
    · have := (power2Round_range (fv t j)).1
      have := h1 j hj
      omega
    · rw [Vector.getElem_map, rq_getElem]; exact h1 j hj
    · rw [Fin.getElem_fin, si_getElem, h2 j j.isLt]; exact (power2Round_range _).2
    · rw [Vector.getElem_map, rq_getElem]; exact h2 j hj
@[step] theorem high_bits_spec (set : params.Set) (w : Poly) (h : Red w) :
    round.high_bits set w ⦃ r => Under ((q - 1) / (2 * (par set).gamma2)) r ∧ ri r = (rq w).map (highBits (par set)) ⦄ := by
  unfold round.high_bits round.high_bits_loop
  step as ⟨p, hp⟩
  refine spec_mono (fill_loop _ (fun j (v : U32) => v.val < p.cells.val ∧ (v.val : ℤ) = highBits (par set) (fv w j)) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [round.high_bits_loop.body, e, bind_tc_ok]
    step with read_spec w i hi as ⟨u, eu⟩
    have := eu ▸ h _ hi
    step as ⟨a, b, ea, ha, _⟩
    step as ⟨x', ex⟩
    exact ⟨a, ha, by rw [highBits, fv, ← eu, ← ea], by rw [ex]⟩
  · intro it it' x e
    simp [round.high_bits_loop.body, e]
  · intro r hr
    refine ⟨fun j hj => hp.cells ▸ (hr.1 j (by simp) hj).1, ri_ext fun j hj => ?_⟩
    rw [Vector.getElem_map, rq_getElem]; exact (hr.1 j (by simp) hj).2
@[step] theorem low_bits_spec (set : params.Set) (w : Poly) (h : Red w) :
    round.low_bits set w ⦃ r => norm1 (si r) ≤ (par set).gamma2 ∧ si r = (rq w).map (lowBits (par set)) ⦄ := by
  unfold round.low_bits round.low_bits_loop
  step as ⟨p, hp⟩
  refine spec_mono (fill_loop _ (fun j (v : I32) => v.val.natAbs ≤ (par set).gamma2 ∧ v.val = lowBits (par set) (fv w j)) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [round.low_bits_loop.body, e, bind_tc_ok]
    step with read_spec w i hi as ⟨u, eu⟩
    have := eu ▸ h _ hi
    step as ⟨a, b, ea, _, hb⟩
    step as ⟨x', ex⟩
    exact ⟨b, hb, by rw [lowBits, fv, ← eu, ← ea], by rw [ex]⟩
  · intro it it' x e
    simp [round.low_bits_loop.body, e]
  · intro r hr
    refine ⟨(norm1_le _ _).2 fun j => ?_, si_ext fun j hj => ?_⟩
    · rw [Fin.getElem_fin, si_getElem]; exact (hr.1 j (by simp) j.isLt).1
    · rw [Vector.getElem_map, rq_getElem]; exact (hr.1 j (by simp) hj).2
@[step] theorem differences_spec (a b : Poly) :
    round.differences a b ⦃ h => r2 h = Vector.zipWith (fun x y => decide (x ≠ y)) (ri a) (ri b) ⦄ := by
  unfold round.differences round.differences_loop
  refine spec_mono (fill_loop _ (fun j (v : Bool) => v = decide (((a.val[j]!).val : ℤ) ≠ (b.val[j]!).val)) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [round.differences_loop.body, e, bind_tc_ok]
    step with read_spec a i hi as ⟨u, eu⟩
    step with read_spec b i hi as ⟨v, ev⟩
    step as ⟨x', ex⟩
    rw [ex, bne_val, eu, ev]
  · intro it it' x e
    simp [round.differences_loop.body, e]
  · intro r hr
    refine Vector.ext fun j hj => ?_
    rw [Vector.getElem_zipWith, r2_getElem, ri_getElem, ri_getElem]; exact hr.1 j (by simp) hj
@[step] theorem use_hints_spec (set : params.Set) (h : Hint) (w : Poly) (hw : Red w) :
    round.use_hints set h w ⦃ r => Under ((q - 1) / (2 * (par set).gamma2)) r ∧
      ri r = Vector.zipWith (useHint (par set)) (r2 h) (rq w) ⦄ := by
  unfold round.use_hints round.use_hints_loop
  step as ⟨p, hp⟩
  refine spec_mono (fill_loop _ (fun j (v : U32) => (v.val : ℤ) = useHint (par set) h.val[j]! (fv w j) ∧ v.val < p.cells.val) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [round.use_hints_loop.body, e, bind_tc_ok]
    step with read_spec h i hi as ⟨c, ec⟩
    step with read_spec w i hi as ⟨u, eu⟩
    have := eu ▸ hw _ hi
    step as ⟨a, ea, ha⟩
    step as ⟨x', ex⟩
    exact ⟨a, by rw [ea, ec, eu, fv], ha, by rw [ex]⟩
  · intro it it' x e
    simp [round.use_hints_loop.body, e]
  · intro r hr
    refine ⟨fun j hj => hp.cells ▸ (hr.1 j (by simp) hj).2, ri_ext fun j hj => ?_⟩
    rw [Vector.getElem_zipWith, r2_getElem, rq_getElem]; exact (hr.1 j (by simp) hj).1
@[step] theorem weight_spec (h : Hint) : round.weight h ⦃ n => n.val = (r2 h).count true ⦄ := by
  unfold round.weight round.weight_loop
  have hl : h.val.length = 256 := h.property
  refine index_loop _ (fun k (n : U32) => n.val = (h.val.take k).count true) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' n hi e hn
    have hi : i.val < 256 := hi
    have : n.val ≤ i.val := hn ▸ List.count_le_length.trans (List.length_take_le _ _)
    simp only [round.weight_loop.body, e, lift, bind_tc_ok]
    step as ⟨b, eb⟩
    refine ⟨_, rfl, ?_⟩
    have hb := b.toNat_le
    rw [word_add (by rw [UScalar.cast_fromBool_val_eq]; omega), UScalar.cast_fromBool_val_eq, hn,
      List.take_succ_eq_append_getElem (by omega), List.count_append, ← eb]
    cases b <;> rfl
  · intro it it' n e hn
    simp only [round.weight_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hn, List.take_of_length_le (by simp), ← Vector.count_toList, r2_toList]⟩

end Refine.Mldsa
