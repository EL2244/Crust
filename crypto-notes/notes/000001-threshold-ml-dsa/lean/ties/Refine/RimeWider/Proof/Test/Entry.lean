import Refine.RimeWider.Proof.Test.Weighed
import Refine.RimeWider.Proof.Test.Wide
import Refine.RimeWider.Proof.Test.Numbers
/-! # The entry of the table -/
noncomputable section
namespace Refine.RimeWider.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range)
open AllLive.Tie (slice_index signed_le signed_mono Mask.or)
open Refine.Mldsa (read_spec)
set_option exponentiation.threshold 400

/-- The variance of the pad. -/
abbrev padVar : ℤ := 2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115
/-- The score reaches edge j, for gaps from g₀ on in steps of size s. -/
def Reaches (g₀ s left : ℤ) (j : ℕ) : Prop := padVar * ((g₀ + j * s) * |g₀ + j * s|) ≤ left
theorem count_full {g₀ s left : ℤ} (hs : 0 ≤ s) {k : ℕ} (h : Reaches g₀ s left k) :
    ((range k).filter (Reaches g₀ s left)).card = k := by
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro j hj
  have : (j : ℤ) ≤ k := by exact_mod_cast (Finset.mem_range.1 hj).le
  exact le_trans (mul_le_mul_of_nonneg_left (signed_mono (by nlinarith)) (by norm_num)) h
theorem count_succ {g₀ s left : ℤ} (hs : 0 ≤ s) (k : ℕ) : ((range (k + 1)).filter (Reaches g₀ s left)).card =
    if Reaches g₀ s left k then k + 1 else ((range k).filter (Reaches g₀ s left)).card := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), count_full hs h]
  · rfl
theorem pad_variance_spec : accept.PAD_VARIANCE ⦃ v => v.val = 2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115 ⦄ := by
  unfold accept.PAD_VARIANCE
  step*

theorem matched_loop_spec (table : Slice U64) (down : U64) (size : wide.Wide) (step gap : I128) (found : U64) (last : Usize)
    {left : ℤ} {neg : Prop} [Decidable neg] (hlast : last.val + 1 = table.val.length) (hfew : last.val ≤ 1000)
    (hs : 0 ≤ step.val ∧ step.val ≤ 2 ^ 70) (hg : |gap.val| ≤ 2 ^ 100) (hdown : Mask down neg)
    (hleft : if neg then left = -(wideVal size + 1) else left = wideVal size) (hfound : found = table.val[0]!) :
    accept.matched_loop ⟨0#usize, last⟩ table down size step gap found
      ⦃ e => e = table.val[((range last.val).filter (Reaches gap.val step.val left)).card]! ⦄ := by
  unfold accept.matched_loop
  refine index_loop _ (fun k (s : I128 × U64) => s.1.val = gap.val + k * step.val ∧
    s.2 = table.val[((range k).filter (Reaches gap.val step.val left)).card]!) _ _ _ _ (by simp) (by simpa using hfound) ?_ ?_
  · rintro j it it' ⟨g, f⟩ hj e ⟨hg', hf⟩
    dsimp only at hg' hf
    have hjs : 0 ≤ (j.val : ℤ) * step.val ∧ (j.val : ℤ) * step.val ≤ 1000 * 2 ^ 70 :=
      ⟨mul_nonneg (by positivity) hs.1, mul_le_mul (by omega) hs.2 hs.1 (by norm_num)⟩
    rw [abs_le] at hg
    simp only [accept.matched_loop.body, e, bind_tc_ok, lift, core.hint.black_box]
    refine spec_bind (magnitude_spec g) ?_
    rintro ⟨a, under⟩ ⟨ha, hunder⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (product_spec a a) fun w hw => spec_bind pad_variance_spec fun v hv => ?_
    have a1 : a.val ≤ 2 ^ 101 := by omega
    refine spec_bind (times_spec w v ?_) fun w1 hw1 => spec_bind (reaches_spec size w1) fun ov hover => ?_
    · rw [hw, hv]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul a1 a1)) (by norm_num)
    have hw' : (wideVal w1 : ℤ) = padVar * g.val ^ 2 := by
      rw [hw1, hw, hv, ha]; push_cast; rw [← sq, sq_abs]; ring
    have hm : Mask ((~~~down &&& (under ||| ov)) ||| (down &&& under &&& ~~~ov)) (Reaches gap.val step.val left j.val) := by
      refine (Mask.or (hdown.not.and (Mask.or hunder hover)) ((hdown.and hunder).and hover.not)).congr ?_
      rw [Reaches, ← hg']
      exact signed_le hw' hleft
    step as ⟨j1, hj1⟩
    refine spec_bind (slice_index table j1 (by omega)) fun t1 ht1 => spec_bind (slice_index table j (by omega)) fun t0 ht0 => ?_
    refine spec_bind (I128.add_spec (by scalar_tac) (by scalar_tac)) fun d hd => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · dsimp only; rw [hd, hg']; push_cast; ring
    · dsimp only
      refine UScalar.eq_of_val_eq ?_
      have := word_lt t1; have := word_lt t0; have := word_lt f
      rw [count_succ hs.1, core.num.U64.wrapping_add_val_eq, hm.and_left, core.num.U64.wrapping_sub_val_eq, size_eq]
      show (f.val + ite _ ((t1.val + (2 ^ 64 - t0.val)) % 2 ^ 64) 0) % 2 ^ 64 = _
      split_ifs with c
      · rw [count_full hs.1 c, ← ht0] at hf; rw [← hj1, ← ht1, hf]; omega
      · rw [← hf]; omega
  · rintro it it' ⟨g, f⟩ e ⟨-, hf⟩
    simp only [accept.matched_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hf⟩

theorem signed128 (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  have := word_lt x
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem mul128 {x y : I128} {A B : ℤ} (hx : |x.val| ≤ A) (hy : |y.val| ≤ B) (h : A * B < 2 ^ 126) :
    (x * y : Result I128) ⦃ z => z.val = x.val * y.val ∧ |z.val| ≤ A * B ⦄ := by
  have k : |x.val * y.val| ≤ A * B := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have := abs_le.1 k
  exact spec_mono (I128.mul_spec (by scalar_tac) (by scalar_tac)) fun z hz => ⟨hz, hz ▸ k⟩
theorem sub128 {x y : I128} {A B : ℤ} (hx : |x.val| ≤ A) (hy : |y.val| ≤ B) (h : A + B < 2 ^ 126) :
    (x - y : Result I128) ⦃ z => z.val = x.val - y.val ∧ |z.val| ≤ A + B ⦄ := by
  have k : |x.val - y.val| ≤ A + B := (abs_sub _ _).trans (by linarith)
  have := abs_le.1 k
  exact spec_mono (I128.sub_spec (by scalar_tac) (by scalar_tac)) fun z hz => ⟨hz, hz ▸ k⟩

theorem mul_in {x y : I128} (h : -2 ^ 126 ≤ x.val * y.val ∧ x.val * y.val ≤ 2 ^ 126) : (x * y : Result I128) ⦃ z => z.val = x.val * y.val ⦄ :=
  I128.mul_spec (by scalar_tac) (by scalar_tac)
theorem sub_in {x y : I128} (h : -2 ^ 126 ≤ x.val - y.val ∧ x.val - y.val ≤ 2 ^ 126) : (x - y : Result I128) ⦃ z => z.val = x.val - y.val ⦄ :=
  I128.sub_spec (by scalar_tac) (by scalar_tac)
theorem umul_in {x y : U128} (h : x.val * y.val < 2 ^ 128) : (x * y : Result U128) ⦃ z => z.val = x.val * y.val ⦄ :=
  U128.mul_spec (by scalar_tac)
theorem nn_cells (V m : ℕ) : (0 : ℤ) ≤ 32 * V * m * m := by positivity
theorem nn_step (b D V : ℕ) : (0 : ℤ) ≤ b * D * (32 * V) := by positivity
theorem pos_side {x m V : ℤ} (h : x ≠ 0) (hm : 0 < m) (hV : 0 < V) : 0 < x ^ 2 * m ^ 2 * (32 * V) := by positivity
theorem u128_le (x : U128) : x.val ≤ 2 ^ 128 := by scalar_tac
theorem unsigned128 (x : I128) (h : 0 ≤ x.val) : ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
  have : x.val < 2 ^ 127 := by scalar_tac
  rw [IScalar.hcast_val_eq]; show ((_ % 2 ^ 128 : ℤ).toNat : ℤ) = _; omega
theorem last_spec {T : Type} (table : Slice T) (h : 1 ≤ table.val.length) :
    (Slice.len table - 1#usize : Result Usize) ⦃ n => n.val + 1 = table.val.length ⦄ := by
  step as ⟨n, hn⟩
  simp at hn; omega

theorem matched_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) {b d m : ℕ} {tab : List ℕ} (e : ρ.test = .matched b d m tab)
    (B Dn M : U64) (hB : B.val = b) (hD : Dn.val = d) (hM : M.val = m) (table : Slice U64) (ht : nats table.val = tab)
    (p s : I128) (pad : I64) (hp : |p.val| ≤ 2 ^ 80) (hs : 0 ≤ s.val) (hroom : d ^ 2 * s.val < b ^ 2 * ρ.D ^ 2 * (32 * ρ.V)) :
    accept.matched x (Array.make 3#usize [B, Dn, M]) table p s pad ⦃ r => r.val = tab[((range (20 * m + 1)).filter
      (Reaches (-10 * m * (b * ρ.D * (32 * ρ.V)) - m * d * p.val) (b * ρ.D * (32 * ρ.V))
        (pad.val * |pad.val| * m ^ 2 * (32 * ρ.V) * (b ^ 2 * ρ.D ^ 2 * (32 * ρ.V) - d ^ 2 * s.val)))).card]! ⦄ := by
  obtain ⟨b1, b2, d1, d2, m1, hlen, D1, D2, V1, V2⟩ := matched_row h.listed e
  have hl : table.val.length = 20 * m + 2 := by rw [← hlen, ← ht, nats_length]
  have nn {a : ℕ} {A : ℤ} {y : I128} (hy : y.val = a) (ha : (a : ℤ) ≤ A) : |y.val| ≤ A := by rw [hy, Nat.abs_cast]; exact ha
  unfold accept.matched
  simp only [lift, bind_tc_ok]
  have eV : (UScalar.hcast .I128 x.variance).val = ρ.V := by rw [signed128, h.session.1]
  generalize UScalar.hcast .I128 x.variance = V at eV ⊢
  refine spec_bind (mul128 (A := 32) (B := 2 ^ 26) (by simp) (nn eV (by omega)) (by norm_num)) fun z ⟨ez, bz⟩ => ?_
  have ez : z.val = 32 * ρ.V := by rw [ez, eV]; rfl
  refine spec_bind (read_spec _ _ (by simp)) fun B' eB => ?_
  obtain rfl : B' = B := eB
  refine spec_bind (read_spec _ _ (by simp)) fun M' eM => ?_
  obtain rfl : M' = M := eM
  refine spec_bind (read_spec _ _ (by simp)) fun D' eD => ?_
  obtain rfl : D' = Dn := eD
  have eb : (UScalar.hcast .I128 B').val = b := by rw [signed128, hB]
  have em : (UScalar.hcast .I128 M').val = m := by rw [signed128, hM]
  have ed : (UScalar.hcast .I128 D').val = d := by rw [signed128, hD]
  generalize UScalar.hcast .I128 B' = b' at eb ⊢
  generalize UScalar.hcast .I128 M' = m' at em ⊢
  generalize UScalar.hcast .I128 D' = d' at ed ⊢
  refine spec_bind (scale_spec h) fun sc hsc => ?_
  have es : (core.convert.num.FromI128I64.from sc).val = ρ.D := by rw [wide64, hsc]
  generalize core.convert.num.FromI128I64.from sc = S at es ⊢
  have bb := nn (A := 2 ^ 9) eb (by omega)
  have bm := nn (A := 20) em (by omega)
  have bd := nn (A := 10000) ed (by omega)
  have bS := nn (A := 2 ^ 22) es (by omega)
  refine spec_bind (mul128 bb bb (by norm_num)) fun i5 ⟨e5, b5⟩ => spec_bind (mul128 b5 bS (by norm_num)) fun i6 ⟨e6, b6⟩ => ?_
  refine spec_bind (mul128 b6 bS (by norm_num)) fun i7 ⟨e7, b7⟩ => spec_bind (mul128 b7 bz (by norm_num)) fun i8 ⟨e8, b8⟩ => ?_
  have e8 : i8.val = b ^ 2 * ρ.D ^ 2 * (32 * ρ.V) := by rw [e8, e7, e6, e5, eb, es, ez]; ring
  refine spec_bind (mul128 bd bd (by norm_num)) fun i9 ⟨e9, b9⟩ => ?_
  have e9 : i9.val = d ^ 2 := by rw [e9, ed, sq]
  have k10 : 0 ≤ i9.val * s.val ∧ i9.val * s.val < i8.val := ⟨by rw [e9]; exact mul_nonneg (sq_nonneg _) hs, by rw [e9, e8]; exact hroom⟩
  rw [abs_le] at b8
  norm_num at b8
  refine spec_bind (mul_in (by omega)) fun i10 e10 => ?_
  refine spec_bind (sub_in (by omega)) fun room er => spec_bind (magnitude_spec room) ?_
  rintro ⟨r1, below⟩ ⟨e1, hb⟩
  have z0 : (UScalar.cast .U128 below).val = 0 := by rw [AllLive.Tie.up128, hb.val, if_neg (by omega)]
  simp only [uncurry_apply_pair]
  generalize UScalar.cast .U128 below = i11 at z0 ⊢
  refine spec_bind (UScalar.ShiftLeft_IScalar_spec i11 _ (2 ^ 128) (by simp) (by simp) (size_eq (ty := .U128)).symm) fun i13 ⟨e13, _⟩ => ?_
  have r2 : (r1 &&& ~~~(i11 ||| i13)).val = r1.val := by
    have : Mask (i11 ||| i13) False := Mask.of_val (by rw [UScalar.val_or, e13, z0]; simp)
    rw [this.not.and_right, if_pos not_false]
  generalize r1 &&& ~~~(i11 ||| i13) = room2 at r2 ⊢
  refine spec_bind (magnitude_spec _) ?_
  rintro ⟨ps, down⟩ ⟨eps, hdown⟩
  rw [wide64] at eps hdown
  simp only [uncurry_apply_pair]
  refine spec_bind (mul128 bz bm (by norm_num)) fun i17 ⟨e17, b17⟩ => spec_bind (mul128 b17 bm (by norm_num)) fun i18 ⟨e18, b18⟩ => ?_
  have e18 : i18.val = 32 * ρ.V * m * m := by rw [e18, e17, ez, em]
  have e19 := unsigned128 i18 (e18 ▸ nn_cells ρ.V m)
  generalize IScalar.hcast .U128 i18 = i19 at e19 ⊢
  refine spec_bind (product_spec _ _) fun w hw => ?_
  have pb : ps.val ≤ 2 ^ 63 := by have := AllLive.Tie.i64_range pad; omega
  have pp : ps.val * ps.val ≤ 2 ^ 63 * 2 ^ 63 := Nat.mul_le_mul pb pb
  refine spec_bind (umul_in (pp.trans_lt (by norm_num))) fun i20 e20 => ?_
  have wl : wideVal w ≤ 2 ^ 128 * 2 ^ 128 := by rw [hw]; exact Nat.mul_le_mul (u128_le _) (u128_le _)
  refine spec_bind (times_spec w i20 (lt_of_le_of_lt (Nat.mul_le_mul wl (e20 ▸ pp)) (by norm_num))) fun size hsize => ?_
  have esize : (wideVal size : ℤ) = pad.val ^ 2 * m ^ 2 * (32 * ρ.V) * (b ^ 2 * ρ.D ^ 2 * (32 * ρ.V) - d ^ 2 * s.val) := by
    have : (r1.val : ℤ) = b ^ 2 * ρ.D ^ 2 * (32 * ρ.V) - d ^ 2 * s.val := by rw [← e8, ← e9]; omega
    rw [hsize, hw, e20, r2, eps]; push_cast; rw [this, e19, e18, ← sq, sq_abs]; ring
  have e21 : (down &&& 1#u64).val = if pad.val < 0 then 1 else 0 := by rw [hdown.and_left]; rfl
  have pos : pad.val < 0 → 0 < (wideVal size : ℤ) := fun c => by
    have m0 : (0 : ℤ) < m := by omega
    have V0 : (0 : ℤ) < ρ.V := by omega
    rw [esize]; exact mul_pos (pos_side c.ne m0 V0) (sub_pos.2 hroom)
  refine spec_bind (less_one_spec size _ (by rw [e21]; split_ifs <;> omega) ?_) fun size1 h1 => ?_
  · rw [e21]; split_ifs with c
    · have := pos c; omega
    · omega
  refine spec_bind (mul128 bb bS (by norm_num)) fun i22 ⟨e22, b22⟩ => spec_bind (mul128 b22 bz (by norm_num)) fun st ⟨est, bst⟩ => ?_
  have est : st.val = b * ρ.D * (32 * ρ.V) := by rw [est, e22, eb, es, ez]
  refine spec_bind (mul128 (A := 10) (by simp) bm (by norm_num)) fun i23 ⟨e23, b23⟩ => ?_
  refine spec_bind (mul128 b23 bst (by norm_num)) fun i24 ⟨e24, b24⟩ => spec_bind (mul128 bm bd (by norm_num)) fun i25 ⟨e25, b25⟩ => ?_
  refine spec_bind (mul128 b25 hp (by norm_num)) fun i26 ⟨e26, b26⟩ => spec_bind (sub128 b24 b26 (by norm_num)) fun gap ⟨eg, bg⟩ => ?_
  have eg : gap.val = -10 * m * (b * ρ.D * (32 * ρ.V)) - m * d * p.val := by rw [eg, e24, e23, est, e26, e25, em, ed]; rfl
  refine spec_bind (slice_index table _ (by rw [hl]; exact Nat.succ_pos _)) fun found hf => ?_
  refine spec_bind (last_spec table (by omega)) fun last hlast => ?_
  have hlast : last.val = 20 * m + 1 := by omega
  refine spec_mono (matched_loop_spec table down size1 st gap found last (left := pad.val * |pad.val| * m ^ 2 * (32 * ρ.V) *
    (b ^ 2 * ρ.D ^ 2 * (32 * ρ.V) - d ^ 2 * s.val)) (by omega) (by omega) ⟨est ▸ nn_step b ρ.D ρ.V, (le_abs_self _).trans
      (bst.trans (by norm_num))⟩ (bg.trans (by norm_num)) hdown ?_ hf) fun r hr => ?_
  · rw [h1, e21]
    split_ifs with c
    · have := pos c
      rw [Nat.cast_sub (by omega), esize, abs_of_neg c]; push_cast; ring
    · rw [Nat.sub_zero, esize, abs_of_nonneg (not_lt.1 c)]; ring
  · rw [hr, hlast, eg, est, ← ht, nats]
    generalize hk : Finset.card _ = k
    have : k ≤ 20 * m + 1 := hk ▸ (Finset.card_filter_le _ _).trans (by simp)
    rw [getElem!_pos table.val k (by omega), getElem!_pos (table.val.map _) k (by simp; omega), List.getElem_map]

theorem accept_spec (entry coin : U64) : accept.accept entry coin ⦃ b => b.val = if coin.val < entry.val then 1 else 0 ⦄ := by
  unfold accept.accept
  simp only [bind_tc_ok, lift]
  refine spec_bind (UScalar.ShiftRight_IScalar_spec _ _ (by simp) (by simp)) fun s ⟨hs, _⟩ => (spec_ok _).2 ?_
  have a := word_lt entry; have c := word_lt coin
  have := top_of_sub (x := core.convert.num.FromU128U64.from coin) (y := core.convert.num.FromU128U64.from entry) (k := 127) rfl
    (by simp; omega) (by simp; omega)
  have hs : s.val = if coin.val < entry.val then 1 else 0 := hs.trans (by simpa using this)
  rw [UScalar.cast_val_eq, hs]; split_ifs <;> rfl
end Refine.RimeWider.Check
