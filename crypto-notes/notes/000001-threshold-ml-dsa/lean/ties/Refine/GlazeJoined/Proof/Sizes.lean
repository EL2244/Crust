import Refine.GlazeJoined.Proof.Defs
import Rust.Std.Spec
/-! # The sizes that a layout gives -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

theorem Fine.small {S : Sizes} (f : Fine S) : 48 ≤ S.hash ∧ S.hash ≤ 64 ∧ 49 ≤ S.rows ∧ S.rows ≤ 76 ∧ 2 ≤ S.layers ∧ S.layers ≤ 3 ∧
    5 ≤ S.points ∧ S.points ≤ 6 ∧ S.mixes = S.points ∧ 21 ≤ S.positions ∧ S.positions ≤ 26 ∧ S.tests ≤ 19 ∧ S.wide = 4 ∧
    S.columns ≤ 101 ∧ S.across ≤ 37 ∧ S.mostNodes ≤ 256 ∧ S.fixedBits ≤ 200000 := by
  rcases f with rfl | rfl | rfl | rfl <;> decide
section
variable {p : form.Params} {S : Sizes} (f : Fine S) (h : SizesAre p S)
include f h
theorem layer_spec : p.layer ⦃ r => r.val = S.layer ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.width; have := h.points; have := usize_big
  unfold form.Params.layer Sizes.layer
  step*
theorem degree_spec : p.degree ⦃ r => r.val = S.degree ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.width; have := usize_big
  unfold form.Params.degree
  step with layer_spec f h as ⟨i, hi⟩
  unfold Sizes.degree; unfold Sizes.layer at *
  step*
theorem mask_columns_spec : p.mask_columns ⦃ r => r.val = S.wide ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.width; have := h.points; have := usize_big
  unfold form.Params.mask_columns
  step with degree_spec f h as ⟨i, hi⟩
  unfold Sizes.degree Sizes.layer at hi
  step*
  rw [r_post, s13, h.width]; omega
theorem columns_spec : p.columns ⦃ r => r.val = S.columns ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.rows; have := h.mixes; have := usize_big
  unfold form.Params.columns Sizes.columns
  step as ⟨i, hi⟩
  step with mask_columns_spec f h as ⟨j, hj⟩
  have e : p.combinations.val * j.val = S.mixes * 4 := by rw [h.mixes, hj, s13]
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  rw [s13]; omega
theorem test_length_spec : p.test_length ⦃ r => r.val = S.span ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.layers; have := h.positions; have := usize_big
  unfold form.Params.test_length Sizes.span
  step with columns_spec f h as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have e : j.val = S.across := by rw [hj, hi, h.layers]; rfl
  step*
theorem cap_bytes_spec : p.cap_bytes ⦃ r => r.val = 512 * S.hash ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have := h.leaves; have := h.hash; have := usize_big
  unfold form.Params.cap_bytes
  step as ⟨i, hi⟩
  have e : i.val = 9 := by omega
  have : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with a | a <;> omega
  have : 2 ^ 32 ≤ Usize.size := by rw [Usize.size]; rcases System.Platform.numBits_eq with a | a <;> simp [Usize.numBits, a]
  step as ⟨j, hj⟩
  rw [hj, e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
theorem most_nodes_spec : p.most_nodes ⦃ r => r.val = S.mostNodes ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := f.small
  have hp := h.positions; have hl := h.leaves; have := usize_big
  unfold form.Params.most_nodes form.Params.most_nodes_loop
  refine loop.spec_decr_nat (fun x => 14 - x.2.2.val) (fun x => x.2.2.val ≤ 14 ∧ x.2.1.val = min (2 ^ x.2.2.val) S.positions ∧
    x.1.val = ∑ d ∈ range x.2.2.val, (2 * min (2 ^ d) S.positions - min (2 ^ (d + 1)) S.positions) ∧ x.1.val ≤ 52 * x.2.2.val) _ _ _ ?_
    ⟨by simp, by simp; omega, by simp, by simp⟩
  rintro ⟨c, a, d⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  unfold form.Params.most_nodes_loop.body
  split
  · have hd : d.val < 14 := by scalar_tac
    have a1 : a.val ≤ 26 := by omega
    have e : min (2 ^ (d.val + 1)) S.positions = min (2 * a.val) S.positions := by rw [h2, pow_succ]; omega
    step as ⟨i, hi⟩
    have : (if i < p.positions then 2#usize * a else ok p.positions : Result Usize) ⦃ r => r.val = min (2 * a.val) S.positions ⦄ := by
      split <;> step*
    step with this as ⟨here, hh⟩
    step*
    refine ⟨by scalar_tac, by rw [depth1_post, e]; omega, ?_, by omega, by omega⟩
    rw [depth1_post, sum_range_succ, ← h3, e, ← h2]; omega
  · have : d.val = 14 := by scalar_tac
    simp only [spec_ok]; rw [h3, this]; rfl
theorem fixed_bits_spec : p.fixed_bits ⦃ r => r.val = S.fixedBits ⦄ := by
  have := usize_big
  have h1 := h.hash; have h2 := h.width; have h3 := h.layers; have h4 := h.points; have h5 := h.mixes; have h6 := h.positions; have h7 := h.tests
  have c := columns_spec f h; have t := test_length_spec f h; have d := degree_spec f h
  unfold form.Params.fixed_bits
  rcases f with rfl | rfl | rfl | rfl <;>
  · simp only [narrow, wide, Sizes.columns, Sizes.span, Sizes.across, Sizes.degree, Sizes.layer, Sizes.wide, Sizes.fixedBits] at *
    step with c as ⟨i, hi⟩
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; rw [h3, h6] at e2
    step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; step as ⟨i6, e6⟩; rw [h6, h3] at e5; rw [h4, e3, e1, e2, hi, h5] at e4; rw [e5, h2] at e6
    step with t as ⟨j, hj⟩
    step as ⟨i7, e7⟩; rw [h7, hj] at e7
    step as ⟨i8, e8⟩; step as ⟨i9, e9⟩
    step with d as ⟨k, hk⟩
    step as ⟨i10, e10⟩; rw [h5, hk] at e10
    step*
end
theorem proof_front_spec {l L} (h : LayoutIs l L) :
    l.proof_front ⦃ r => r.val = (L.block.fixedBits + 44 * (400 + L.rows) + 256 + 26 * L.rows + 215 + 7) / 8 ⦄ := by
  have := usize_big; obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := h.fine.1.small
  skip; obtain ⟨t1, -, -, t2, -⟩ := h.test
  have : L.rows ≤ 82 := by rcases h.known with rfl | rfl <;> decide
  unfold form.Layout.proof_front
  step as ⟨i, hi⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
  have e : i4.val = 26 := by scalar_tac
  step as ⟨i5, e5⟩; rw [e] at e5
  step as ⟨i6, e6⟩; step as ⟨i7, e7⟩
  step with fixed_bits_spec h.fine.1 h.block as ⟨j, hj⟩
  step*
theorem most_proof_spec {l L} (h : LayoutIs l L) : l.most_proof ⦃ r => r.val = L.mostProof ⦄ := by
  have := usize_big; obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := h.fine.1.small
  skip
  have : L.rows ≤ 82 := by rcases h.known with rfl | rfl <;> decide
  unfold form.Layout.most_proof Layout.mostProof
  step with proof_front_spec h as ⟨i, hi⟩
  step with most_nodes_spec h.fine.1 h.block as ⟨j, hj⟩
  have b : j.val * l.block.digest.val ≤ 256 * 64 := Nat.mul_le_mul (by omega) (by rw [h.block.hash]; omega)
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  rw [hm, hk, hi, hj, h.block.hash]
theorem key_proof_spec {l L} (h : LayoutIs l L) : l.key_proof ⦃ r => r.val = L.keyProof ⦄ := by
  have := usize_big; obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := h.fine.2.small
  unfold form.Layout.key_proof Layout.keyProof
  step with fixed_bits_spec h.fine.2 h.key as ⟨i, hi⟩
  step as ⟨i', hi'⟩
  step with most_nodes_spec h.fine.2 h.key as ⟨j, hj⟩
  have b : j.val * l.key.digest.val ≤ 256 * 64 := Nat.mul_le_mul (by omega) (by rw [h.key.hash]; omega)
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  rw [hm, hk, hi', hi, hj, h.key.hash]; rfl
theorem nats_inj {ty} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) h
theorem SizesAre.unique {p p' S} (h : SizesAre p S) (h' : SizesAre p' S) : p = p' := by
  have u {ty} {a b : UScalar ty} {n : ℕ} (x : a.val = n) (y : b.val = n) : a = b := UScalar.eq_of_val_eq (x.trans y.symm)
  cases p; cases p'
  simp only [form.Params.mk.injEq]
  exact ⟨u h.hash h'.hash, u h.width h'.width, u h.rows h'.rows, u h.layers h'.layers, u h.points h'.points, u h.mixes h'.mixes,
    u h.leaves h'.leaves, u h.positions h'.positions, u h.tests h'.tests, Std.Array.ext _ _ (nats_inj (h.work.trans h'.work.symm))⟩
/-- Two layouts with the numbers of one text are equal. -/
theorem LayoutIs.unique {l l' L} (h : LayoutIs l L) (h' : LayoutIs l' L) : l = l' := by
  have u {ty} {a b : UScalar ty} {n : ℕ} (x : a.val = n) (y : b.val = n) : a = b := UScalar.eq_of_val_eq (x.trans y.symm)
  have v {ty} {a b : IScalar ty} {n : ℤ} (x : a.val = n) (y : b.val = n) : a = b := IScalar.eq_of_val_eq (x.trans y.symm)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.test; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'.test
  have e1 := h.block.unique h'.block; have e2 := h.key.unique h'.key
  obtain ⟨_, _, ⟨⟩⟩ := l; obtain ⟨_, _, ⟨⟩⟩ := l'
  simp only [form.Layout.mk.injEq, form.Test.mk.injEq]
  exact ⟨e1, e2, u a1 b1, v a2 b2, v a3 b3, u a4 b4, v a5 b5, v a6 b6⟩
theorem secret_spec {f : form.Form} (h : Plain f) : f.secret ⦃ r => r.val = secretOf f ⦄ := by
  have := h.1
  unfold form.Form.secret secretOf form.BOUND form.LATE
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  split
  · rw [if_pos (by scalar_tac)]; simp
  · rw [if_neg (by scalar_tac)]; simp
theorem tossed_spec (f : form.Form) : f.tossed ⦃ r => r = true ↔ f.kind.val = 4 ⦄ := by
  unfold form.Form.tossed form.TOSSED
  simp only [spec_ok, decide_eq_true_eq]; scalar_tac
theorem bare_spec (f : form.Form) : f.bare ⦃ r => r = true ↔ f.kind.val = 1 ∨ f.kind.val = 4 ⦄ := by
  unfold form.Form.bare form.PLAIN
  split
  · simp only [spec_ok, true_iff]; scalar_tac
  · exact spec_mono (tossed_spec f) fun r hr => by rw [hr]; scalar_tac
theorem narrow_is : LayoutIs form.NARROW narrow := by
  unfold form.NARROW form.NARROW_BLOCK
  refine ⟨.inl rfl, ?_, ?_, ?_⟩
  · constructor <;> first | rfl | simp [narrow]
  · constructor <;> first | rfl | simp [narrow]
  · simp [narrow, sigma]
theorem wide_is : LayoutIs form.WIDE wide := by
  unfold form.WIDE form.WIDE_BLOCK form.NARROW form.NARROW_BLOCK
  refine ⟨.inr rfl, ?_, ?_, ?_⟩
  · constructor <;> first | rfl | simp [wide]
  · constructor <;> first | rfl | simp [wide]
  · simp [wide, sigma]
theorem layout_eq (f : form.Form) : f.layout = ok (if 1 ≤ f.kind.val ∧ f.kind.val ≤ 4 ∧ f.level.val = 192 then some form.NARROW
    else if 1 ≤ f.kind.val ∧ f.kind.val ≤ 3 ∧ f.level.val = 228 then some form.WIDE else none) := by
  obtain ⟨k, v⟩ := f
  unfold form.Form.layout
  by_cases a : v = 192#u8
  · subst a
    split_ifs <;> first | rfl | (exfalso; scalar_tac)
  · by_cases b : v = 228#u8
    · subst b
      split_ifs <;> first | rfl | (exfalso; scalar_tac)
    · have a' : v.val ≠ 192 := by scalar_tac
      have b' : v.val ≠ 228 := by scalar_tac
      dsimp only
      rw [if_neg (c := _ ∧ _) (by omega), if_neg (c := _ ∧ _) (by omega)]
      split_ifs <;> (try split) <;> (try split) <;> first | rfl | exact absurd rfl a | exact absurd rfl b
theorem forms : Forms := by
  intro f
  rw [layout_eq, spec_ok]
  unfold Known layoutOf
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> first | omega | rfl | exact ⟨_, rfl, narrow_is⟩ | exact ⟨_, rfl, wide_is⟩
theorem weight_spec (R : U64) (i : Usize) (hR : R.val < 2 ^ 40) (hi : i.val < 40) : range.weight R i ⦃ r => r.val = weight R.val i.val ⦄ := by
  have p : 2 ^ i.val < 2 ^ 40 := Nat.pow_lt_pow_right (by norm_num) hi
  unfold range.weight weight
  step as ⟨a, ha⟩
  have e : a.val = 2 ^ i.val := by rw [ha, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
  step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩
  rw [hd, Nat.shiftRight_eq_div_pow, hb, hc, e]
theorem negative_spec (x : I64) : range.negative x ⦃ r => r.val = if x.val < 0 then -1 else 0 ⦄ := by
  unfold range.negative
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [hj, hi]; exact Scalar.shr_sign x (by simp)
theorem split_succ (R k : ℕ) (x : ℤ) : split R (k + 1) x = if 0 < weight R k ∧ weight R k ≤ (split R k x).2 then
    ((split R k x).1 ++ [1], (split R k x).2 - weight R k) else ((split R k x).1 ++ [0], (split R k x).2) := by
  rw [split, List.range_succ, List.foldl_append]
  show List.foldl _ (split R k x) [k] = _
  generalize split R k x = p
  obtain ⟨b, y⟩ := p
  exact if_congr Iff.rfl rfl rfl
theorem weight_le {R : ℕ} (hR : R < 2 ^ 40) (i : ℕ) : weight R i ≤ 2 ^ 40 := by
  have : 0 < 2 ^ i := by positivity
  unfold weight
  rw [Nat.div_le_iff_le_mul_add_pred (by positivity), pow_succ]; nlinarith
/-- On each word x the bits are zero or one. If x is below 2^62 in size they are those of the text. The result is zero just if nothing is left. -/
theorem split_spec (x : I64) (R : U64) (out : Slice U8) (hR : R.val < 2 ^ 40) (ho : out.length ≤ 40) : range.split x R out ⦃ r v =>
    v.length = out.length ∧ (∀ b ∈ v.val, b.val ≤ 1) ∧ (r.val = 0 ↔ (split R.val out.length x.val).2 = 0) ∧
    (|x.val| < 2 ^ 62 → nats v.val = (split R.val out.length x.val).1) ⦄ := by
  let I (k : ℕ) (s : Slice U8 × I64) : Prop := s.1.length = out.length ∧ (∀ b ∈ s.1.val.take k, b.val ≤ 1) ∧
    (-2 ^ 62 < x.val → -2 ^ 62 < s.2.val ∧ s.2.val = (split R.val k x.val).2 ∧ nats (s.1.val.take k) = (split R.val k x.val).1) ∧
    (x.val ≤ -2 ^ 62 → (split R.val k x.val).2 = x.val ∧ (s.2.val ≤ -2 ^ 62 ∨ 2 ^ 62 + (40 - k) * 2 ^ 40 ≤ s.2.val))
  have loop : range.split_loop ⟨0#usize, out.len⟩ R out x ⦃ s => I out.length s ⦄ := by
    unfold range.split_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨rfl, by simp, fun h => ⟨h, rfl, rfl⟩, fun h => ⟨rfl, .inl h⟩⟩ ?_ ?_
    · rintro i it it' ⟨v, left⟩ hi e ⟨h1, h2, h3, h4⟩
      have hi : i.val < out.length := by simpa using hi
      dsimp only at h1 h2 h3 h4 ⊢
      unfold range.split_loop.body
      simp only [e, bind_tc_ok]
      step with weight_spec R i hR (by omega) as ⟨u, hu⟩
      have b := weight_le hR i.val
      step as ⟨w, hw⟩
      have ew : w.val = weight R.val i.val := by
        rw [hw, UScalar.hcast_val_eq, hu, Int.bmod_def]; simp only [IScalarTy.I64_numBits_eq]; split_ifs <;> omega
      step as ⟨d, hd⟩
      have ed : d.val = Int.bmod (left.val - w.val) (2 ^ 64) := by rw [hd, core.num.I64.wrapping_sub_val_eq]
      step with negative_spec d as ⟨n, hn⟩
      step as ⟨n', hn'⟩
      have en : n'.val = if 0 ≤ d.val then -1 else 0 := by
        rw [hn']
        by_cases c : d.val < 0
        · rw [show n = (-1)#i64 from IScalar.eq_of_val_eq (by rw [hn, if_pos c]; rfl), if_neg (by omega)]; decide
        · rw [show n = 0#i64 from IScalar.eq_of_val_eq (by rw [hn, if_neg c]; rfl), if_pos (by omega)]; decide
      step as ⟨m, hm⟩
      step with negative_spec m as ⟨p, hp⟩
      step as ⟨t, ht⟩
      have et : t.val = if 0 ≤ d.val ∧ 0 < w.val then -1 else 0 := by
        rw [ht, (Scalar.sign_and en p).1, hp, hm]; split_ifs <;> omega
      step as ⟨a, ha⟩
      have ea : a.val = if 0 ≤ d.val ∧ 0 < w.val then w.val else 0 := by rw [ha, (Scalar.sign_and et w).2]
      step as ⟨l', hl'⟩
      have el : l'.val = Int.bmod (left.val - a.val) (2 ^ 64) := by rw [hl', core.num.I64.wrapping_sub_val_eq]
      step as ⟨o, ho'⟩
      have eo : o.val = if 0 ≤ d.val ∧ 0 < w.val then 1 else 0 := by rw [ho', (Scalar.sign_and et 1#i64).1]; rfl
      step as ⟨y, hy⟩
      have ey : y.val = if 0 ≤ d.val ∧ 0 < w.val then 1 else 0 := by
        have : (y.val : ℤ) = o.val % 2 ^ 8 := by rw [hy, IScalar.hcast_val_eq]; simp; omega
        rw [eo] at this; split_ifs at this ⊢ <;> omega
      step as ⟨v', hv'⟩
      have tk : v'.val.take (i.val + 1) = v.val.take i.val ++ [y] := by
        rw [hv', Slice.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by scalar_tac)]; rfl
      have lo : -2 ^ 63 ≤ left.val ∧ left.val < 2 ^ 63 := by have := left.hBounds; scalar_tac
      simp only [Int.bmod_def] at ed el
      refine ⟨_, rfl, by rw [hv']; simpa using h1, ?_, fun c => ?_, fun c => ?_⟩ <;> dsimp only
      · rw [tk]; intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact h2 z hz
        · rw [List.mem_singleton.1 hz, ey]; split_ifs <;> omega
      · obtain ⟨c1, c2, c3⟩ := h3 c
        rw [tk, nats_append, c3, split_succ, ← c2, ← ew]
        have ed' : d.val = left.val - w.val := by split_ifs at ed <;> omega
        by_cases k : 0 ≤ d.val ∧ 0 < w.val
        · rw [if_pos k] at ea ey
          rw [if_pos (by omega)]
          exact ⟨by split_ifs at el <;> omega, by split_ifs at el <;> omega, by simp [nats, ey]⟩
        · rw [if_neg k] at ea ey
          rw [if_neg (by omega)]
          exact ⟨by split_ifs at el <;> omega, by split_ifs at el <;> omega, by simp [nats, ey]⟩
      · obtain ⟨c1, c2⟩ := h4 c
        rw [split_succ, c1, if_neg (by omega)]
        refine ⟨rfl, ?_⟩
        push_cast
        split_ifs at ea ed el <;> omega
    · rintro it it' ⟨v, left⟩ e hs
      unfold range.split_loop.body
      simp only [e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by simpa using hs⟩
  unfold range.split
  step with loop as ⟨v, left, h1, h2, h3, h4⟩
  step as ⟨r, hr⟩
  have er : (r.val : ℤ) = left.val % 2 ^ 64 := by rw [hr, IScalar.hcast_val_eq]; simp; omega
  have lo : -2 ^ 63 ≤ left.val ∧ left.val < 2 ^ 63 := by have := left.hBounds; scalar_tac
  have tk : v.val.take out.length = v.val := List.take_of_length_le (by rw [← h1])
  rw [tk] at h2 h3
  refine ⟨h1, h2, ?_, fun c => (h3 (by rw [abs_lt] at c; omega)).2.2⟩
  by_cases c : -2 ^ 62 < x.val
  · rw [← (h3 c).2.1]; omega
  · obtain ⟨c1, c2⟩ := h4 (by omega)
    rw [c1]; omega

end Refine.GlazeJoined
