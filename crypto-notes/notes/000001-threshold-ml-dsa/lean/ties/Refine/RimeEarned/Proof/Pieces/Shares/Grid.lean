import Refine.RimeEarned.Proof.Pieces.Shares.Base
import Refine.RimeEarned.Proof.Test
import Refine.RimeEarned.Proof.Rows
import Refine.RimeEarned.Proof.Bits
import Refine.RimeEarned.Proof.Signed
/-! # Loops over vectors of polynomials -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed
namespace Sh
section
omit [rime_earned.Ext]
variable {T σ : Type} [Inhabited T]
/-- A loop that writes each place of row l once. -/
theorem row_loop (v : σ → List (Array T 256#usize)) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → T → Prop)
    (l : ℕ) (s : σ) (hl : l < (v s).length)
    (hs : ∀ (j : Usize) it it' y, j.val < 256 → nextOf it = ok (some j, it') → l < (v y).length →
      ((v y)[l]!).val[j.val]! = ((v s)[l]!).val[j.val]! →
      body (it, y) ⦃ r => ∃ z u, P j.val u ∧ v z = (v y).set l (((v y)[l]!).set j u) ∧ r = cont (it', z) ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = done y ⦄) :
    loop body (⟨0#usize, 256#usize⟩, s) ⦃ r => ∃ u, (∀ j < 256, P j u.val[j]!) ∧ v r = (v s).set l u ⦄ := by
  refine index_loop body (fun k y => ∃ u : Array T 256#usize, (∀ j < k, P j u.val[j]!) ∧ (∀ j, k ≤ j → u.val[j]! = ((v s)[l]!).val[j]!) ∧
    v y = (v s).set l u) _ _ _ s (by simp) ⟨(v s)[l]!, by simp, fun _ _ => rfl, by rw [getElem!_pos _ l hl, List.set_getElem_self]⟩ ?_ ?_
  · rintro j it it' y hj e ⟨u, h1, h2, h3⟩
    have hj : j.val < 256 := hj
    have eu : (v y)[l]! = u := by rw [h3, get_set _ _ _ _ hl, if_pos rfl]
    refine spec_mono (hs j it it' y hj e (by rw [h3, List.length_set]; exact hl) (by rw [eu, h2 _ le_rfl])) ?_
    rintro _ ⟨z, w, hw, hz, rfl⟩
    have lu : j.val < u.val.length := by simpa using hj
    refine ⟨_, rfl, u.set j w, fun i hi => ?_, fun i hi => ?_, by rw [hz, eu, h3, List.set_set]⟩
    · rw [Array.set_val_eq, get_set _ _ _ _ lu]
      split_ifs with c
      exacts [c ▸ hw, h1 i (by omega)]
    · rw [Array.set_val_eq, get_set _ _ _ _ lu, if_neg (by omega), h2 i (by omega)]
  · rintro it it' y e ⟨u, h1, -, h3⟩
    exact spec_mono (hd it it' y e) fun _ h => ⟨y, h, u, h1, h3⟩
end
theorem slice_write {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ a back => a = v.val[i.val]! ∧ ∀ b, (back b).val = v.val.set i.val b ⦄ := by
  step as ⟨a, back, e, e'⟩
  exact ⟨by rw [e, getElem!_pos], fun b => by simp [e']⟩
theorem zeros_spec {ty : IScalarTy} (inst : core.clone.Clone (IScalar ty)) (h : ∀ x, inst.clone x = ok x) (z : IScalar ty) (hz : z.val = 0)
    (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 256#usize inst) (Array.repeat 256#usize z) n ⦃ v => Holds n.val v.val 0 ⦄ := by
  obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst (Array.repeat 256#usize z) fun x _ => h x)
  refine spec_mono (alloc.vec.from_elem_spec _ _ n (by rw [← e'] at e; exact e)) fun v hv => .of_at hv.2 fun l hl i hi => ?_
  rw [hv.1, getElem!_pos _ l (by simpa using hl), List.getElem_replicate, Array.repeat_val, getElem!_pos _ i (by rw [List.length_replicate]; exact hi),
    List.getElem_replicate, hz]; rfl
omit [rime_earned.Ext] in
theorem whole_le {X : ℕ → ℤ} {p c : ℕ} (h : |X p| ≤ (1024 * c : ℕ)) : |whole X p| ≤ (c + 1 : ℕ) := by
  have h' := abs_le.1 h
  have e : whole X p = (X p + 512) / 1024 := by rw [whole, Int.shiftRight_eq_div_pow]; norm_num
  rw [e, abs_le]; omega
omit [rime_earned.Ext] in
theorem size32 : I32.size = 2 ^ 32 := by simp [I32.size, I32.numBits]
omit [rime_earned.Ext] in
theorem size64 : I64.size = 2 ^ 64 := by simp [I64.size, I64.numBits]
omit [rime_earned.Ext] in
theorem round_words {d w : ℕ} {c : ℤ} (hd : d = 3 ∨ d = 105) (hc : -((2 ^ 29 * (4096 * d) : ℕ) : ℤ) ≤ c ∧ c ≤ (2 ^ 29 * (4096 * d) : ℕ))
    (hw : (w : ℤ) = c + (2048 * d + 2 ^ 42 * d)) : w / 4096 * d < 2 ^ 64 ∧ w / 4096 / d < 2 ^ 31 ∧
      ((w / 4096 / d : ℕ) : ℤ) = (c + ((4096 * d : ℕ) : ℤ) / 2) / (4096 * d : ℕ) + 2 ^ 30 := by
  rcases hd with rfl | rfl <;> omega
end Sh
open Sh
theorem add_whole_spec (sum p : Slice SignedPoly) {n k Z X} {b c : ℕ} (hs : Holds n sum.val Z) (hp : Holds k p.val X) (hk : n ≤ k)
    (hZ : Within (256 * n) b Z) (hb : b < 2 ^ 30) (hX : Within (256 * n) (1024 * c) X) (hc : c ≤ 2 ^ 10) :
    shares.add_whole sum p ⦃ r => Holds n r.val (fun j => Z j + whole X j) ∧ Within (256 * n) (b + (c + 1)) fun j => Z j + whole X j ⦄ := by
  unfold shares.add_whole shares.add_whole_loop0
  have ln := hs.1
  refine spec_mono (fill_list (·.val) _ (fun l (a : SignedPoly) => ∀ j < 256, (a.val[j]!).val = Z (256 * l + j) + whole X (256 * l + j))
    _ _ sum (by simp) (by simp) ?_ ?_) ?_
  · intro l it it' y _ hl e ly _ h2
    have hl : l.val < n := by simpa [ln] using hl
    simp only [shares.add_whole_loop0.body, e, bind_tc_ok]
    unfold shares.add_whole_loop0_loop0
    refine spec_bind (row_loop (·.val) _ (fun j (u : I32) => u.val = Z (256 * l.val + j) + whole X (256 * l.val + j)) l.val y
      (by omega) ?_ ?_) ?_
    · intro j it it' z hj e lz ez
      simp only [shares.add_whole_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (slice_read z l lz) fun a ha => spec_bind (array_index a j hj) fun i hi => ?_
      refine spec_bind (slice_read p l (by rw [hp.1]; omega)) fun a1 ha1 => spec_bind (array_index a1 j hj) fun i1 hi1 => ?_
      have e0 : i.val = Z (256 * l.val + j.val) := by rw [hi, ha, ez, h2 _ (.inr le_rfl), hs.at hl hj]
      have e1 : i1.val = X (256 * l.val + j.val) := by rw [hi1, ha1, hp.at (by omega) hj]
      have b0 := hZ (256 * l.val + j.val) (by omega)
      have b1 := hX (256 * l.val + j.val) (by omega)
      have b2 := whole_le b1
      have e2 : (core.num.I32.wrapping_add i1 512#i32).val = i1.val + 512 := add32 _ _ (by
        rw [e1]; rw [abs_le] at b1; rw [abs_lt]; push_cast at b1 ⊢; constructor <;> simp <;> omega)
      step as ⟨i3, h3⟩
      have e3 : i3.val = whole X (256 * l.val + j.val) := by rw [h3, e2, e1]; rfl
      refine spec_bind (slice_write z l lz) fun ⟨a2, back⟩ ⟨h4, h5⟩ => ?_
      step as ⟨a3, h6⟩
      refine ⟨_, _, ?_, by rw [h5, h6, h4], rfl⟩
      rw [add32, e0, e3]
      rw [e0, e3]; exact (abs_add_le _ _).trans_lt (by omega)
    · intro it it' z e
      simp [shares.add_whole_loop0_loop0.body, e]
    · rintro r ⟨u, h1, h3⟩
      exact (spec_ok _).2 ⟨_, u, h1, h3, rfl⟩
  · intro it it' y e
    simp [shares.add_whole_loop0.body, e]
  · rintro r ⟨h1, h2, -⟩
    refine ⟨.of_at (h1.trans ln) fun l hl i hi => h2 l (by simp) (by simpa [ln] using hl) i hi, fun j hj => ?_⟩
    exact (abs_add_le _ _).trans (by have := hZ j hj; have := whole_le (hX j hj); push_cast; omega)
theorem Sh.add_weighted_spec (sum : Slice Long) (w : I64) (p : Slice SignedPoly) {n Z X} (hs : Holds n sum.val Z) (hp : Holds n p.val X)
    (h : ∀ j < 256 * n, |w.val * X j| < 2 ^ 63 ∧ |Z j + w.val * X j| < 2 ^ 63) :
    shares.add_weighted sum w p ⦃ r => Holds n r.val fun j => Z j + w.val * X j ⦄ := by
  unfold shares.add_weighted shares.add_weighted_loop0
  have ln := hs.1
  refine spec_mono (fill_list (·.val) _ (fun l (a : Long) => ∀ j < 256, (a.val[j]!).val = Z (256 * l + j) + w.val * X (256 * l + j))
    _ _ sum (by simp) (by simp) ?_ ?_) ?_
  · intro l it it' y _ hl e ly _ h2
    have hl : l.val < n := by simpa [ln] using hl
    simp only [shares.add_weighted_loop0.body, e, bind_tc_ok]
    unfold shares.add_weighted_loop0_loop0
    refine spec_bind (row_loop (·.val) _ (fun j (u : I64) => u.val = Z (256 * l.val + j) + w.val * X (256 * l.val + j)) l.val y
      (by omega) ?_ ?_) ?_
    · intro j it it' z hj e lz ez
      simp only [shares.add_weighted_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (slice_read z l lz) fun a ha => spec_bind (array_index a j hj) fun i hi => ?_
      refine spec_bind (slice_read p l (by rw [hp.1]; omega)) fun a1 ha1 => spec_bind (array_index a1 j hj) fun i1 hi1 => ?_
      have e0 : i.val = Z (256 * l.val + j.val) := by rw [hi, ha, ez, h2 _ (.inr le_rfl), hs.at hl hj]
      have e1 : (core.convert.num.FromI64I32.from i1).val = X (256 * l.val + j.val) := by
        rw [core.convert.num.FromI64I32.from_val_eq, hi1, ha1, hp.at (by omega) hj]
      obtain ⟨b0, b1⟩ := h (256 * l.val + j.val) (by omega)
      have e2 := mul64 w (core.convert.num.FromI64I32.from i1) (by rw [e1]; exact b0)
      refine spec_bind (slice_write z l lz) fun ⟨a2, back⟩ ⟨h4, h5⟩ => ?_
      step as ⟨a3, h6⟩
      refine ⟨_, _, ?_, by rw [h5, h6, h4], rfl⟩
      rw [add64, e0, e2, e1]
      rw [e0, e2, e1]; exact b1
    · intro it it' z e
      simp [shares.add_weighted_loop0_loop0.body, e]
    · rintro r ⟨u, h1, h3⟩
      exact (spec_ok _).2 ⟨_, u, h1, h3, rfl⟩
  · intro it it' y e
    simp [shares.add_weighted_loop0.body, e]
  · rintro r ⟨h1, h2, -⟩
    exact .of_at (h1.trans ln) fun l hl i hi => h2 l (by simp) (by simpa [ln] using hl) i hi
theorem rounded_spec (hx : IsRow x ρ) (v : Slice Long) {n X} (hv : Holds n v.val X) (hX : Within (256 * n) (2 ^ 29 * ρ.den) X) :
    shares.rounded x v ⦃ r => Holds n r.val (ρ.rounded X) ∧ Within (256 * n) (2 ^ 29 + 1) (ρ.rounded X) ⦄ := by
  obtain ⟨ho, hd⟩ := hx.counted.odd
  have lv := hv.1
  unfold shares.rounded shares.rounded_loop0
  refine spec_bind (den_spec hx.first) fun i hi => ?_
  simp only [lift, bind_tc_ok]
  have ed : (UScalar.hcast .I64 i).val = ρ.den := by
    rw [UScalar.hcast_val_eq, hi]; exact b64 (by rw [abs_lt]; omega)
  generalize UScalar.hcast .I64 i = den at ed
  refine spec_bind (odd_spec hx.first) fun o eo => ?_
  obtain ⟨inv, ei⟩ := inverse_returns' o (by omega)
  rw [ei, bind_tc_ok]
  refine spec_bind (zeros_spec _ (fun _ => rfl) _ rfl _) fun z hz => ?_
  step as ⟨out, eout⟩
  subst eout
  have lz : out.val.length = n := hz.1.trans (by simp [lv])
  refine spec_mono (fill_list (·.val) _ (fun l (a : SignedPoly) => ∀ j < 256, (a.val[j]!).val = ρ.rounded X (256 * l + j))
    _ _ out (by simp) (by simp [lv, lz]) ?_ ?_) ?_
  · intro l it it' y _ hl e ly _ h2
    have hl : l.val < n := by simpa [lv] using hl
    simp only [shares.rounded_loop0.body, e, bind_tc_ok]
    unfold shares.rounded_loop0_loop0
    refine spec_bind (row_loop (·.val) _ (fun j (u : I32) => u.val = ρ.rounded X (256 * l.val + j)) l.val y (by omega) ?_ ?_) ?_
    · intro j it it' z hj e lz _
      simp only [shares.rounded_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (slice_read v l (by rw [hv.1]; omega)) fun a ha => spec_bind (array_index a j hj) fun c hc => ?_
      have e0 : c.val = X (256 * l.val + j.val) := by rw [hc, ha, hv.at hl hj]
      have b0 := hX (256 * l.val + j.val) (by omega)
      rw [← e0, abs_le] at b0
      step as ⟨i1, h1⟩
      have e1 : i1.val = 2048 * ρ.odd := by rw [h1, ed, hd]; simp only [Int.tdiv_eq_ediv_of_nonneg (by positivity : (0 : ℤ) ≤ ((4096 * ρ.odd : ℕ) : ℤ))]; omega
      step as ⟨i2, h2⟩
      have e2 : i2.val = 2 ^ 42 * ρ.odd := by
        rw [h2, ed, hd, Int.shiftLeft_eq, size64]; refine (b64 ?_).trans ?_
        · rw [abs_lt]; omega
        · omega
      step as ⟨i3, h3⟩
      have e4 : (core.num.I64.wrapping_add c i3).val = c.val + i3.val := add64 _ _ (by rw [abs_lt]; omega)
      have e5 : ((IScalar.hcast .U64 (core.num.I64.wrapping_add c i3)).val : ℤ) = c.val + i3.val := by
        rw [IScalar.hcast_val_eq, e4]; simp only [UScalarTy.numBits]; omega
      generalize IScalar.hcast .U64 (core.num.I64.wrapping_add c i3) = w at e5
      step as ⟨i5, h5⟩
      have e6 : i5.val = w.val / 4096 := by rw [h5, Nat.shiftRight_eq_div_pow]
      obtain ⟨r1, r2, r3⟩ := round_words (w := w.val) ho (hd ▸ b0) (by rw [e5, h3, e1, e2])
      refine spec_bind (over_spec o (by omega) ei i5 (by rw [e6, eo]; exact r1)) fun i6 h6 => ?_
      rw [eo] at h6
      have e7 : (i6.val : ℤ) = ρ.rounded X (256 * l.val + j.val) + 2 ^ 30 ∧ i6.val < 2 ^ 31 := by
        rw [Row.rounded, ← e0, hd, h6, e6]; exact ⟨r3, r2⟩
      have e8 : (UScalar.hcast .I32 i6).val = i6.val := by
        rw [UScalar.hcast_val_eq]; exact b32 (by rw [abs_lt]; omega)
      step as ⟨i8, h8⟩
      have e9 : i8.val = 2 ^ 30 := by rw [h8, size32]; rfl
      step as ⟨a1, back, h4, h5⟩
      step as ⟨a2, h7⟩
      refine ⟨_, _, ?_, by rw [h5, h7, h4, getElem!_pos z.val l.val lz]; exact alloc.vec.Vec.set_val_eq .., rfl⟩
      rw [sub32, e8, e9, e7.1]; ring
      rw [e8, e9, abs_lt]; omega
    · intro it it' z e
      simp [shares.rounded_loop0_loop0.body, e]
    · rintro r ⟨u, h1, h3⟩
      exact (spec_ok _).2 ⟨_, u, h1, h3, rfl⟩
  · intro it it' y e
    simp [shares.rounded_loop0.body, e]
  · rintro r ⟨h1, h2, -⟩
    refine ⟨.of_at (h1.trans lz) fun l hl i hi => h2 l (by simp) (by simpa [lv] using hl) i hi, fun p hp => ?_⟩
    have b0 := hX p hp
    rw [abs_le, hd] at b0
    rw [Row.rounded, abs_le, hd]
    generalize ρ.odd = d at *
    rcases ho with rfl | rfl <;> omega
end Refine.RimeEarned.Pieces
