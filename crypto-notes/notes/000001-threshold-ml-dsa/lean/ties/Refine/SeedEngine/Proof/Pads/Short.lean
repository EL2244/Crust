import Refine.SeedEngine.Proof.Pads.Values
/-! # Pads of residues modulo p -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open ControlFlow Rust.Scalar
namespace Pads

theorem belowP_now {t i} (h : double t i < 1021) : belowP t i = some (double t i, i + 2) := by
  have e : ∃ k, double t (i + 2 * k) < 1021 := ⟨0, h⟩
  rw [belowP, dif_pos e, (Nat.find_eq_zero e).2 h]; rfl
theorem belowP_later {t i} (h : ¬ double t i < 1021) : belowP t i = belowP t (i + 2) := by
  have a : ∀ k, i + 2 * (k + 1) = i + 2 + 2 * k := fun k => by omega
  by_cases e : ∃ k, double t (i + 2 + 2 * k) < 1021
  · have e' : ∃ k, double t (i + 2 * k) < 1021 := let ⟨k, hk⟩ := e; ⟨k + 1, a k ▸ hk⟩
    have f : Nat.find e' = Nat.find e + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨a _ ▸ Nat.find_spec e, fun k hk => ?_⟩
      cases k with
      | zero => exact h
      | succ k => rw [a]; exact Nat.find_min e (by omega)
    rw [belowP, belowP, dif_pos e, dif_pos e', f, a]
  · rw [belowP, belowP, dif_neg e, dif_neg]
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact h hk
    | succ k => exact e ⟨k, a k ▸ hk⟩
theorem belowP_facts {t i x j} (e : belowP t i = some (x, j)) : x < 1021 ∧ i + 2 ≤ j := by
  unfold belowP at e
  split at e
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨Nat.find_spec h, by omega⟩
  · cases e
theorem manyBelowP_facts {t n i l j} (e : manyBelowP t n i = some (l, j)) :
    l.length = n ∧ (∀ x ∈ l, x < 1021) ∧ i + 2 * n ≤ j := by
  induction n generalizing i l with
  | zero => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); simp
  | succ n ih =>
    rw [manyBelowP, Option.bind_eq_some_iff] at e
    obtain ⟨⟨x, k⟩, e1, e2⟩ := e
    obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
    obtain ⟨a, b⟩ := belowP_facts e1
    obtain ⟨c, d, f⟩ := ih e3
    exact ⟨by simp [c], by simpa using ⟨a, d⟩, by dsimp only at f; omega⟩
theorem short_pass {t r i l j} (e : manyBelowP t r i = some (l, j)) (c : ℕ) (h : c ≤ r) :
    ∃ l', l = good 1021 (fun k => double t (i + 2 * k)) c ++ l' ∧
      manyBelowP t (r - (good 1021 (fun k => double t (i + 2 * k)) c).length) (i + 2 * c) = some (l', j) := by
  induction c with
  | zero => exact ⟨l, rfl, e⟩
  | succ c ih =>
    obtain ⟨l', e1, e2⟩ := ih (by omega)
    have := good_le 1021 (fun k => double t (i + 2 * k)) c
    rw [good_succ, show i + 2 * (c + 1) = i + 2 * c + 2 by omega]
    generalize good 1021 (fun k => double t (i + 2 * k)) c = K at *
    obtain ⟨u, hu⟩ : ∃ u, r - K.length = u + 1 := ⟨r - K.length - 1, by omega⟩
    rw [hu, manyBelowP] at e2
    split
    · rename_i p
      rw [belowP_now p, Option.bind_some] at e2
      obtain ⟨⟨l'', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
      refine ⟨l'', by simp [e1], ?_⟩
      rw [List.length_append, List.length_singleton, show r - (K.length + 1) = u by omega]; exact e3
    · rename_i p
      rw [belowP_later p] at e2
      exact ⟨l', by simp [e1], by rw [List.append_nil, hu, manyBelowP]; exact e2⟩
theorem double_eq (t : Tape) (i : ℕ) : double t i = (t i).val + (t (i + 1)).val % 4 * 2 ^ 8 := by
  have : read t i 2 = [t i, t (i + 1)] := by simp [Refine.Mldsa.read, List.ofFn_succ]
  rw [double, this, number_cons, number_cons]
  have := (t i).isLt; have := (t (i + 1)).isLt
  show (_ + 256 * (_ + 256 * 0)) % _ = _
  omega

theorem mod_val : fp.MOD.val = 1021 := by simp [fp.MOD]
theorem once_spec (x : U32) (h : x.val < 2042) : fp.once x ⦃ r => r.val = x.val % 1021 ⦄ := by
  have hm := mod_val
  unfold fp.once
  step as ⟨y, hy⟩
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e : i.val = if x.val < fp.MOD.val then 1 else 0 := by
    rw [hi, hy]; exact top_of_sub (ty := .U32) (k := 31) rfl (by omega) (by omega)
  have m : Mask i1 (x.val < fp.MOD.val) := Mask.of_val (by rw [h1, e]; split <;> rfl)
  have e2 : i2.val = if x.val < fp.MOD.val then fp.MOD.val else 0 := by rw [h2]; exact m.and_right _
  simp only [core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, hy, core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq,
    Refine.Mldsa.size32, e2, hm]
  split <;> omega
theorem fp_add (a b : U32) (ha : a.val < 1021) (hb : b.val < 1021) : fp.add a b ⦃ r => r.val = shift 1021 true a.val b.val ⦄ := by
  unfold fp.add
  step as ⟨x, hx⟩
  have e : x.val = a.val + b.val := by
    simp only [hx, core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size32]; omega
  exact spec_mono (once_spec x (by omega)) fun r hr => by rw [hr, e]; rfl
theorem fp_sub (a b : U32) (ha : a.val < 1021) (hb : b.val < 1021) : fp.sub a b ⦃ r => r.val = shift 1021 false a.val b.val ⦄ := by
  unfold fp.sub
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have e : y.val = a.val + (1021 - b.val) := by
    simp only [hx, hy, core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U32.wrapping_sub, UScalar.wrapping_sub_val_eq,
      Refine.Mldsa.size32, mod_val]; omega
  exact spec_mono (once_spec y (by omega)) fun r hr => by rw [hr, e]; rfl

theorem shorts_fill (X : ℕ → ℕ) (b : Slice U8) (pad : Pad) (c : Usize) (hc : c.val ≤ 64) (hl : b.val.length = 2 * c.val)
    (hb : ∀ k < c.val, X k = (b.val[2 * k]!).val + (b.val[2 * k + 1]!).val % 4 * 2 ^ 8) :
    pads.shorts_loop0 ⟨0#usize, c⟩ b pad 0#u32 ⦃ r w =>
      (∀ k < c.val, (r.val[k]!).val = X k) ∧ (w.val >>> 31 = 0 ↔ ∀ k < c.val, X k < 1021) ⦄ := by
  unfold pads.shorts_loop0
  refine index_loop _ (fun n (x : Pad × U32) => (∀ k < n, (x.1.val[k]!).val = X k) ∧ (x.2.val >>> 31 = 0 ↔ ∀ k < n, X k < 1021))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨h3, h4⟩
    dsimp only at h3 h4
    simp only [pads.shorts_loop0.body, e, bind_tc_ok]
    have hq := mod_val
    have lo : o.val.length = 64 := by simp
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step as ⟨i3, i3_post⟩
    step as ⟨i4, i4_post⟩
    step as ⟨i5, i5_post⟩
    step as ⟨i6, i6_post⟩
    step as ⟨i7, i7_post⟩
    step as ⟨i8, i8_post⟩
    step as ⟨i9, i9_post⟩
    step as ⟨x, x_post⟩
    step as ⟨s, s_post⟩
    step as ⟨i17, i17_post⟩
    step as ⟨x', hx'⟩
    have ex' : x' = x := by rw [hx']; simp [s_post]
    subst ex'
    step as ⟨i18, i18_post⟩
    step as ⟨over1, over1_post⟩
    have b0 : i3.val = (b.val[2 * i.val]!).val := by
      rw [i3_post, U8.cast_U32_val_eq, i2_post, ← i1_post, getElem!_pos]
    have b1 : i7.val = (b.val[2 * i.val + 1]!).val := by
      rw [i7_post, U8.cast_U32_val_eq, i6_post, ← i4_post, ← i5_post, getElem!_pos]
    have l0 : (b.val[2 * i.val]!).val < 2 ^ 8 := UScalar.hBounds _
    have e8 : i8.val = i7.val % 2 ^ 2 := by rw [i8_post]; exact and_low rfl
    have e9 : i9.val = i8.val * 2 ^ 8 := by rw [i9_post, Nat.shiftLeft_eq, U32.size_eq]; omega
    have ex : x'.val = X i.val := by
      rw [x_post, or_high (k := 8) (by omega) e9, hb _ hi]; omega
    have xl : x'.val < 2 ^ 10 := by rw [ex, hb _ hi]; omega
    have e18 : i18.val >>> 31 = if i17.val < x'.val then 1 else 0 := by
      rw [i18_post]; exact top_of_sub (ty := .U32) (k := 31) rfl (by omega) (by omega)
    refine ⟨_, rfl, fun k hk => ?_, ?_⟩
    · rw [s_post, Array.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      · rw [← h3 k c]; simp_lists
      · rw [← ex]; simp_lists
    · rw [over1_post, UScalar.val_or, Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff, h4, Nat.forall_lt_succ_right, e18, ← ex]
      refine and_congr_right fun _ => ?_
      split <;> omega
  · rintro it it' ⟨o, w⟩ e h
    simp only [pads.shorts_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem shorts_run (t : Tape) (plus : Bool) (b : Slice U8) (s : Slice U32) (a : ℕ) (hs : s.val.length ≤ 64)
    (hb : bytes b.val = read t a (2 * s.val.length)) (hx : ∀ u < s.val.length, (s.val[u]!).val < 1021) :
    pads.shorts b s plus ⦃ k y => k.val = (good 1021 (fun k => double t (a + 2 * k)) s.val.length).length ∧
      Moved (shift 1021 plus) s.val y.val (good 1021 (fun k => double t (a + 2 * k)) s.val.length) k.val ⦄ := by
  have hq := mod_val
  have lx : (Slice.len s).val = s.val.length := by simp
  show (do
    let (pad1, w) ← pads.shorts_loop0 ⟨0#usize, Slice.len s⟩ b (Array.repeat 64#usize 0#u32) 0#u32
    tail fp.MOD fp.add fp.sub s plus pad1 w) ⦃ _ ⦄
  step with shorts_fill (fun k => double t (a + 2 * k)) b (Array.repeat 64#usize 0#u32) s.len (by omega)
    (by simpa using congrArg List.length hb) (fun k hk => by
      rw [double_eq, byte_at hb _ (by omega), byte_at hb _ (by omega), Nat.add_assoc a]) as ⟨pad, w, f1, f2⟩
  rw [lx] at f1 f2
  have := tail_spec fp.MOD (by omega) (hq ▸ fp_add) (hq ▸ fp_sub) (fun k => double t (a + 2 * k)) s plus pad w hs (hq ▸ hx) f1
    (fun k _ => (Nat.mod_lt _ (by norm_num)).trans (by norm_num)) (hq ▸ f2)
  rwa [hq] at this

end Pads
open Pads
theorem add_short_spec (W : Words64) {p n t next l j} (i : Usize) (x : alloc.vec.Vec U32) (plus : Bool) (h : Holds p n t next)
    (hi : i.val < n) (hj : j ≤ 2 ^ 56) (hx : ∀ a ∈ x.val, a.val < 1021)
    (e : manyBelowP (t i.val) x.val.length (next i.val) = some (l, j)) : pads.Pads.add p i (.Short x) plus ⦃ p' r =>
      ∃ y, r = .Short y ∧ nats y.val = moved 1021 plus (nats x.val) l ∧ Holds p' n t (Function.update next i.val j) ⦄ := by
  simp only [pads.Pads.add]
  have key := add_loop W (m := 1021) i 2#usize x plus (double (t i.val)) (f := pads.shorts)
    (fun r a l => manyBelowP (t i.val) r a = some (l, j)) (by decide) (by decide)
    (fun e => (Prod.mk.inj (Option.some.inj e)).2) (fun e => ⟨(manyBelowP_facts e).1, (manyBelowP_facts e).2.2⟩)
    (fun e c hc => short_pass e c hc) (shorts_run (t i.val) plus) h hi hj hx e
  refine spec_bind (Pₘ := _) key ?_
  rintro ⟨p', y⟩ ⟨h1, h2⟩
  exact (spec_ok _).2 ⟨y, rfl, h1, h2⟩

end Refine.SeedEngine.Proof
