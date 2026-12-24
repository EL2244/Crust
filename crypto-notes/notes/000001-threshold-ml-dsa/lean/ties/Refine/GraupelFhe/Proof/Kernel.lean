import Refine.GraupelFhe.Proof.Roots
/-! # The kernel's calls that work word by word, and its sums of products -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow

variable {p : ℕ} {K : kernel.portable.Portable}

/-! ## Reads, writes and loops on slices -/
section
variable {T : Type} [Inhabited T]
theorem read_spec (v : Slice T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec v i h) fun _ e => by rw [e, getElem!_pos v.val i.val h]
theorem read_array_spec {n : Usize} (v : Array T n) (i : Usize) (h : i.val < n.val) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ :=
  have h' : i.val < v.val.length := by rw [v.property]; exact h
  spec_mono (Array.index_usize_spec v i h') fun _ e => by rw [e, getElem!_pos v.val i.val h']
theorem set_get (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with c
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
/-- A loop that writes each place of a slice in turn. -/
theorem slice_loop (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (P : ℕ → T → Prop)
    (s : Slice T)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < s.val.length → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, s.len⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ j < s.val.length, P j r.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ j < k, P j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!)
    _ _ _ s (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    have hi' : i.val < s.val.length := by simpa using hi
    refine spec_mono (hs i it it' x hi' e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simp [h0], fun j hj => ?_, fun j hj => ?_⟩
    · rw [Slice.set_val_eq, set_get _ _ _ _ (by omega)]
      split_ifs with c
      · exact c ▸ hv
      · exact h1 j (by omega)
    · rw [Slice.set_val_eq, set_get _ _ _ _ (by omega), if_neg (by omega)]
      exact h2 j (by omega)
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, by simpa using h1⟩
end

/-! ## Residues -/
theorem IsModulus.neZero (hK : IsModulus K p) : NeZero p := ⟨hK.prime.ne_zero⟩
theorem eq_val [NeZero p] {r : ℕ} {y : ZMod p} (hr : r < p) (h : (r : ZMod p) = y) : r = y.val := by
  rw [← h, ZMod.val_cast_of_lt hr]
theorem mod_eq_val [NeZero p] {x : ℕ} {y : ZMod p} (h : (x : ZMod p) = y) : x % p = y.val := by
  rw [← h, ZMod.val_natCast]
theorem IsModulus.unit (hK : IsModulus K p) : (2 ^ 32 : ZMod p) * (2 ^ 32)⁻¹ = 1 := by
  have := Fact.mk hK.prime
  refine mul_inv_cancel₀ (pow_ne_zero _ fun h => ?_)
  have : (p : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) this
  have := hK.large
  omega
theorem IsModulus.mont (hK : IsModulus K p) {r x : ℕ} {y : ZMod p} (hr : r < p) (h : r * 2 ^ 32 % p = x % p)
    (hx : (x : ZMod p) = y) : r = (y * (2 ^ 32)⁻¹).val := by
  have := hK.neZero
  refine eq_val hr ?_
  have h' : ((r * 2 ^ 32 : ℕ) : ZMod p) = x := (ZMod.natCast_eq_natCast_iff' _ _ _).2 h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [← hx, ← h', mul_assoc, hK.unit, mul_one]
theorem montgomery_mod (hK : IsModulus K p) (x : U64) (y : ZMod p) (hx : x.val < 2 ^ 33 * p) (hy : (x.val : ZMod p) = y) :
    kernel.portable.montgomery x K.p K.inverse ⦃ r => r.val = (y * (2 ^ 32)⁻¹).val ⦄ := by
  have hv := hK.val
  refine spec_mono (montgomery_spec x K.p K.inverse (hv ▸ hK.small) (hv ▸ hK.inverse) (hv ▸ hx)) fun r h => ?_
  rw [hv] at h
  exact hK.mont h.1 h.2 hy
theorem reduce_mod (hK : IsModulus K p) (a : U32) (y : ZMod p) (ha : a.val < 2 * p) (hy : (a.val : ZMod p) = y) :
    kernel.portable.reduce a K.p ⦃ r => r.val = y.val ⦄ := by
  have hv := hK.val
  have := hK.small
  have := hK.neZero
  refine spec_mono (reduce_spec a K.p (by omega) (hv ▸ ha)) fun r h => ?_
  rw [h, hv, mod_eq_val hy]
theorem shoup_mod (hK : IsModulus K p) (a : U32) (w : U32 × U32) (x y : ZMod p) (hw : IsFactor w x) (hy : (a.val : ZMod p) = y) :
    kernel.portable.shoup a w K.p ⦃ r => r.val = (x * y).val ⦄ := by
  have hv := hK.val
  have := hK.neZero
  refine spec_mono (shoup_spec a w K.p (hv ▸ hK.small) (by rw [hw.1, hv]; exact x.val_lt) (by rw [hw.2, hw.1, hv])) fun r h => ?_
  rw [h, hv]
  exact mod_eq_val (by rw [Nat.cast_mul, hy, hw.1, ZMod.natCast_zmod_val, mul_comm])
theorem add_word (hK : IsModulus K p) {a b : U32} {x y : ZMod p} (ha : a.val = x.val) (hb : b.val = y.val) :
    (core.num.U32.wrapping_add a b).val < 2 * p ∧ ((core.num.U32.wrapping_add a b).val : ZMod p) = x + y := by
  have := hK.neZero
  have := hK.small
  have := x.val_lt
  have := y.val_lt
  have e : (core.num.U32.wrapping_add a b).val = x.val + y.val := by
    rw [core.num.U32.wrapping_add_val_eq, sz32]; omega
  exact ⟨by omega, by rw [e]; simp⟩
theorem sub_word (hK : IsModulus K p) {a b : U32} {x y : ZMod p} (ha : a.val = x.val) (hb : b.val = y.val) :
    (core.num.U32.wrapping_sub (core.num.U32.wrapping_add a K.p) b).val < 2 * p ∧
      ((core.num.U32.wrapping_sub (core.num.U32.wrapping_add a K.p) b).val : ZMod p) = x - y := by
  have := hK.neZero
  have := hK.small
  have := hK.val
  have := x.val_lt
  have := y.val_lt
  have e : (core.num.U32.wrapping_sub (core.num.U32.wrapping_add a K.p) b).val + y.val = x.val + p := by
    rw [core.num.U32.wrapping_sub_val_eq, core.num.U32.wrapping_add_val_eq, sz32]; omega
  refine ⟨by omega, eq_sub_of_add_eq ?_⟩
  simpa using congrArg (Nat.cast : ℕ → ZMod p) e
theorem product_word (hK : IsModulus K p) {a b : U32} {x y : ZMod p} (ha : a.val = x.val) (hb : b.val = y.val) :
    (do let i ← UScalar.cast .U64 a * UScalar.cast .U64 b; kernel.portable.montgomery i K.p K.inverse) ⦃ r =>
      r.val = (x * y * (2 ^ 32)⁻¹).val ⦄ := by
  have := hK.neZero
  have := hK.small
  have h1 := x.val_lt
  have h2 := y.val_lt
  have hm : a.val * b.val < 2 ^ 33 * p := by rw [ha, hb]; exact Nat.mul_lt_mul'' (by omega) h2
  have : (UScalar.cast .U64 a).val * (UScalar.cast .U64 b).val ≤ U64.max := by rw [up64, up64, U64.max_eq]; omega
  step as ⟨i, hi⟩
  rw [up64, up64] at hi
  exact montgomery_mod hK i _ (hi ▸ hm) (by rw [hi, ha, hb]; simp)

/-! ## Calls that work word by word -/
@[step] theorem Portable.p_spec (hK : IsModulus K p) : kernel.portable.Portable.impl.p K ⦃ r => r.val = p ⦄ := by
  simp [kernel.portable.Portable.impl.p, hK.val]
@[step] theorem Portable.r_spec (hK : IsModulus K p) : kernel.portable.Portable.impl.r K ⦃ r => r.val = 2 ^ 32 % p ⦄ := by
  simp only [kernel.portable.Portable.impl.r, spec_ok, up64, hK.r]
@[step] theorem Portable.mul_spec (hK : IsModulus K p) (out a b : Slice U32) (f g : ℕ → ZMod p)
    (ha : Pre a.val out.val.length f) (hb : Pre b.val out.val.length g) :
    kernel.portable.Portable.mul K out a b ⦃ r => Res r.val out.val.length fun k => f k * g k * (2 ^ 32)⁻¹ ⦄ := by
  unfold kernel.portable.Portable.mul kernel.portable.Portable.mul_loop
  have := ha.1
  have := hb.1
  step
  step
  refine slice_loop _ (fun k v => v.val = (f k * g k * (2 ^ 32)⁻¹).val) out ?_ ?_
  · intro i it it' x hi e hx _
    simp only [kernel.portable.Portable.mul_loop.body, e, bind_tc_ok, lift]
    step with read_spec as ⟨x1, e1⟩
    step with read_spec as ⟨x2, e2⟩
    obtain ⟨t, et, ht⟩ := spec_imp_exists (product_word hK (e1 ▸ ha.2 _ hi) (e2 ▸ hb.2 _ hi))
    rw [← bind_assoc, et, bind_tc_ok]
    step as ⟨s, es⟩
    exact ⟨t, ht, by rw [es]⟩
  · intro it it' x e
    simp [kernel.portable.Portable.mul_loop.body, e]
@[step] theorem Portable.mac_spec (hK : IsModulus K p) (out a b : Slice U32) (n : ℕ) (e f g : ℕ → ZMod p)
    (ho : Res out.val n e) (ha : Pre a.val n f) (hb : Pre b.val n g) :
    kernel.portable.Portable.mac K out a b ⦃ r => Res r.val n fun k => e k + f k * g k * (2 ^ 32)⁻¹ ⦄ := by
  unfold kernel.portable.Portable.mac kernel.portable.Portable.mac_loop
  obtain ⟨rfl, ho⟩ := ho
  have := ha.1
  have := hb.1
  step
  step
  refine slice_loop _ (fun k v => v.val = (e k + f k * g k * (2 ^ 32)⁻¹).val) out ?_ ?_
  · intro i it it' x hi e hx h0
    simp only [kernel.portable.Portable.mac_loop.body, e, bind_tc_ok, lift]
    step with read_spec as ⟨x1, e1⟩
    step with read_spec as ⟨x2, e2⟩
    obtain ⟨t, et, ht⟩ := spec_imp_exists (product_word hK (e1 ▸ ha.2 _ hi) (e2 ▸ hb.2 _ hi))
    rw [← bind_assoc, et, bind_tc_ok]
    step with read_spec as ⟨x3, e3⟩
    obtain ⟨h1, h2⟩ := add_word hK (a := x3) (by rw [e3, h0]; exact ho _ hi) ht
    step with reduce_mod hK _ _ h1 h2 as ⟨v, hv⟩
    step as ⟨s, es⟩
    exact ⟨v, hv, by rw [es]⟩
  · intro it it' x e
    simp [kernel.portable.Portable.mac_loop.body, e]
@[step] theorem Portable.add_spec (hK : IsModulus K p) (a b : Slice U32) (n : ℕ) (f g : ℕ → ZMod p)
    (ha : Res a.val n f) (hb : Pre b.val n g) : kernel.portable.Portable.add K a b ⦃ r => Res r.val n fun k => f k + g k ⦄ := by
  unfold kernel.portable.Portable.add kernel.portable.Portable.add_loop
  obtain ⟨rfl, ha⟩ := ha
  have := hb.1
  step
  refine slice_loop _ (fun k v => v.val = (f k + g k).val) a ?_ ?_
  · intro i it it' x hi e hx h0
    simp only [kernel.portable.Portable.add_loop.body, e, bind_tc_ok, lift]
    step with read_spec as ⟨x1, e1⟩
    step with read_spec as ⟨x2, e2⟩
    obtain ⟨h1, h2⟩ := add_word hK (a := x1) (b := x2) (by rw [e1, h0]; exact ha _ hi) (e2 ▸ hb.2 _ hi)
    step with reduce_mod hK _ _ h1 h2 as ⟨v, hv⟩
    step as ⟨s, es⟩
    exact ⟨v, hv, by rw [es]⟩
  · intro it it' x e
    simp [kernel.portable.Portable.add_loop.body, e]
@[step] theorem Portable.sub_spec (hK : IsModulus K p) (a b : Slice U32) (n : ℕ) (f g : ℕ → ZMod p)
    (ha : Res a.val n f) (hb : Pre b.val n g) : kernel.portable.Portable.sub K a b ⦃ r => Res r.val n fun k => f k - g k ⦄ := by
  unfold kernel.portable.Portable.sub kernel.portable.Portable.sub_loop
  obtain ⟨rfl, ha⟩ := ha
  have := hb.1
  step
  refine slice_loop _ (fun k v => v.val = (f k - g k).val) a ?_ ?_
  · intro i it it' x hi e hx h0
    simp only [kernel.portable.Portable.sub_loop.body, e, bind_tc_ok, lift]
    step with read_spec as ⟨x1, e1⟩
    step with read_spec as ⟨x2, e2⟩
    obtain ⟨h1, h2⟩ := sub_word hK (a := x1) (b := x2) (by rw [e1, h0]; exact ha _ hi) (e2 ▸ hb.2 _ hi)
    step with reduce_mod hK _ _ h1 h2 as ⟨v, hv⟩
    step as ⟨s, es⟩
    exact ⟨v, hv, by rw [es]⟩
  · intro it it' x e
    simp [kernel.portable.Portable.sub_loop.body, e]
@[step] theorem Portable.smul_spec (hK : IsModulus K p) (a : Slice U32) (k : U64) (n : ℕ) (f : ℕ → ZMod p)
    (ha : Res a.val n f) : kernel.portable.Portable.smul K a k ⦃ r => Res r.val n fun j => (k.val : ZMod p) * f j ⦄ := by
  unfold kernel.portable.Portable.smul kernel.portable.scale kernel.portable.scale_loop
  obtain ⟨rfl, ha⟩ := ha
  have := hK.neZero
  have := hK.small
  have := hK.large
  step as ⟨q, hq⟩
  step as ⟨k1, h1⟩
  step as ⟨q', hq'⟩
  have : k1.val < q'.val := by rw [h1, hq, hq']; exact Nat.mod_lt _ (by omega)
  step as ⟨w, hw1, hw2⟩
  have hw : IsFactor w (k.val : ZMod p) := by
    rw [h1, hq, ← ZMod.val_natCast] at hw1 hw2
    rw [hq'] at hw2
    exact ⟨hw1, hw2⟩
  refine slice_loop _ (fun j v => v.val = ((k.val : ZMod p) * f j).val) a ?_ ?_
  · intro i it it' x hi e hx h0
    simp only [kernel.portable.scale_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨x1, e1⟩
    step with shoup_mod hK x1 _ _ (f i) hw (by rw [e1, h0, ha _ hi]; simp) as ⟨v, hv⟩
    step as ⟨s, es⟩
    exact ⟨v, hv, by rw [es]⟩
  · intro it it' x e
    simp [kernel.portable.scale_loop.body, e]
@[step] theorem lifted_spec (k : Slice U64) (q : U64) (hq : 0 < q.val) (hq' : q.val < 2 ^ 32) :
    kernel.portable.lifted k q ⦃ r => r.val.length = k.val.length ∧
      ∀ j < k.val.length, r.val[j]!.val = k.val[j]!.val * 2 ^ 32 % q.val ⦄ := by
  unfold kernel.portable.lifted kernel.portable.lifted_loop
  refine spec_mono (push_loop _ (fun j x => x.val = k.val[j]!.val * 2 ^ 32 % q.val) k.len _ rfl ?_ ?_) (by simp)
  · intro i it it' v hi e hv
    have hi' : i.val < k.val.length := by simpa using hi
    simp only [kernel.portable.lifted_loop.body, e, bind_tc_ok, lift]
    step with read_spec as ⟨x1, e1⟩
    step as ⟨x2, e2⟩
    step as ⟨x3, e3⟩
    have := k.property
    step as ⟨v', ev⟩
    refine ⟨_, _, ?_, rfl, ev⟩
    have e2' : x2.val = 2 ^ 32 := by rw [e2, U64.size_eq]; rfl
    have := Nat.mod_lt (x1.val * x2.val) hq
    rw [down32, Nat.mod_eq_of_lt (by omega), e3, e1, e2']
  · intro it it' x e
    simp [kernel.portable.lifted_loop.body, e]

/-! ## Sums of products -/
/-- The first n sums hold F after j terms, under a bound that leaves room up to the next fold. -/
def Sums (n j : ℕ) (sums : Array U64 64#usize) (F : ℕ → ZMod p) : Prop :=
  ∀ t < n, sums.val[t]!.val ≤ 2 ^ 32 * p + j % 8 * (2 ^ 30 * p) ∧ (sums.val[t]!.val : ZMod p) = F t
theorem fold_mod (hK : IsModulus K p) (a : U64) :
    kernel.portable.fold a K.r ⦃ x => x.val < 2 ^ 32 * p ∧ (x.val : ZMod p) = a.val ⦄ := by
  have := hK.small
  have := hK.large
  have hr : K.r.val < p := hK.r ▸ Nat.mod_lt _ (by omega)
  refine spec_mono (fold_spec a K.r (by omega)) fun x h => ⟨?_, ?_⟩
  · have := lt64 a
    have h1 : a.val / 2 ^ 32 * K.r.val ≤ 2 ^ 32 * K.r.val := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ 32 * (K.r.val + 1) ≤ 2 ^ 32 * p := Nat.mul_le_mul_left _ hr
    omega
  · rw [h, hK.r, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div']
theorem accumulate_spec (sums : Array U64 64#usize) (a : Slice U32) (k : U32) (h : a.val.length ≤ 64)
    (hb : ∀ t < a.val.length, sums.val[t]!.val + a.val[t]!.val * k.val < 2 ^ 64) :
    kernel.portable.accumulate sums a k ⦃ r => ∀ t < a.val.length, r.val[t]!.val = sums.val[t]!.val + a.val[t]!.val * k.val ⦄ := by
  unfold kernel.portable.accumulate kernel.portable.accumulate_loop
  have : a.len ≤ kernel.portable.BLOCK := by simp only [global_simps]; scalar_tac
  step
  refine spec_mono (fill_loop _ (fun t x => x.val = sums.val[t]!.val + a.val[t]!.val * k.val) _ _ sums (by simp) (by simpa using h)
    ?_ ?_) fun r h t ht => h.1 t (by simp) (by simpa using ht)
  · intro i it it' x _ hi e _ h0
    have hi' : i.val < a.val.length := by simpa using hi
    simp only [kernel.portable.accumulate_loop.body, e, bind_tc_ok, lift]
    step with read_array_spec as ⟨x1, e1⟩
    step with read_spec as ⟨x2, e2⟩
    step as ⟨s, es⟩
    refine ⟨_, ?_, by rw [es]⟩
    have := hb _ hi'
    rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, up64, up64, sz64, e1, e2, h0 _ (.inr le_rfl)]
    omega
  · intro it it' x e
    simp [kernel.portable.accumulate_loop.body, e]
theorem fold_all_spec (hK : IsModulus K p) (sums : Array U64 64#usize) : kernel.portable.fold_all sums K.r ⦃ r =>
    ∀ t < 64, r.val[t]!.val < 2 ^ 32 * p ∧ (r.val[t]!.val : ZMod p) = sums.val[t]!.val ⦄ := by
  unfold kernel.portable.fold_all kernel.portable.fold_all_loop
  have hB : kernel.portable.BLOCK.val = 64 := by simp only [global_simps]; rfl
  refine spec_mono (fill_loop _ (fun t x => x.val < 2 ^ 32 * p ∧ (x.val : ZMod p) = sums.val[t]!.val) _ _ sums (by simp)
    (by simp [hB]) ?_ ?_) fun r h t ht => h.1 t (by simp) (by omega)
  · intro i it it' x _ hi e _ h0
    simp only [kernel.portable.fold_all_loop.body, e, bind_tc_ok]
    step with read_array_spec as ⟨x1, e1⟩
    step with fold_mod hK as ⟨v, h1, h2⟩
    step as ⟨s, es⟩
    exact ⟨v, h1, by rw [h2, e1, h0 _ (.inr le_rfl)], by rw [es]⟩
  · intro it it' x e
    simp [kernel.portable.fold_all_loop.body, e]
theorem finish_spec (hK : IsModulus K p) (out : Slice U32) (sums : Array U64 64#usize) (F : ℕ → ZMod p) (h : out.val.length ≤ 64)
    (hF : ∀ t < out.val.length, (sums.val[t]!.val : ZMod p) = F t) :
    kernel.portable.finish out sums K.p K.inverse K.r ⦃ r => Res r.val out.val.length fun t => F t * (2 ^ 32)⁻¹ ⦄ := by
  unfold kernel.portable.finish kernel.portable.finish_loop
  have : out.len ≤ kernel.portable.BLOCK := by simp only [global_simps]; scalar_tac
  step
  refine slice_loop _ (fun t v => v.val = (F t * (2 ^ 32)⁻¹).val) out ?_ ?_
  · intro i it it' x hi e hx _
    simp only [kernel.portable.finish_loop.body, e, bind_tc_ok]
    step with read_array_spec as ⟨x1, e1⟩
    step with fold_mod hK as ⟨y, h1, h2⟩
    step with montgomery_mod hK y (F i.val) (by omega) (by rw [h2, e1, hF _ hi]) as ⟨v, hv⟩
    step as ⟨s, es⟩
    exact ⟨v, hv, by rw [es]⟩
  · intro it it' x e
    simp [kernel.portable.finish_loop.body, e]
/-- One term of a sum, and the fold after each eighth term. -/
theorem term_spec {β : Type} (hK : IsModulus K p) (it : Span) (j : Usize) (sums : Array U64 64#usize) (s : Slice U32) (k : U32)
    (F : ℕ → ZMod p) (h : s.val.length ≤ 64) (hk : k.val < p) (hs : ∀ t < s.val.length, s.val[t]!.val < 2 ^ 30)
    (hF : Sums s.val.length j.val sums F) :
    (do let sums1 ← kernel.portable.accumulate sums s k
        let i ← j % 8#usize
        if i = 7#usize then do
          let sums2 ← kernel.portable.fold_all sums1 K.r
          ok (cont (it, sums2))
        else ok (cont (it, sums1)) : Result (ControlFlow (Span × Array U64 64#usize) β)) ⦃ r =>
      ∃ x, r = cont (it, x) ∧ Sums s.val.length (j.val + 1) x fun t => F t + (k.val : ZMod p) * (s.val[t]!.val : ZMod p) ⦄ := by
  have := hK.small
  have b (t : ℕ) (ht : t < s.val.length) : s.val[t]!.val * k.val ≤ 2 ^ 30 * p := Nat.mul_le_mul (hs t ht).le hk.le
  have m : j.val % 8 * (2 ^ 30 * p) ≤ 7 * (2 ^ 30 * p) := Nat.mul_le_mul_right _ (by omega)
  step with accumulate_spec sums s k h (fun t ht => by have := b t ht; have := (hF t ht).1; omega) as ⟨x, hx⟩
  have v (t : ℕ) (ht : t < s.val.length) : (x.val[t]!.val : ZMod p) = F t + (k.val : ZMod p) * (s.val[t]!.val : ZMod p) := by
    rw [hx t ht, Nat.cast_add, Nat.cast_mul, (hF t ht).2, mul_comm]
  step as ⟨i, hi⟩
  split_ifs with c
  · step with fold_all_spec hK as ⟨y, hy⟩
    exact ⟨_, rfl, fun t ht => ⟨(hy t (by omega)).1.le.trans (Nat.le_add_right _ _), (hy t (by omega)).2.trans (v t ht)⟩⟩
  · have : j.val % 8 ≠ 7 := fun q => c (UScalar.eq_of_val_eq (by rw [hi, q]; rfl))
    refine (spec_ok _).2 ⟨_, rfl, fun t ht => ⟨?_, v t ht⟩⟩
    rw [hx t ht, show (j.val + 1) % 8 = j.val % 8 + 1 by omega, Nat.add_mul]
    have := b t ht
    have := (hF t ht).1
    omega
theorem Sums.zero (n : ℕ) (h : n ≤ 64) : Sums (p := p) n 0 (Array.repeat 64#usize 0#u64) fun _ => 0 := by
  intro t ht
  have : (Array.repeat 64#usize 0#u64).val[t]!.val = 0 := by
    rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by simp; omega)]; rfl
  rw [this]; simp
/-- A loop that fills a slice in blocks of at most 64 words. -/
theorem chunk_loop (blk : Slice U32 → Usize → Result (Slice U32)) (out : Slice U32) (F : ℕ → ZMod p)
    (hb : ∀ (s : Slice U32) (d : Usize), s.val.length ≤ 64 → d.val + s.val.length ≤ out.val.length →
      blk s d ⦃ r => Res r.val s.val.length fun t => F (d.val + t) ⦄) :
    loop (fun (x : Slice U32 × Usize) =>
      if x.2 < x.1.len then do
        let i2 ← x.1.len - x.2
        let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize kernel.portable.BLOCK i2
        let e ← x.2 + i3
        let (s, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U32) x.1 ⟨x.2, e⟩
        let s1 ← blk s x.2
        ok (cont (back s1, e))
      else ok (done x.1)) (out, 0#usize) ⦃ r => Res r.val out.val.length F ⦄ := by
  have hB : kernel.portable.BLOCK.val = 64 := by simp only [global_simps]; rfl
  apply loop.spec_decr_nat (fun x => out.val.length - x.2.val) (fun x => x.1.val.length = out.val.length ∧
    x.2.val ≤ out.val.length ∧ ∀ k < x.2.val, x.1.val[k]!.val = (F k).val)
  · rintro ⟨x, d⟩ ⟨h0, h1, h2⟩
    simp only at h0 h1 h2 ⊢
    split_ifs with c
    · have c' : d.val < out.val.length := by scalar_tac
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      have v3 : i3.val = min 64 (out.val.length - d.val) := by rw [e3, ← hB, ← h0]; scalar_tac
      step as ⟨e, ee⟩
      step as ⟨s, back, s0, s1, s2⟩
      have sl : s.val.length = i3.val := by scalar_tac
      step with hb s d (by omega) (by omega) as ⟨r, hr⟩
      obtain ⟨r0, r1⟩ := hr
      refine ⟨by simp [s2, h0], by omega, fun k hk => ?_, by omega⟩
      rw [s2, Slice.setSlice!_val]
      by_cases q : k < d.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ q]; exact h2 k q
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, r1 _ (by omega)]
        simp only [Nat.add_sub_cancel' (show d.val ≤ k by omega)]
    · have c' : out.val.length ≤ d.val := by scalar_tac
      exact (spec_ok _).2 ⟨h0, fun k hk => h2 k (by omega)⟩
  · exact ⟨rfl, by simp, by simp⟩
/-- The sum of k_j times term j, over the Montgomery factor. The terms lie below 2 ^ 30, and need not lie below p. -/
@[step] theorem Portable.dot_terms_spec (hK : IsModulus K p) (out : Slice U32) (a : Slice Words) (t : kernel.portable.Terms)
    (k : Slice U32) (hk : ∀ j < k.val.length, k.val[j]!.val < p)
    (ha : ∀ j < k.val.length, ∃ h : t.first.val + j * t.step.val < a.val.length,
      t.at.val + out.val.length ≤ a.val[t.first.val + j * t.step.val].val.val.length ∧
      ∀ x ∈ a.val[t.first.val + j * t.step.val].val.val, x.val < 2 ^ 30) :
    kernel.portable.Portable.dot_terms K out a t k ⦃ r => Res (p := p) r.val out.val.length fun s =>
      (∑ j ∈ range k.val.length, (k.val[j]!.val : ZMod p) *
        ((a.val[t.first.val + j * t.step.val]?.map fun w => w.val.val[t.at.val + s]!.val).getD 0 : ℕ)) * (2 ^ 32)⁻¹ ⦄ := by
  refine chunk_loop (fun s d => kernel.portable.Portable.dot_block K s a t d k) out _ fun s d hs hd => ?_
  unfold kernel.portable.Portable.dot_block kernel.portable.Portable.dot_block_loop
  let F (n u : ℕ) : ZMod p := ∑ j ∈ range n, (k.val[j]!.val : ZMod p) *
    ((a.val[t.first.val + j * t.step.val]?.map fun w => w.val.val[t.at.val + (d.val + u)]!.val).getD 0 : ℕ)
  have key : loop (fun (x : Span × Array U64 64#usize) => kernel.portable.Portable.dot_block_loop.body K s a t d k x.1 x.2)
      (⟨0#usize, k.len⟩, Array.repeat 64#usize 0#u64) ⦃ r => r.1 = K ∧ Sums s.val.length k.val.length r.2 (F k.val.length) ⦄ := by
    refine index_loop _ (fun n x => Sums s.val.length n x (F n)) _ _ _ _ (by simp) (by simpa [F] using Sums.zero _ hs) ?_ ?_
    · intro j it it' x hj e hx
      have hj' : j.val < k.val.length := by simpa using hj
      obtain ⟨h1, h2, h3⟩ := ha _ hj'
      have b1 := a.property
      have b2 := a.val[t.first.val + j.val * t.step.val].val.property
      simp only [kernel.portable.Portable.dot_block_loop.body, e, bind_tc_ok]
      step as ⟨at', e0⟩
      step as ⟨i, e1⟩
      step as ⟨i1, e2⟩
      step as ⟨z, ez⟩
      step as ⟨v, ev⟩
      have ev' : v = a.val[t.first.val + j.val * t.step.val].val := by rw [ev, ez]; simp only [e2, e1]
      rw [← ev'] at h2 h3
      step as ⟨i3, e3⟩
      have e3' : i3.val = at'.val + s.val.length := by simpa using e3
      step as ⟨w, w0, w1⟩
      have wl : w.val.length = s.val.length := by scalar_tac
      have wv (u : ℕ) (hu : u < s.val.length) : w.val[u]! = v.val[t.at.val + (d.val + u)]! := by
        rw [w0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, e0, Nat.add_assoc]
      step with read_spec as ⟨c, ec⟩
      refine spec_mono (term_spec hK it' j x w c (F j.val) (by omega) (ec ▸ hk _ hj') (fun u hu => ?_) (wl ▸ hx)) ?_
      · rw [wv u (by omega), getElem!_pos v.val _ (by omega)]; exact h3 _ (List.getElem_mem _)
      · rintro _ ⟨y, rfl, hy⟩
        refine ⟨y, rfl, fun u hu => ⟨(hy u (by omega)).1, (hy u (by omega)).2.trans ?_⟩⟩
        simp only [F, sum_range_succ, ec, wv u hu, List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some, ev']
    · intro it it' x e hx
      simp only [kernel.portable.Portable.dot_block_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, rfl, by simpa using hx⟩
  obtain ⟨⟨K', y⟩, e, rfl, hy⟩ := spec_imp_exists key
  simp only [e, bind_tc_ok]
  exact finish_spec hK s y _ hs fun u hu => (hy u hu).2
@[step] theorem Portable.lincomb_strided_spec (hK : IsModulus K p) (out a : Slice U32) (stride : Usize) (k : Slice U64)
    (hl : ∀ j < k.val.length, j * stride.val + out.val.length ≤ a.val.length) (ha : ∀ x ∈ a.val, x.val < 2 ^ 30) :
    kernel.portable.Portable.lincomb_strided K out a stride k ⦃ r => Res (p := p) r.val out.val.length fun s =>
      ∑ j ∈ range k.val.length, (k.val[j]!.val : ZMod p) * (a.val[j * stride.val + s]!.val : ℕ) ⦄ := by
  unfold kernel.portable.Portable.lincomb_strided
  have := hK.small
  have := hK.large
  step as ⟨q, hq⟩
  step as ⟨k1, l1, v1⟩
  rw [hq] at v1
  refine chunk_loop (fun s d => kernel.portable.Portable.strided_block K s a stride d (alloc.vec.Vec.deref k1)) out _
    fun s d hs hd => ?_
  have kv : (alloc.vec.Vec.deref k1).val = k1.val := by simp [alloc.vec.Vec.deref]
  generalize alloc.vec.Vec.deref k1 = c at kv
  rw [← kv] at l1 v1
  unfold kernel.portable.Portable.strided_block kernel.portable.Portable.strided_block_loop
  let F (n u : ℕ) : ZMod p := ∑ j ∈ range n, (c.val[j]!.val : ZMod p) * (a.val[j * stride.val + (d.val + u)]!.val : ℕ)
  have key : loop (fun (x : Span × Array U64 64#usize) => kernel.portable.Portable.strided_block_loop.body K s a stride d c x.1 x.2)
      (⟨0#usize, c.len⟩, Array.repeat 64#usize 0#u64) ⦃ r => r.1 = K ∧ Sums s.val.length c.val.length r.2 (F c.val.length) ⦄ := by
    refine index_loop _ (fun n x => Sums s.val.length n x (F n)) _ _ _ _ (by simp) (by simpa [F] using Sums.zero _ hs) ?_ ?_
    · intro j it it' x hj e hx
      have hj' : j.val < k.val.length := by simpa [l1] using hj
      have h2 := hl _ hj'
      have b1 := a.property
      simp only [kernel.portable.Portable.strided_block_loop.body, e, bind_tc_ok]
      step as ⟨i, e1⟩
      step as ⟨at', e0⟩
      step as ⟨i3, e3⟩
      have e3' : i3.val = at'.val + s.val.length := by simpa using e3
      step as ⟨w, w0, w1⟩
      have wl : w.val.length = s.val.length := by scalar_tac
      have wv (u : ℕ) (hu : u < s.val.length) : w.val[u]! = a.val[j.val * stride.val + (d.val + u)]! := by
        rw [w0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, e0, e1, Nat.add_assoc]
      step with read_spec as ⟨g, eg⟩
      refine spec_mono (term_spec hK it' j x w g (F j.val) (by omega) (by rw [eg, v1 _ hj']; exact Nat.mod_lt _ (by omega))
        (fun u hu => ?_) (wl ▸ hx)) ?_
      · rw [wv u (by omega), getElem!_pos a.val _ (by omega)]; exact ha _ (List.getElem_mem _)
      · rintro _ ⟨y, rfl, hy⟩
        refine ⟨y, rfl, fun u hu => ⟨(hy u (by omega)).1, (hy u (by omega)).2.trans ?_⟩⟩
        simp only [F, sum_range_succ, eg, wv u hu]
    · intro it it' x e hx
      simp only [kernel.portable.Portable.strided_block_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, rfl, by simpa using hx⟩
  obtain ⟨⟨K', y⟩, e, rfl, hy⟩ := spec_imp_exists key
  simp only [e, bind_tc_ok]
  refine spec_mono (finish_spec hK s y _ hs fun u hu => (hy u hu).2) fun r h => h.congr fun u _ => ?_
  simp only [F, l1, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [v1 j (mem_range.1 hj), ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination (k.val[j]!.val * (a.val[j * stride.val + (d.val + u)]!.val : ℕ) : ZMod p) * hK.unit

end Refine.GraupelFhe
