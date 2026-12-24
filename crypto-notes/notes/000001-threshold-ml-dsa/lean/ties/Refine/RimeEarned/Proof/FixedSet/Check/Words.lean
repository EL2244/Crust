import Refine.RimeEarned.Proof.FixedSet.Base
import Refine.RimeCapped.Proof.Check.Gram
/-! # Words, reads and sums for the key check -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable {T : Type} [Inhabited T]
theorem aget {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) : Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun x hx => by rw [hx, getElem!_pos a.val i.val (by simpa using h)]
theorem sget (a : Slice T) (i : Usize) (h : i.val < a.val.length) : Slice.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun x hx => by rw [hx, getElem!_pos a.val i.val h]
theorem vget (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos a.val i.val h]
theorem lset (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with e
  · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
theorem get_drop (l : List T) (n j : ℕ) : (l.drop n)[j]! = l[n + j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
theorem get_take (l : List T) {n j : ℕ} (h : j < n) : (l.take n)[j]! = l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos h]
theorem get_slice (l : List T) (a b : ℕ) {j : ℕ} (h : j < b - a) : (List.slice a b l)[j]! = l[a + j]! := by
  rw [List.slice, get_take _ h, get_drop]
theorem get_append (a b : List T) (j : ℕ) : (a ++ b)[j]! = if j < a.length then a[j]! else b[j - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
theorem setSlice_eq (l s : List T) (i : ℕ) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  rw [List.setSlice!, min_eq_left (by omega), List.take_of_length_le le_rfl]
theorem get_setSlice (l s : List T) (i j : ℕ) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s)[j]! = if i ≤ j ∧ j < i + s.length then s[j - i]! else l[j]! := by
  have hl : (l.take i).length = i := by simp; omega
  rw [setSlice_eq l s i h, get_append, get_append, List.length_append, hl, get_drop]
  split_ifs with a b c <;> first | omega | rfl | skip
  · exact get_take _ b
  · congr 1; omega
theorem ints_get {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {f : ℕ → ℤ} (h : IntsAre' n l f) :
    l.length = n ∧ ∀ i < n, (l[i]!).val = f i := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simp only [ints, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (hl ▸ hi : i < l.length), Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos l i (hl ▸ hi), this]
theorem nats_get {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : ℕ → ℕ} :
    NatsAre n l f ↔ l.length = n ∧ ∀ i < n, (l[i]!).val = f i := by
  refine ⟨fun h => ?_, fun ⟨hl, h⟩ => List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_⟩
  · have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun i hi => ?_⟩
    have := congrArg (·[i]?) h
    simp only [nats, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (hl ▸ hi : i < l.length), Option.map_some,
      Option.some.injEq] at this
    rw [getElem!_pos l i (hl ▸ hi), this]
  · have hi : i < l.length := by simpa using h1
    simp only [nats, List.getElem_map, List.getElem_range, ← h i (hl ▸ hi), getElem!_pos l i hi]

theorem add64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; have := abs_lt.1 h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem sub64 (x y : I64) (h : |x.val - y.val| < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I64.wrapping_sub_val_eq]; have := abs_lt.1 h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem mul64 (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; have := abs_lt.1 h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem add32 (x y : I32) (h : |x.val + y.val| < 2 ^ 31) : (core.num.I32.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I32.wrapping_add_val_eq]; have := abs_lt.1 h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem mul32 (x y : I32) (h : |x.val * y.val| < 2 ^ 31) : (core.num.I32.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I32.wrapping_mul_val_eq]; have := abs_lt.1 h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem abs_mul_le {x y : ℤ} {A B : ℤ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- A loop that adds f i, of size at most B, at the turn i, where the sums stay within M. -/
theorem sum_loop {ty : IScalarTy} (body : Span × IScalar ty → Result (ControlFlow (Span × IScalar ty) (IScalar ty))) (f : ℕ → ℤ) (B M : ℤ)
    (a b : Usize) (s : IScalar ty) (hab : a.val ≤ b.val) (hB : ∀ i, a.val ≤ i → i < b.val → |f i| ≤ B) (h0 : 0 ≤ B)
    (hM : |s.val| + (b.val - a.val : ℕ) * B ≤ M)
    (hs : ∀ (i : Usize) it it' x, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → |x.val + f i.val| ≤ M →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ x'.val = x.val + f i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => r.val = s.val + ∑ i ∈ Ico a.val b.val, f i ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ x.val = s.val + ∑ i ∈ Ico a.val k, f i ∧ |x.val| ≤ |s.val| + (k - a.val : ℕ) * B)
    _ a b s hab ⟨le_rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    have h4 : |x.val + f i.val| ≤ |s.val| + (i.val + 1 - a.val : ℕ) * B := by
      have := abs_add_le x.val (f i.val); have := hB _ h1 hi
      rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega]; push_cast at h3 ⊢; linarith
    have h5 : ((i.val + 1 - a.val : ℕ) : ℤ) * B ≤ (b.val - a.val : ℕ) * B := mul_le_mul_of_nonneg_right (by omega) h0
    refine spec_mono (hs i it it' x h1 hi e (by linarith)) ?_
    rintro _ ⟨x', rfl, e'⟩
    exact ⟨_, rfl, by omega, by rw [e', h2, sum_Ico_succ_top h1, add_assoc], e' ▸ h4⟩
  · rintro it it' x e ⟨-, h2, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h2⟩

theorem roots : spectrum.ROOTS = 128#usize := by unfold spectrum.ROOTS; rfl

variable {f : ℕ → ℤ} {B : ℕ}
theorem gram_one (p : Array I32 256#usize) (hp : ∀ i < 256, (p.val[i]!).val = f i) (hf : ∀ i < 256, |f i| ≤ B) (hB : B ≤ 2 ^ 19)
    (j : Usize) (hj : j.val < 256) :
    check.add_gram_loop0_loop0 ⟨j, 256#usize⟩ p j 0#i64 ⦃ s => s.val = ∑ a ∈ Ico j.val 256, f a * f (a - j.val) ⦄ := by
  have hBB : (B : ℤ) * B ≤ 2 ^ 19 * 2 ^ 19 := by exact_mod_cast Nat.mul_le_mul hB hB
  unfold check.add_gram_loop0_loop0
  refine spec_mono (sum_loop _ (fun a => f a * f (a - j.val)) (2 ^ 38) (2 ^ 47) j 256#usize 0#i64 hj.le
    (fun i _ h => (abs_mul_le (hf i h) (hf _ (by simp at h; omega))).trans hBB) (by norm_num) (by simp; omega) ?_ ?_) fun r hr => by simpa using hr
  · intro i it it' x h1 h2 e h3
    have h2 : i.val < 256 := h2
    unfold check.add_gram_loop0_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (aget p i h2) fun u hu => ?_
    step as ⟨k, hk⟩
    refine spec_bind (aget p k (by simp; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have m := (abs_mul_le (hf i h2) (hf (i.val - j.val) (by omega))).trans hBB
    have eu : u.val = f i.val := by rw [hu, hp _ h2]
    have ev : v.val = f (i.val - j.val) := by rw [hv, hk, hp _ (by omega)]
    have w := mul64 (core.convert.num.FromI64I32.from u) (core.convert.num.FromI64I32.from v) (by simp only [core.convert.num.FromI64I32.from_val_eq, eu, ev]; linarith)
    simp only [core.convert.num.FromI64I32.from_val_eq, eu, ev] at w
    rw [add64 _ _ (by rw [w]; linarith), w]
  · intro it it' x e; simp [check.add_gram_loop0_loop0.body, e]
theorem gram_two (p : Array I32 256#usize) (hp : ∀ i < 256, (p.val[i]!).val = f i) (hf : ∀ i < 256, |f i| ≤ B) (hB : B ≤ 2 ^ 19)
    (j : Usize) (hj : j.val < 256) (s : I64) (hs : |s.val| ≤ 2 ^ 46) :
    check.add_gram_loop0_loop1 ⟨0#usize, j⟩ p j s ⦃ r => r.val = s.val + ∑ a ∈ Ico 0 j.val, -(f a * f (256 + a - j.val)) ⦄ := by
  have hBB : (B : ℤ) * B ≤ 2 ^ 19 * 2 ^ 19 := by exact_mod_cast Nat.mul_le_mul hB hB
  unfold check.add_gram_loop0_loop1
  refine sum_loop _ (fun a => -(f a * f (256 + a - j.val))) (2 ^ 38) (2 ^ 48) 0#usize j s (by simp)
    (fun i _ h => by rw [abs_neg]; exact (abs_mul_le (hf i (by omega)) (hf _ (by omega))).trans hBB) (by norm_num) (by simp; omega) ?_ ?_
  · intro i it it' x h1 h2 e h3
    unfold check.add_gram_loop0_loop1.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (aget p i (by simp; omega)) fun u hu => ?_
    step as ⟨k', hk'⟩
    step as ⟨k, hk⟩
    refine spec_bind (aget p k (by simp; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have m := (abs_mul_le (hf i (by omega)) (hf (256 + i.val - j.val) (by omega))).trans hBB
    have eu : u.val = f i.val := by rw [hu, hp _ (by omega)]
    have ev : v.val = f (256 + i.val - j.val) := by rw [hv, hk, hk', hp _ (by omega)]
    have w := mul64 (core.convert.num.FromI64I32.from u) (core.convert.num.FromI64I32.from v) (by simp only [core.convert.num.FromI64I32.from_val_eq, eu, ev]; linarith)
    simp only [core.convert.num.FromI64I32.from_val_eq, eu, ev] at w
    rw [sub64 _ _ (by rw [w, sub_eq_add_neg]; linarith), w, sub_eq_add_neg]
  · intro it it' x e; simp [check.add_gram_loop0_loop1.body, e]
theorem corr_split (f : ℕ → ℤ) {j : ℕ} (hj : j ≤ 256) :
    corr f j = ∑ a ∈ Ico j 256, f a * f (a - j) + ∑ a ∈ Ico 0 j, -(f a * f (256 + a - j)) := by
  rw [corr, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le j) hj, add_comm]
  congr 1 <;> refine sum_congr rfl fun a ha => ?_ <;> have := mem_Ico.1 ha <;> unfold rot
  · rw [if_pos this.1]
  · rw [if_neg (by omega), mul_neg]
theorem add_gram_spec (p : Array I32 256#usize) (hp : ∀ i < 256, (p.val[i]!).val = f i) (hf : ∀ i < 256, |f i| ≤ B) (hB : B ≤ 2 ^ 19)
    (g : Slice I64) (hg : g.val.length = 128) (hb : ∀ j < 128, |(g.val[j]!).val| ≤ 2 ^ 50) :
    check.add_gram p g ⦃ r => r.val.length = 128 ∧ ∀ j < 128, (r.val[j]!).val = (g.val[j]!).val + corr f j ⦄ := by
  unfold check.add_gram check.add_gram_loop0
  rw [roots]
  refine index_loop _ (fun k (x : Slice I64) => x.val.length = 128 ∧
    ∀ j < 128, (x.val[j]!).val = (g.val[j]!).val + if j < k then corr f j else 0) _ _ _ g (by simp) ⟨hg, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < 128 := hi
    have hBB : (256 : ℤ) * B * B ≤ 2 ^ 46 := by exact_mod_cast (by nlinarith : 256 * B * B ≤ 2 ^ 46)
    unfold check.add_gram_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (gram_one p hp hf hB i (by omega)) fun s hs => ?_
    have bs : |s.val| ≤ 2 ^ 46 := by
      rw [hs]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((B : ℤ) * B) fun a ha => ?_).trans ?_)
      · have := mem_Ico.1 ha; exact abs_mul_le (hf _ this.2) (hf _ (by omega))
      · rw [Nat.card_Ico, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (show ((256 - i.val : ℕ) : ℤ) ≤ 256 by omega) (by positivity)).trans (by linarith)
    refine spec_bind (gram_two p hp hf hB i (by omega) s bs) fun t ht => spec_bind (sget x i (by omega)) fun u hu => ?_
    rw [hs, ← corr_split f (by omega)] at ht
    have c := (corr_le hf (j := i.val) (by omega)).trans hBB
    have eu : u.val = (g.val[i.val]!).val := by rw [hu, h2 _ hi, if_neg (lt_irrefl _), add_zero]
    refine spec_bind (Slice.update_spec x i _ (by simp; omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, by simp [hy, h1], fun j hj => ?_⟩
    rw [hy, Slice.set_val_eq, lset _ _ _ _ (by omega)]
    by_cases q : j = i.val
    · have := hb _ hi; have := abs_add_le u.val t.val
      rw [if_pos q, if_pos (by omega), add64 _ _ (by rw [eu, ht] at *; linarith), eu, ht, q]
    · rw [if_neg q, h2 j hj]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' x e ⟨h1, h2⟩
    unfold check.add_gram_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj => by rw [h2 j hj, if_pos (by simpa using hj)]⟩
theorem norm_of_spec (a : Array I32 128#usize) (g : Slice I64) {A G : ℕ → ℤ} (ha : ∀ j < 128, (a.val[j]!).val = A j ∧ |A j| ≤ 59)
    (hl : 128 ≤ g.val.length) (hg : ∀ j < 128, (g.val[j]!).val = G j ∧ |G j| ≤ 2 ^ 47) :
    check.norm_of a g ⦃ r => r.val = (∑ j ∈ Ico 1 128, A j * G j) * 2 + A 0 * G 0 ⦄ := by
  have m (j) (hj : j < 128) : |A j * G j| ≤ 59 * 2 ^ 47 := abs_mul_le (ha j hj).2 (hg j hj).2
  unfold check.norm_of check.norm_of_loop
  rw [roots]
  step as ⟨g1, e1, l1⟩
  have hg1 (j) (hj : j < 128) : (g1.val[j]!).val = G j := by rw [e1, get_slice _ _ _ (by simpa using hj), zero_add, (hg j hj).1]
  have l1 : g1.val.length = 128 := l1
  refine spec_bind (sum_loop _ (fun j => A j * G j) (59 * 2 ^ 47) (2 ^ 60) 1#usize 128#usize 0#i64 (by simp) (fun i _ h => m i h)
    (by norm_num) (by simp) ?_ ?_) fun s hs => ?_
  · intro i it it' x h1 h2 e h3
    have h2 : i.val < 128 := h2
    unfold check.norm_of_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (aget a i h2) fun u hu => spec_bind (sget g1 i (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := m _ h2
    have w := mul64 (core.convert.num.FromI64I32.from u) v (by
      rw [core.convert.num.FromI64I32.from_val_eq, hu, hv, (ha _ h2).1, hg1 _ h2]; linarith)
    rw [core.convert.num.FromI64I32.from_val_eq, hu, hv, (ha _ h2).1, hg1 _ h2, ← hu, ← hv] at w
    rw [add64 _ _ (by rw [w]; linarith), w]
  · intro it it' x e; simp [check.norm_of_loop.body, e]
  · simp only [bind_tc_ok, lift]
    refine spec_bind (aget a 0#usize (by simp)) fun u hu => spec_bind (sget g1 0#usize (by simp; omega)) fun v hv => (spec_ok _).2 ?_
    have hs : s.val = ∑ j ∈ Ico 1 128, A j * G j := by simpa using hs
    have b : |s.val| ≤ 127 * (59 * 2 ^ 47) := by
      rw [hs]
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun a ha => m a (mem_Ico.1 ha).2).trans (by simp))
    have eu : u.val = A 0 := hu ▸ (ha 0 (by norm_num)).1
    have ev : v.val = G 0 := hv ▸ hg1 0 (by norm_num)
    have := m 0 (by norm_num)
    have w := mul64 (core.convert.num.FromI64I32.from u) v (by rw [core.convert.num.FromI64I32.from_val_eq, eu, ev]; linarith)
    have w2 := mul64 s 2#i64 (by have := abs_le.1 b; rw [abs_lt]; simp; omega)
    rw [core.convert.num.FromI64I32.from_val_eq, eu, ev] at w
    rw [add64 _ _ (by have := abs_le.1 this; have := abs_le.1 b; rw [w, w2, abs_lt]; simp; omega), w, w2, hs]; rfl
theorem coefficient_spec (row : Slice I16) (x : Array I16 256#usize) {t : ℕ → ℤ} (hr : IntsAre' 256 row.val t) (ht : ∀ j < 256, |t j| ≤ 1)
    (hx : ∀ j < 256, (x.val[j]!).val = f j) : check.coefficient row x ⦃ r => r.val = ∑ j ∈ range 256, t j * f j ⦄ := by
  obtain ⟨hl, hr⟩ := ints_get hr
  have m (j) (hj : j < 256) : |t j * f j| ≤ 1 * 2 ^ 15 := abs_mul_le (ht j hj) (by rw [← hx j hj, abs_le]; scalar_tac)
  unfold check.coefficient check.coefficient_loop
  step as ⟨g1, e1, l1⟩
  have hg1 (j) (hj : j < 256) : (g1.val[j]!).val = t j := by rw [e1, get_slice _ _ _ (by simpa using hj), zero_add, hr j hj]
  have l1 : g1.val.length = 256 := l1
  refine spec_bind (sum_loop _ (fun j => t j * f j) (1 * 2 ^ 15) (2 ^ 24) 0#usize 256#usize 0#i32 (by simp) (fun i _ h => m i h)
    (by norm_num) (by simp) ?_ ?_) fun s hs => (spec_ok _).2 ?_
  · intro i it it' y h1 h2 e h3
    have h2 : i.val < 256 := h2
    unfold check.coefficient_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (sget g1 i (by omega)) fun u hu => spec_bind (aget x i h2) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := m _ h2
    have eu : u.val = t i.val := hu ▸ hg1 _ h2
    have ev : v.val = f i.val := hv ▸ hx _ h2
    have w := mul32 (core.convert.num.FromI32I16.from u) (core.convert.num.FromI32I16.from v) (by
      simp only [core.convert.num.FromI32I16.from_val_eq, eu, ev]; linarith)
    simp only [core.convert.num.FromI32I16.from_val_eq, eu, ev] at w
    rw [add32 _ _ (by rw [w]; linarith), w]
  · intro it it' x e; simp [check.coefficient_loop.body, e]
  · rw [core.convert.num.FromI64I32.from_val_eq, hs, range_eq_Ico]; simp
end Refine.RimeEarned.FixedSet.Check
