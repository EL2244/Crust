import Refine.RimeWider.Proof.Share.Means.Runs
/-! # Estimates and means, on words -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range)
open AllLive.Tie (get_set slice_index vec_index slice_range)

theorem add_wide_spec (acc : Slice I128) (w : I64) (v : Slice I64) (a : Usize) (hl : acc.val.length = 2816)
    (hv : a.val + 2816 ≤ v.val.length) (hb : ∀ c < 2816, |wd acc.val c| + |w.val| * |wd v.val (a.val + c)| < 2 ^ 127) :
    share.add_wide acc w v a ⦃ y => y.val.length = 2816 ∧ ∀ c < 2816, wd y.val c = wd acc.val c + w.val * wd v.val (a.val + c) ⦄ := by
  have big : v.val.length ≤ Usize.max := v.property
  unfold share.add_wide
  step as ⟨n, hn⟩
  step as ⟨e, he⟩
  refine spec_bind (slice_range v a e (by omega) (by omega)) fun y hy => ?_
  step as ⟨n', hn'⟩
  have ly : y.val.length = 2816 := by rw [hy, List.length_take, List.length_drop]; omega
  have ey : ∀ c < 2816, wd y.val c = wd v.val (a.val + c) := fun c hc => by rw [hy, wd_part _ _ _ _ (by omega)]
  unfold share.add_wide_loop
  refine spec_mono (write_run (fun s : Slice I128 => s.val) (fun _ => True) (fun s : Slice I128 => s.val) _
    (fun c u => u.val = wd acc.val c + w.val * wd v.val (a.val + c)) 0 n' acc (by omega) trivial ?_ ?_) ?_
  · intro i it it' x hi e _ hx h0
    rw [zero_add] at h0 ⊢
    simp only [share.add_wide_loop.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (slice_index y i (by omega)) fun u hu => ?_
    have eu : u.val = wd v.val (a.val + i.val) := by rw [hu, ← ey _ (by omega)]; rfl
    have hb := hb i.val (by omega)
    have a0 := abs_nonneg (wd acc.val i.val)
    refine spec_bind (mul128 _ _ (by rw [from64, from64, abs_mul, eu]; omega)) fun m hm => ?_
    rw [from64, from64] at hm
    refine spec_bind (slice_index x i (by omega)) fun t ht => ?_
    have et : t.val = wd acc.val i.val := by rw [ht, h0]; rfl
    refine spec_bind (add128 _ _ ((abs_add_le _ _).trans_lt (by rw [hm, et, abs_mul, eu]; exact hb))) fun z hz => ?_
    refine spec_bind (Slice.update_spec x i z (by simp only [Slice.length]; omega)) fun x' hx' => ?_
    exact (spec_ok _).2 ⟨x', z, by rw [hz, hm, et, eu], by rw [hx', Slice.set_val_eq], trivial, rfl⟩
  · intro it it' x e
    simp only [share.add_wide_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro r ⟨h1, h2, -⟩
    refine ⟨h1.trans hl, fun c hc => ?_⟩
    have := h2 c (by omega)
    rwa [zero_add] at this
/-- Coefficient c of the estimate of the g-th group of the list. -/
def estimateOf (held : List U64) (pieces : List I32) (noises : List (U64 × alloc.vec.Vec SignedPoly)) (g c : ℕ) : ℤ :=
  co (noises[g]!).2.val c + ∑ m ∈ range held.length with setOf (noises[g]!).1.val ⊆ setOf (held[m]!).val, wd pieces (2816 * m + c)
theorem add_piece_spec (out : Slice I64) (a : Usize) (pieces : Slice I32) (f : Usize) (ho : a.val + 2816 ≤ out.val.length)
    (hp : f.val + 2816 ≤ pieces.val.length) (hb : ∀ c < 2816, |wd out.val (a.val + c)| < 2 ^ 62) :
    share.add_piece out a pieces f ⦃ y => y.val.length = out.val.length ∧
      (∀ c < 2816, wd y.val (a.val + c) = wd out.val (a.val + c) + wd pieces.val (f.val + c)) ∧
      ∀ j, j < a.val ∨ a.val + 2816 ≤ j → y.val[j]! = out.val[j]! ⦄ := by
  have b1 : out.val.length ≤ Usize.max := out.property
  have b2 : pieces.val.length ≤ Usize.max := pieces.property
  unfold share.add_piece
  step as ⟨n, hn⟩
  unfold share.add_piece_loop
  refine spec_mono (write_run (fun s : Slice I64 => s.val) (fun _ => True) (fun s : Slice I64 => s.val) _
    (fun c u => u.val = wd out.val (a.val + c) + wd pieces.val (f.val + c)) a.val n out (by omega) trivial ?_ ?_) ?_
  · intro i it it' x hi e _ hx h0
    simp only [share.add_piece_loop.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (Usize.add_spec (by omega)) fun j hj => ?_
    refine spec_bind (slice_index pieces j (by omega)) fun u hu => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun k hk => ?_
    refine spec_bind (slice_index x k (by omega)) fun t ht => ?_
    have eu : u.val = wd pieces.val (f.val + i.val) := by rw [hu, hj]; rfl
    have et : t.val = wd out.val (a.val + i.val) := by rw [ht, hk, h0]; rfl
    have := hb i.val (by omega)
    have := abs32 u
    refine spec_bind (plus64 _ _ ((abs_add_le _ _).trans_lt (by rw [from32, et]; omega))) fun z hz => ?_
    refine spec_bind (Slice.update_spec x k z (by simp only [Slice.length]; omega)) fun x' hx' => ?_
    exact (spec_ok _).2 ⟨x', z, by rw [hz, from32, et, eu], by rw [hx', Slice.set_val_eq, hk], trivial, rfl⟩
  · intro it it' x e
    simp only [share.add_piece_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro r ⟨h1, h2, h3⟩
    exact ⟨h1, fun c hc => h2 c (by omega), fun j hj => h3 j (by omega)⟩
theorem subset_iff (a g : U64) : a &&& g = g ↔ setOf g.val ⊆ setOf a.val := by
  rw [← Finset.inter_eq_right, ← setOf_and]
  exact ⟨fun h => by rw [h], setOf_inj⟩
theorem estimate_spec (out : Slice I64) (a : Usize) (G : U64) (noise : Slice SignedPoly) (held : Slice U64) (pieces : Slice I32)
    (ho : a.val + 2816 ≤ out.val.length) (h11 : noise.val.length = 11) (hp : pieces.val.length = 2816 * held.val.length)
    (hb : ∀ c < 2816, ∑ m ∈ range held.val.length, |wd pieces.val (2816 * m + c)| < 2 ^ 32) :
    share.estimate out a G noise held pieces ⦃ y => y.val.length = out.val.length ∧
      (∀ c < 2816, wd y.val (a.val + c) = co noise.val c +
        ∑ m ∈ range held.val.length with setOf G.val ⊆ setOf (held.val[m]!).val, wd pieces.val (2816 * m + c)) ∧
      ∀ j, j < a.val ∨ a.val + 2816 ≤ j → y.val[j]! = out.val[j]! ⦄ := by
  have b1 : out.val.length ≤ Usize.max := out.property
  have b2 : pieces.val.length ≤ Usize.max := pieces.property
  unfold share.estimate
  step as ⟨n, hn⟩
  have first : share.estimate_loop0 ⟨0#usize, n⟩ out a noise ⦃ y => y.val.length = out.val.length ∧
      (∀ c < n.val, (y.val[a.val + c]!).val = co noise.val c) ∧ ∀ j, j < a.val ∨ a.val + n.val ≤ j → y.val[j]! = out.val[j]! ⦄ := by
    unfold share.estimate_loop0
    refine write_run (fun s : Slice I64 => s.val) (fun _ => True) (fun s : Slice I64 => s.val) _
      (fun c u => u.val = co noise.val c) a.val n out (by omega) trivial ?_ ?_
    · intro i it it' x hi e _ hx _
      simp only [share.estimate_loop0.body, e, bind_tc_ok, Std.lift]
      refine spec_bind (Usize.div_spec i (by simp)) fun l hl => ?_
      refine spec_bind (Usize.rem_spec i (by simp)) fun j hj => ?_
      have hl : l.val = i.val / 256 := hl
      have hj : j.val = i.val % 256 := hj
      refine spec_bind (slice_index noise l (by omega)) fun p hp => ?_
      refine spec_bind (Refine.Mldsa.read_spec p j (by show j.val < 256; omega)) fun u hu => ?_
      refine spec_bind (Usize.add_spec (by omega)) fun k hk => ?_
      refine spec_bind (Slice.update_spec x k _ (by simp only [Slice.length]; omega)) fun x' hx' => ?_
      exact (spec_ok _).2 ⟨x', core.convert.num.FromI64I32.from u, by rw [from32, hu, hp, hl, hj]; rfl,
        by rw [hx', Slice.set_val_eq, hk], trivial, rfl⟩
    · intro it it' x e
      simp only [share.estimate_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  refine spec_bind first fun o ⟨o1, o2, o3⟩ => ?_
  unfold share.estimate_loop1
  refine index_loop _ (fun k (y : Slice I64) => y.val.length = out.val.length ∧
      (∀ c < 2816, wd y.val (a.val + c) = co noise.val c +
        ∑ m ∈ range k with setOf G.val ⊆ setOf (held.val[m]!).val, wd pieces.val (2816 * m + c)) ∧
      ∀ j, j < a.val ∨ a.val + 2816 ≤ j → y.val[j]! = out.val[j]!) _ _ _ _ (by simp)
    ⟨o1, fun c hc => by simpa [wd] using o2 c (by omega), fun j hj => o3 j (by omega)⟩ ?_ ?_
  · rintro m it it' x hm e ⟨x1, x2, x3⟩
    have hm : m.val < held.val.length := by simpa using hm
    simp only [share.estimate_loop1.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (slice_index held m hm) fun u hu => ?_
    split_ifs with c
    · rw [subset_iff, hu] at c
      step as ⟨n', hn'⟩
      refine spec_bind (Usize.mul_spec (by rw [hn']; omega)) fun f hf => ?_
      rw [hn'] at hf
      refine spec_bind (add_piece_spec x a pieces f (by omega) (by omega) fun c' hc' => ?_) fun y ⟨y1, y2, y3⟩ => ?_
      · have s1 : |∑ j ∈ range m.val with setOf G.val ⊆ setOf (held.val[j]!).val, wd pieces.val (2816 * j + c')| ≤
            ∑ j ∈ range held.val.length, |wd pieces.val (2816 * j + c')| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.range_mono hm.le)) fun _ _ _ => abs_nonneg _)
        have s2 : |co noise.val c'| ≤ 2 ^ 31 := abs32 _
        have := hb c' hc'
        rw [x2 c' hc']
        exact (abs_add_le _ _).trans_lt (by omega)
      · refine (spec_ok _).2 ⟨y, rfl, y1.trans x1, fun c' hc' => ?_, fun j hj => (y3 j hj).trans (x3 j hj)⟩
        rw [y2 c' hc', x2 c' hc', Finset.range_add_one, Finset.filter_insert, if_pos c,
          Finset.sum_insert (by simp), hf]
        ring
    · rw [subset_iff, hu] at c
      refine (spec_ok _).2 ⟨x, rfl, x1, fun c' hc' => ?_, x3⟩
      rw [x2 c' hc', Finset.range_add_one, Finset.filter_insert, if_neg c]
  · rintro it it' x e h
    simp only [share.estimate_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem mean_spec (out : Slice I64) (a : Usize) (weights estimates : Slice I64) (ho : a.val + 2816 ≤ out.val.length)
    (hw : weights.val.length ≤ 29516) (he : weights.val.length * 2816 ≤ estimates.val.length)
    (hb : ∀ g < weights.val.length, ∀ c < 2816, |wd estimates.val (g * 2816 + c)| ≤ 2 ^ 33) :
    share.mean out a weights estimates ⦃ y => y.val.length = out.val.length ∧ (∀ c < 2816, wd y.val (a.val + c) =
        (∑ g ∈ range weights.val.length, wd weights.val g * wd estimates.val (g * 2816 + c)).bmod (2 ^ 64)) ∧
      ∀ j, j < a.val ∨ a.val + 2816 ≤ j → y.val[j]! = out.val[j]! ⦄ := by
  have b1 : out.val.length ≤ Usize.max := out.property
  have b2 : estimates.val.length ≤ Usize.max := estimates.property
  unfold share.mean
  step as ⟨n, hn⟩
  refine spec_bind (zeros_spec _ (fun _ => rfl) _ rfl n) fun v ⟨v1, v2⟩ => ?_
  step as ⟨acc, ha⟩
  subst ha
  have sums : share.mean_loop0 ⟨0#usize, weights.len⟩ weights estimates acc ⦃ y => y.val.length = 2816 ∧
      ∀ c < 2816, wd y.val c = ∑ g ∈ range weights.val.length, wd weights.val g * wd estimates.val (g * 2816 + c) ⦄ := by
    unfold share.mean_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec I128) => y.val.length = 2816 ∧ ∀ c < 2816,
        wd y.val c = ∑ g ∈ range k, wd weights.val g * wd estimates.val (g * 2816 + c) ∧ |wd y.val c| ≤ k * 2 ^ 96) _ _ _ _ (by simp)
      ⟨v1.trans hn, fun c hc => by simp [v2 c (by omega)]⟩ ?_ ?_
    · rintro g it it' x hg e ⟨x1, x2⟩
      have hg : g.val < weights.val.length := by simpa using hg
      simp only [share.mean_loop0.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (slice_index weights g hg) fun w hw' => ?_
      step as ⟨n', hn'⟩
      refine spec_bind (Usize.mul_spec (by rw [hn']; exact ((Nat.mul_le_mul_right _ hg.le).trans he).trans b2)) fun f hf => ?_
      rw [hn'] at hf
      have term : ∀ c < 2816, |w.val| * |wd estimates.val (f.val + c)| ≤ 2 ^ 96 := fun c hc => by
        rw [hf]
        exact (mul_le_mul (abs64 w) (hb _ hg c hc) (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have gk : (g.val : ℤ) ≤ 29516 := by exact_mod_cast hg.le.trans hw
      refine spec_bind (add_wide_spec x.slice w estimates f x1 (by omega) fun c hc => ?_) fun y ⟨y1, y2⟩ => ?_
      · have := (x2 c hc).2
        have := term c hc
        show |wd x.val c| + _ < _
        omega
      · refine (spec_ok _).2 ⟨_, rfl, y1, fun c hc => ?_⟩
        have e1 : wd y.val c = wd x.val c + w.val * wd estimates.val (f.val + c) := y2 c hc
        show wd y.val c = _ ∧ |wd y.val c| ≤ _
        refine ⟨by rw [e1, (x2 c hc).1, Finset.sum_range_succ, hf, hw']; rfl, ?_⟩
        have := (x2 c hc).2
        have := term c hc
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]; push_cast; omega
    · rintro it it' x e ⟨x1, x2⟩
      simp only [share.mean_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, x1, fun c hc => by simpa using (x2 c hc).1⟩
  refine spec_bind sums fun s ⟨s1, s2⟩ => ?_
  step as ⟨n', hn'⟩
  unfold share.mean_loop1
  refine spec_mono (write_run (fun y : Slice I64 × alloc.vec.Vec I128 => y.1.val) (fun y => y.2 = s) (fun y : Slice I64 => y.val) _
    (fun c u => u.val = (wd s.val c).bmod (2 ^ 64)) a.val n' (out, s) (by show _ ≤ out.val.length; omega) rfl ?_ ?_) ?_
  · rintro i it it' ⟨x, s'⟩ hi e hs hx _
    obtain rfl : s' = s := hs
    have hx : x.val.length = out.val.length := hx
    simp only [share.mean_loop1.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (vec_index s' i (by omega)) fun u hu => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun k hk => ?_
    refine spec_bind (Slice.update_spec x k _ (by simp only [Slice.length]; omega)) fun x' hx' => ?_
    exact (spec_ok _).2 ⟨(x', s'), IScalar.cast .I64 u, by rw [down64, hu]; rfl,
      by show x'.val = _; rw [hx', Slice.set_val_eq, hk], rfl, rfl⟩
  · rintro it it' ⟨x, s'⟩ e
    simp only [share.mean_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro r ⟨h1, h2, h3⟩
    exact ⟨h1, fun c hc => by rw [← s2 c hc]; exact h2 c (by omega), fun j hj => h3 j (by omega)⟩
theorem residuals_words (held : Slice U64) (pieces : Slice I32) (noises : Slice (U64 × alloc.vec.Vec SignedPoly)) (weights : Slice I64)
    (hh : held.val.length ≤ 735471) (hn : noises.val.length ≤ 29516) (hp : pieces.val.length = 2816 * held.val.length)
    (h11 : ∀ g < noises.val.length, (noises.val[g]!).2.val.length = 11)
    (hw : weights.val.length = held.val.length * noises.val.length)
    (hb : ∀ c < 2816, ∑ m ∈ range held.val.length, |wd pieces.val (2816 * m + c)| < 2 ^ 32) :
    share.residuals held pieces noises weights ⦃ v => v.val.length = 2816 * held.val.length ∧ ∀ m < held.val.length, ∀ c < 2816,
      wd v.val (2816 * m + c) = (∑ g ∈ range noises.val.length,
        wd weights.val (m * noises.val.length + g) * estimateOf held.val pieces.val noises.val g c).bmod (2 ^ 64) ⦄ := by
  have b1 : pieces.val.length ≤ Usize.max := pieces.property
  have b2 : weights.val.length ≤ Usize.max := weights.property
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold share.residuals
  step as ⟨n, hn⟩
  have eg : noises.len.val = noises.val.length := by simp
  have ep : held.len.val = held.val.length := by simp
  refine spec_bind (Usize.mul_spec (by rw [hn, eg]; omega)) fun a ha => ?_
  rw [hn, eg] at ha
  refine spec_bind (zeros_spec _ (fun _ => rfl) _ rfl a) fun v ⟨v1, _⟩ => ?_
  step as ⟨est, he⟩
  subst he
  have first : share.residuals_loop0 ⟨0#usize, noises.len⟩ held pieces noises est ⦃ y => y.val.length = noises.val.length * 2816 ∧
      ∀ g < noises.val.length, ∀ c < 2816, wd y.val (g * 2816 + c) = estimateOf held.val pieces.val noises.val g c ⦄ := by
    unfold share.residuals_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec I64) => y.val.length = noises.val.length * 2816 ∧
      ∀ g < k, ∀ c < 2816, wd y.val (g * 2816 + c) = estimateOf held.val pieces.val noises.val g c) _ _ _ _ (by simp)
      ⟨v1.trans ha, fun g h => by simp at h⟩ ?_ ?_
    · rintro g it it' x hg e ⟨x1, x2⟩
      rw [eg] at hg
      simp only [share.residuals_loop0.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
      step as ⟨n', hn'⟩
      refine spec_bind (Usize.mul_spec (by rw [hn']; omega)) fun f hf => ?_
      rw [hn'] at hf
      refine spec_bind (slice_index noises g hg) fun ⟨G, w'⟩ h1 => ?_
      refine spec_bind (slice_index noises g hg) fun ⟨G', w⟩ h2 => ?_
      have e1 : G = (noises.val[g.val]!).1 := by rw [← h1]
      have e2 : w = (noises.val[g.val]!).2 := by rw [← h2]
      refine spec_bind (estimate_spec x.slice f G w.deref held pieces (by show _ ≤ x.val.length; omega)
        (by rw [deref_val, e2]; exact h11 _ hg) hp hb) fun y ⟨y1, y2, y3⟩ => ?_
      refine (spec_ok _).2 ⟨_, rfl, y1.trans x1, fun g' hg' c hc => ?_⟩
      show wd y.val _ = _
      by_cases c' : g' = g.val
      · rw [c', ← hf, y2 c hc, estimateOf, ← e1, ← e2, deref_val]
      · rw [wd, y3 _ (Or.inl (by omega))]
        exact x2 g' (by omega) c hc
    · rintro it it' x e h
      simp only [share.residuals_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  refine spec_bind first fun E ⟨E1, E2⟩ => ?_
  have small : ∀ g < noises.val.length, ∀ c < 2816, |wd E.val (g * 2816 + c)| ≤ 2 ^ 33 := fun g hg c hc => by
    have s1 : |∑ j ∈ range held.val.length with setOf (noises.val[g]!).1.val ⊆ setOf (held.val[j]!).val, wd pieces.val (2816 * j + c)| ≤
        ∑ j ∈ range held.val.length, |wd pieces.val (2816 * j + c)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)
    have s2 : |co (noises.val[g]!).2.val c| ≤ 2 ^ 31 := abs32 _
    have := hb c hc
    rw [E2 g hg c hc, estimateOf]
    exact (abs_add_le _ _).trans (by omega)
  step as ⟨n', hn'⟩
  refine spec_bind (Usize.mul_spec (by rw [hn', ep]; omega)) fun b hb' => ?_
  rw [hn', ep] at hb'
  refine spec_bind (zeros_spec _ (fun _ => rfl) _ rfl b) fun o ⟨o1, _⟩ => ?_
  step as ⟨out, ho⟩
  subst ho
  unfold share.residuals_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec I64 × alloc.vec.Vec I64) => y.1 = E ∧ y.2.val.length = 2816 * held.val.length ∧
      ∀ m < k, ∀ c < 2816, wd y.2.val (2816 * m + c) = (∑ g ∈ range noises.val.length,
        wd weights.val (m * noises.val.length + g) * estimateOf held.val pieces.val noises.val g c).bmod (2 ^ 64)) _ _ _ _ (by simp)
    ⟨rfl, by show out.val.length = _; omega, fun m h => by simp at h⟩ ?_ ?_
  · rintro m it it' ⟨E', x⟩ hm e ⟨rfl, x1, x2⟩
    rw [ep] at hm
    have x1 : x.val.length = 2816 * held.val.length := x1
    have r : (m.val + 1) * noises.val.length ≤ held.val.length * noises.val.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hm)
    have r' : (m.val + 1) * noises.val.length = m.val * noises.val.length + noises.val.length := Nat.succ_mul _ _
    simp only [share.residuals_loop1.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    step as ⟨k, hk⟩
    refine spec_bind (Usize.mul_spec (by rw [hk]; omega)) fun f hf => ?_
    rw [hk] at hf
    refine spec_bind (Usize.mul_spec (by rw [eg]; omega)) fun s hs => ?_
    refine spec_bind (Usize.add_spec (by show m.val + 1 ≤ _; omega)) fun m1 hm1 => ?_
    have hm1 : m1.val = m.val + 1 := hm1
    refine spec_bind (Usize.mul_spec (by rw [eg, hm1]; omega)) fun t ht => ?_
    rw [eg] at hs
    rw [eg, hm1] at ht
    refine spec_bind (slice_range weights s t (by omega) (by omega)) fun w hw' => ?_
    have lw : w.val.length = noises.val.length := by rw [hw', List.length_take, List.length_drop]; omega
    refine spec_bind (mean_spec x.slice f w (alloc.vec.Vec.deref E') (by show _ ≤ x.val.length; omega) (by omega)
      (by rw [deref_val, lw]; exact E1.ge) (by rw [deref_val, lw]; exact small)) fun y ⟨y1, y2, y3⟩ => ?_
    refine (spec_ok _).2 ⟨(E', _), rfl, rfl, y1.trans x1, fun m' hm' c hc => ?_⟩
    show wd y.val _ = _
    by_cases c' : m' = m.val
    · rw [c', ← hf, y2 c hc, lw]
      refine congrArg (Int.bmod · (2 ^ 64)) (Finset.sum_congr rfl fun g hg => ?_)
      have hg := Finset.mem_range.1 hg
      rw [hw', wd_part _ _ _ _ (by omega), hs, ← E2 g hg c hc, deref_val]
    · rw [wd, y3 _ (Or.inl (by omega))]
      exact x2 m' (by omega) c hc
  · rintro it it' ⟨E', x⟩ e ⟨-, x1, x2⟩
    simp only [share.residuals_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, x1, by simpa using x2⟩
end Refine.RimeWider.Share
