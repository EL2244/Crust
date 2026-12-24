import Refine.RimeEarned.Proof.Pieces.Check.Energy
import Refine.RimeEarned.Proof.Pieces.Check.Lanes
import Refine.RimeEarned.Proof.Test
/-! # The hits of one sample on the rests of a block -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {s : check.Sampled} {ρ : Row} {xs : List (ℕ → ℤ)}
omit [rime_earned.Ext] in
theorem rows_steps : ∀ ρ ∈ rows, ρ.lv + ρ.counts.length * ρ.dl < 2 ^ 62 ∧ ρ.counts.length ≤ 25 := by decide +kernel
theorem weigh_any {x : params.Row} (h : Checked x ρ) (one zero two t : I64) :
    test.weigh x (core.convert.num.FromI128I64.from one) (core.convert.num.FromI128I64.from zero) (core.convert.num.FromI128I64.from two)
      (core.convert.num.FromI128I64.from t) ⦃ e => 0 ≤ one.val ∧ 0 ≤ zero.val ∧ 0 ≤ two.val ∧ 0 ≤ t.val → e.val = ρ.b1 * one.val +
      (ρ.bW * zero.val + ρ.bA * two.val + (ρ.bB - ρ.bA) * t.val) ∧ 0 ≤ e.val ∧ e.val < 2 ^ 82 ⦄ := by
  have b (y : I64) : -2 ^ 63 ≤ y.val ∧ y.val < 2 ^ 63 := y.hBounds
  have b1 := b one; have b2 := b zero; have b3 := b two; have b4 := b t
  obtain ⟨s1, s2, s3⟩ := h.base.sizes.b
  have s4 := h.base.sizes.W
  refine spec_mono (weigh_spec h.base.first _ _ _ _ (by
    simp only [core.convert.num.FromI128I64.from_val_eq, abs_le]; omega)) fun e he ⟨p1, p2, p3, p4⟩ => ?_
  simp only [core.convert.num.FromI128I64.from_val_eq] at he
  have m (k : ℕ) (hk : k < 2 ^ 16) (y : I64) (hy : 0 ≤ y.val) : 0 ≤ (k : ℤ) * y.val ∧ (k : ℤ) * y.val ≤ 2 ^ 79 :=
    ⟨by positivity, (mul_le_mul (show (k : ℤ) ≤ 2 ^ 16 by omega) (b y).2.le hy (by norm_num)).trans (by norm_num)⟩
  have m1 := m ρ.b1 (by omega) one p1; have m2 := m ρ.bW (by omega) zero p2; have m3 := m ρ.bA (by omega) two p3
  have m4 := m (ρ.bB - ρ.bA) (by omega) t p4
  refine ⟨by rw [he, Nat.cast_sub s2.le]; ring, by omega, by omega⟩
theorem raise_spec (h : Checked s.row ρ) (E : I128) (v : Slice U64) (hl : v.val.length = ρ.counts.length) : check.Sampled.raise s E v
    ⦃ r => r.val.length = ρ.counts.length ∧ (0 ≤ E.val → E.val < 2 ^ 82 → ∀ z < ρ.counts.length, (v.val[z]!).val < 2 ^ 63 →
      (r.val[z]!).val = (v.val[z]!).val + if 2 ^ 36 * (ρ.lv + z * ρ.dl) < E.val.toNat then 1 else 0) ⦄ := by
  have b := (rows_steps ρ h.1).1
  have ln : (Slice.len v).val = ρ.counts.length := by rw [← hl]; simp
  unfold check.Sampled.raise check.Sampled.raise_loop
  step as ⟨u, hu⟩
  have hu : u.val = 2 ^ 36 := by rw [hu]; simp [I128.size, I128.numBits]; rfl
  step as ⟨u1, hu1⟩
  simp only [lift, bind_tc_ok]
  step as ⟨w, hw⟩
  have ec : 0 ≤ E.val → E.val < 2 ^ 82 → (IScalar.hcast .U64 w).val = (E.val.toNat + (2 ^ 36 - 1)) / 2 ^ 36 := fun c c' => by
    rw [Signed.add128 _ _ (by rw [abs_lt]; omega), hu1, hu, Int.shiftRight_eq_div_pow] at hw
    rw [IScalar.hcast_val_eq, hw, show (2 : ℤ) ^ UScalarTy.U64.numBits = 2 ^ 64 from rfl]
    simp only [Int.toNat_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.reduceToNat]
    omega
  generalize IScalar.hcast .U64 w = x at ec
  refine index_loop _ (fun k (y : Slice U64 × U64) => y.1.val.length = ρ.counts.length ∧ y.2.val = ρ.lv + k * ρ.dl ∧
    (0 ≤ E.val → E.val < 2 ^ 82 → ∀ z < ρ.counts.length, (v.val[z]!).val < 2 ^ 63 →
      (y.1.val[z]!).val = (v.val[z]!).val + if z < k ∧ 2 ^ 36 * (ρ.lv + z * ρ.dl) < E.val.toNat then 1 else 0)) _ _ _ _ (by simp)
    ⟨hl, by simp [(reads h).lv], fun _ _ z hz _ => by simp⟩ ?_ ?_
  · rintro i it it' ⟨y, lv⟩ hi e ⟨h1, h2, h3⟩
    rw [ln] at hi
    dsimp only at h1 h2 h3
    have m : (i.val + 1) * ρ.dl ≤ ρ.counts.length * ρ.dl := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at m
    unfold check.Sampled.raise_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (sget y i (by omega)) fun u hu => ?_
    step as ⟨w, hw⟩
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, by simp [hy', h1], ?_, fun hE hE' z hz hv => ?_⟩
    · dsimp only; rw [core.num.U64.wrapping_add_val_eq, size64, h2, (reads h).dl, Nat.succ_mul]; omega
    · dsimp only
      have ex := ec hE hE'
      rw [top_bit _ _ (by omega) (by omega), h2] at hw
      rw [hy', Slice.set_val_eq, lset _ _ _ _ (by omega)]
      by_cases q : z = i.val
      · rw [if_pos q, core.num.U64.wrapping_add_val_eq, size64, hu, h3 hE hE' _ hi (q ▸ hv), hw, ← q, if_neg (by omega)]
        simp only [Nat.lt_succ_self, q, true_and] at hv ⊢
        split_ifs <;> omega
      · rw [if_neg q, h3 hE hE' z hz hv]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨y, lv⟩ e ⟨h1, -, h3⟩
    unfold check.Sampled.raise_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun hE hE' z hz hv => ?_⟩
    rw [h3 hE hE' z hz hv, ln]; simp only [hz, true_and]
/-- The energy of the rest X under the sample y lies over level z. -/
def Over (ρ : Row) (X : ℕ → ℤ) (z : ℕ) (y : R × List ℕ) : Prop := 2 ^ 36 * (ρ.lv + z * ρ.dl) < ρ.energy (times y.1 X) y.2
/-- The table of polynomial l of a block. -/
def tableAt (s : check.Sampled) (block l : ℕ) : List check.Entry := List.slice (512 * (5 * block + l)) (512 * (5 * block + l) + 512) s.two.val
omit [rime_earned.Ext] in
theorem place_lt {n a b z : ℕ} (hz : z < n) (h : a < b) : n * a + z < n * b := by
  have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega
theorem count_spec (h : Laid s ρ xs xs.length) (block : Usize) (hb : block.val < (xs.length + 7) / 8) {x y} (hx : IsDrawn ρ.m x y)
    (t : Array I64 8#usize) (ht : ∀ k < 8, lane t k ≡ ∑ l ∈ range 5, ∑ n ∈ range ρ.m,
      mixed (tableAt s block.val l) x (x.sets.val[ρ.m * l + n]!).val k ^ 2 [ZMOD 2 ^ 64]) (v : Slice U64) {f} (hv : Tallied ρ xs v.val f)
    (hf : ∀ a z, f a z < 2 ^ 63) : check.Sampled.count s block x t v
      ⦃ r => Tallied ρ xs r.val fun a z => f a z + if a / 8 = block.val ∧ Over ρ (ρ.rounded xs[a]!) z y then 1 else 0 ⦄ := by
  have := usize_big
  have lx := h.rests.2
  have n24 := (rows_steps ρ h.row.1).2
  have lg := h.gram.1
  have ln : (alloc.vec.Vec.len s.row.counts).val = ρ.counts.length := by rw [← (reads h.row).counts]; simp
  have au (j) (hj : j < 128) : (x.auto.val[j]!).val = auto y.1 j := (ints_get hx.auto).2 j hj
  unfold check.Sampled.count check.Sampled.count_loop
  rw [roots, lanes]
  step as ⟨i, hi⟩
  step as ⟨p, hp⟩
  step as ⟨i1, h1⟩
  step as ⟨g1, e1, l1⟩
  refine spec_bind (norms_spec _ g1 (l1.trans (by omega))) fun one hone => ?_
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨g0, e0, l0⟩
  refine spec_bind (norms_spec _ g0 (l0.trans (by omega))) fun zero hzero => ?_
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨g2, e2, l2⟩
  refine spec_bind (norms_spec _ g2 (l2.trans (by omega))) fun two htwo => ?_
  generalize alloc.vec.Vec.len s.row.counts = n at ln
  refine index_loop _ (fun k (w : Slice U64) => Tallied ρ xs w.val fun a z => f a z +
    if (a / 8 = block.val ∧ a % 8 < k) ∧ Over ρ (ρ.rounded xs[a]!) z y then 1 else 0) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · rintro r it it' w hr e ⟨w1, w2⟩
    have hr : r.val < 8 := hr
    have m1 : ρ.counts.length * (8 * block.val + r.val + 1) ≤ ρ.counts.length * (8 * ((xs.length + 7) / 8)) := Nat.mul_le_mul_left _ (by omega)
    have m2 : ρ.counts.length * (8 * ((xs.length + 7) / 8)) ≤ 25 * 128 := Nat.mul_le_mul n24 (by omega)
    rw [Nat.mul_succ] at m1; rw [Nat.mul_assoc] at w1
    unfold check.Sampled.count_loop.body
    simp only [e, bind_tc_ok, lanes, lift]
    step as ⟨j, hj⟩
    step as ⟨a, ha⟩
    have ea : a.val = 8 * block.val + r.val := by rw [ha, hj]
    refine spec_bind (Usize.mul_spec (x := n) (y := a) (by rw [ln, ea]; omega)) fun q hq => ?_
    rw [ln, ea] at hq
    refine spec_bind (aget one r hr) fun u1 hu1 => spec_bind (aget zero r hr) fun u0 hu0 => ?_
    refine spec_bind (aget two r hr) fun u2 hu2 => spec_bind (aget t r hr) fun u3 hu3 => ?_
    refine spec_bind (weigh_any (x := s.row) h.row u1 u0 u2 u3) fun E hE => ?_
    step as ⟨q', hq'⟩
    step as ⟨sl, back, f1, f2, f3⟩
    refine spec_bind (raise_spec (s := s) h.row E sl (f2.trans (by omega))) fun o ⟨o1, o2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, fun b hb gb z hz => ?_⟩
    · rw [f3, Nat.mul_assoc, ← w1]; simp
    dsimp only at w2 ⊢
    rw [f3, Slice.setSlice!_val, get_setSlice _ _ _ _ (by omega), o1, hq]
    by_cases c : b = 8 * block.val + r.val
    · have wi := good_within h.row gb
      have d1 : b / 8 = block.val := by omega
      have d2 : b % 8 = r.val := by omega
      have G (j) (hj : j < 128) := h.gram.2 b (by omega) j hj
      simp only [if_pos hb, d1, d2] at G
      have c1 (j) (hj : j < 128) : cell g1.val j r.val ≡ gram (ρ.rounded xs[b]!) 0 5 j [ZMOD 2 ^ 64] := by
        rw [cell, e1, get_slice _ _ _ (by omega), hp, hi]; exact (G j hj).1
      have c0 (j) (hj : j < 128) : cell g0.val j r.val ≡ gram (ρ.rounded xs[b]!) 5 1 j [ZMOD 2 ^ 64] := by
        rw [cell, e0, get_slice _ _ _ (by omega), h2, hp, hi]; exact (G j hj).2.1
      have c2 (j) (hj : j < 128) : cell g2.val j r.val ≡ gram (ρ.rounded xs[b]!) 6 5 j [ZMOD 2 ^ 64] := by
        rw [cell, e2, get_slice _ _ _ (by omega), h6, h5, hp, hi]; exact (G j hj).2.2
      have N (g : List (Array I64 8#usize)) (Γ : ℕ → ℤ) (hg : ∀ j < 128, cell g j r.val ≡ Γ j [ZMOD 2 ^ 64]) :
          (∑ j ∈ Ico 1 128, (x.auto.val[j]!).val * cell g j r.val) * 2 + (x.auto.val[0]!).val * cell g 0 r.val ≡
            (∑ j ∈ Ico 1 128, auto y.1 j * Γ j) * 2 + auto y.1 0 * Γ 0 [ZMOD 2 ^ 64] :=
        .add (.mul_right _ (.sum fun j hj => au j (mem_Ico.1 hj).2 ▸ (hg j (mem_Ico.1 hj).2).mul_left _))
          (au 0 (by norm_num) ▸ (hg 0 (by norm_num)).mul_left _)
      obtain ⟨p0, pe⟩ := lane_energy hx (reads h.row).sm.2 wi u1 u0 u2 u3 (hu1 ▸ (hone _ hr).trans (N _ _ c1))
        (hu0 ▸ (hzero _ hr).trans (N _ _ c0)) (hu2 ▸ (htwo _ hr).trans (N _ _ c2))
        (hu3 ▸ (ht _ hr).trans (congrArg (· % _) (sum_congr rfl fun l hl => sum_congr rfl fun n _ => congrArg (· ^ 2)
          (mixed_eq hx wi (Nat.succ_lt_succ (mem_range.1 hl)) (UScalar.hBounds _) fun j hj => by
            have := h.two.2 b hb l (mem_range.1 hl) j hj
            rw [d1, d2, show 1536 + 256 * l = 1280 + 256 * (l + 1) by ring] at this
            rwa [cell, tableAt, get_slice _ _ _ (by omega)])))) ρ (reads h.row).l (reads h.row).nP
      obtain ⟨E1, E2⟩ := hE p0
      have old : (sl.val[z]!).val = f b z := by
        rw [f1, get_slice _ _ _ (by omega), hq, ← c, w2 b hb gb z hz, if_neg (by omega), add_zero]
      rw [← c, if_pos (by omega), Nat.add_sub_cancel_left, o2 E2.1 E2.2 z hz (old ▸ hf b z), old]
      refine congrArg (_ + ·) (if_congr ?_ rfl rfl)
      rw [Over, ← pe, ← E1]
      have n : ((E.val.toNat : ℕ) : ℤ) = E.val := Int.toNat_of_nonneg E2.1
      rw [← n]
      exact ⟨fun k => ⟨by omega, by omega, by exact_mod_cast k⟩, fun k => by exact_mod_cast k.2.2⟩
    · have : b < 8 * block.val + r.val ∨ 8 * block.val + r.val < b := by omega
      rw [if_neg (by
        rcases this with k | k
        · have := place_lt hz k; omega
        · have := Nat.mul_le_mul_left ρ.counts.length (Nat.succ_le_of_lt k); rw [Nat.mul_succ] at this; omega), w2 b hb gb z hz]
      exact congrArg (_ + ·) (if_congr (by rw [← and_assoc]; exact and_congr_left fun _ => by omega) rfl rfl)
  · intro it it' w e hw
    unfold check.Sampled.count_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hw.1, fun a ha ga z hz => (hw.2 a ha ga z hz).trans ?_⟩
    exact congrArg (_ + ·) (if_congr (and_congr_left fun _ => by simp; omega) rfl rfl)
end Refine.RimeEarned.Pieces.Check
