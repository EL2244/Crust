import Refine.RimeEarned.Proof.Places
import Refine.RimeEarned.Proof.File.Image
/-! # The tables of the search for an offset -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

namespace Steer
/-- The score of one gain. -/
def s1 (ρ : Row) (b : ℕ) : ℕ := min ((min b (ρ.L - b) - ρ.d0) ^ 3) ρ.cap
theorem from64 (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  simp only [core.convert.num.FromU64U32.from]
  show (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans_le (by decide))]
theorem from32 (x : U16) : (core.convert.num.FromU32U16.from x).val = x.val := by
  simp only [core.convert.num.FromU32U16.from]
  show (x.bv.setWidth 32).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans_le (by decide))]
theorem cast16 (x : U64) (h : x.val < 65536) : (UScalar.cast .U16 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalar.size, UScalarTy.numBits] using h)
theorem cast16' (x : U32) (h : x.val < 65536) : (UScalar.cast .U16 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalar.size, UScalarTy.numBits] using h)
theorem cast32 (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalar.size, UScalarTy.numBits] using h)
theorem cell_val : params.CELL.val = 523776 := by simp [params.CELL]
theorem q_val : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
theorem phase_lt (x : ℕ) : RimeCapped.Group.phase x < 65536 := Nat.mod_lt _ (by norm_num)
theorem phase_spec (v : U32) (hv : v.val < q) : steer.phase v ⦃ r => r.val = RimeCapped.Group.phase v.val ⦄ := by
  unfold steer.phase
  simp only [lift, bind_tc_ok]
  have hq : q = 8380417 := rfl
  have a1 := from64 v
  have a2 := cell_val
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have a3 := from64 i2
  step as ⟨i4, e4⟩
  have a4 := from64 params.CELL
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  rw [cast16 _ (by omega), e7, e6, e4, a3, e2, e1, a1, a4, a2, RimeCapped.Group.phase, G]
theorem push_get {T : Type} [Inhabited T] (l : List T) (z : T) (j : ℕ) :
    (l ++ [z])[j]! = if j < l.length then l[j]! else if j = l.length then z else default := by
  simp only [List.getElem!_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
/-- The phases of a polynomial a, laid out three times, the middle third of a negated. -/
def Laid (v : List U16) (a : List U32) : Prop := v.length = 768 ∧ ∀ y < 768,
  (v[y]!).val = if y / 256 = 1 then RimeCapped.Group.phase ((q - (a[y % 256]!).val) % q) else RimeCapped.Group.phase (a[y % 256]!).val
theorem phases_spec (a : Array U32 256#usize) (ha : ∀ i < 256, (a.val[i]!).val < q) : steer.phases a ⦃ v => Laid v.val a.val ⦄ := by
  unfold steer.phases steer.phases_loop
  have hq : q = 8380417 := rfl
  refine index_loop _ (fun k (v : alloc.vec.Vec U16) => v.val.length = k ∧ ∀ y < k, (v.val[y]!).val =
    if y / 256 = 1 then RimeCapped.Group.phase ((q - (a.val[y % 256]!).val) % q) else RimeCapped.Group.phase (a.val[y % 256]!).val) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro y it it' v hy e ⟨h1, h2⟩
    have hy : y.val < 768 := hy
    unfold steer.phases_loop.body
    simp only [e, bind_tc_ok]
    have la : a.val.length = 256 := a.property
    step as ⟨d, ed⟩
    have hr : (y.val % 256) < 256 := Nat.mod_lt _ (by norm_num)
    split <;> rename_i hd
    · have hd1 : y.val / 256 = 1 := by rw [← ed, hd]; rfl
      step as ⟨m, em⟩
      step as ⟨x, ex⟩
      have hx' : x = a.val[y.val % 256]! := by rw [ex, getElem!_pos a.val (y.val % 256) (by omega)]; simp [em]
      have hx : x.val < q := hx' ▸ ha _ hr
      have qv := q_val
      step as ⟨u, eu⟩
      step as ⟨w, ew⟩
      step with phase_spec w (by rw [ew, qv]; exact Nat.mod_lt _ (by norm_num)) as ⟨z, ez⟩
      step as ⟨v', ev'⟩
      refine ⟨_, rfl, by simp [ev', h1], fun j hj => ?_⟩
      rw [ev', push_get]
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show j < y.val + 1 from hj) with c | rfl
      · rw [if_pos (by omega)]; exact h2 j c
      · rw [if_neg (by omega), if_pos h1.symm, ez, ew, eu, qv, ← hx', if_pos hd1]
    · step as ⟨m, em⟩
      step as ⟨x, ex⟩
      have hx' : x = a.val[y.val % 256]! := by rw [ex, getElem!_pos a.val (y.val % 256) (by omega)]; simp [em]
      have hx : x.val < q := hx' ▸ ha _ hr
      step with phase_spec x hx as ⟨z, ez⟩
      step as ⟨v', ev'⟩
      refine ⟨_, rfl, by simp [ev', h1], fun j hj => ?_⟩
      rw [ev', push_get]
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show j < y.val + 1 from hj) with c | rfl
      · rw [if_pos (by omega)]; exact h2 j c
      · have : ¬ y.val / 256 = 1 := fun h => hd (by scalar_tac)
        rw [if_neg (by omega), if_pos h1.symm, ez, ← hx', if_neg this]
  · rintro it it' v e ⟨h1, h2⟩
    unfold steer.phases_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
/-- Finite sums as list sums, for the kernel. -/
theorem sum_list (f : ℕ → ℕ) (n : ℕ) : ∑ b ∈ range n, f b = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp
def one (ρ : Row) : ℕ := ((List.range ρ.L).map (s1 ρ)).sum
def two (ρ : Row) : ℕ := ((List.range ρ.L).map fun b => s1 ρ b ^ 2).sum
/-- Facts on the scores of the rows. -/
theorem rows_scores : ∀ ρ ∈ rows, ρ.cap < 2 ^ 10 ∧ ρ.d0 ≤ 20 ∧ ρ.S0 < 2 ^ 20 ∧ one ρ ^ 2 ≤ two ρ * ρ.L ∧ two ρ ≤ ρ.L * ρ.cap ^ 2 ∧
    one ρ ≤ ρ.L * ρ.cap := by decide +kernel
theorem s1_le (ρ : Row) (b : ℕ) : s1 ρ b ≤ ρ.cap := min_le_right _ _
theorem moments_spec (h : IsRow x ρ) : steer.moments x ⦃ one' two' => one'.val = one ρ ∧ two'.val = two ρ ⦄ := by
  obtain ⟨hc, hd, -, -, -, -⟩ := rows_scores ρ h.1
  have hL := (h.sizes).L
  unfold steer.moments steer.moments_loop
  refine span_loop steps32 _ (fun k (s : U64 × U64) => s.1.val = ((List.range k).map (s1 ρ)).sum ∧
    s.2.val = ((List.range k).map fun b => s1 ρ b ^ 2).sum ∧ s.1.val ≤ k * 2 ^ 10 ∧ s.2.val ≤ k * 2 ^ 20) _ _ _ _ (by simp) ?_ ?_
  · rintro b it it' ⟨o, w⟩ - hb e ⟨h1, h2, h3, h4⟩
    have hb : b.val < ρ.L := by rw [← h.l]; exact hb
    unfold steer.moments_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨d, ed⟩
    step as ⟨m, em⟩
    have hm : m.val = min b.val (ρ.L - b.val) := by
      rw [em]; simp only [core.cmp.impls.OrdU32.min]; split <;> simp_all [h.l]
      omega
    have hm' : (UScalar.cast UScalarTy.U8 m).val = min b.val (ρ.L - b.val) := by
      rw [UScalar.cast_val_eq, hm]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step with score_spec h as ⟨sc, esc⟩
    have hs : sc.val = s1 ρ b.val := by
      rw [esc]; simp [nats, Array.make, hm', s1]
    have hs' : sc.val < 2 ^ 10 := by rw [hs]; exact (s1_le ρ _).trans_lt hc
    have f1 := from64 sc
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    step as ⟨z, ez⟩
    left
    simp only at h1 h2 h3 h4
    have q1 : (List.map (s1 ρ) (List.range (b.val + 1))).sum = (List.map (s1 ρ) (List.range b.val)).sum + s1 ρ b.val := by
      simp [List.range_succ]
    have q2 : (List.map (fun b => s1 ρ b ^ 2) (List.range (b.val + 1))).sum =
        (List.map (fun b => s1 ρ b ^ 2) (List.range b.val)).sum + s1 ρ b.val ^ 2 := by simp [List.range_succ]
    have sq : sc.val * sc.val < 2 ^ 20 := by nlinarith
    have sq' : s1 ρ b.val * s1 ρ b.val = s1 ρ b.val ^ 2 := (Nat.pow_two _).symm
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · show u.val = _; rw [eu, f1, hs, q1, h1]
    · show z.val = _; rw [ez, ev, f1, q2, h2, hs, sq']
    · show u.val ≤ _; rw [eu, f1]; omega
    · show z.val ≤ _; rw [ez, ev, f1]; omega
  · rintro it it' ⟨o, w⟩ e ⟨h1, h2, -, -⟩
    unfold steer.moments_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [h.l] at h1 h2
    exact ⟨h1, h2⟩
def screenOf (ρ : Row) (r : ℕ) : ℕ :=
  r * ρ.S0 / (ρ.k - 1) + 5 * (256 * r * (ρ.k - 1 - r) * (two ρ * ρ.L - one ρ ^ 2) / ((ρ.k - 1) * ρ.L ^ 2)).sqrt / 2 + 3 * ρ.cap
theorem screen_eq (g : Group) (r : ℕ) : g.screen r = screenOf g.ρ r := by
  simp only [Group.screen, screenOf, one, two, s1, ← sum_list]
theorem bound_spec (h : IsRow x ρ) (r : U64) (hr : r.val ≤ ρ.k - 1) : steer.bound x r ⦃ b => b.val = screenOf ρ r.val ⦄ := by
  obtain ⟨hc, hd, hS, cs, t2, t1⟩ := rows_scores ρ h.1
  have hL : 16 ≤ ρ.L ∧ ρ.L ≤ 44 := by have := h.sizes.L; omega
  have zk := h.sizes.k
  unfold steer.bound
  simp only [lift, bind_tc_ok]
  step with moments_spec h as ⟨p, eo, ew⟩
  refine spec_bind (scored_spec h) fun n en => ?_
  have ea : (UScalar.cast .U64 n).val = ρ.k - 1 := (usize_cast_u64 n).trans en
  generalize UScalar.cast .U64 n = all at ea
  obtain ⟨o, w⟩ := p
  simp only at eo ew ⊢
  have fl := from64 x.l
  rw [h.l] at fl
  have c2 : ρ.cap ^ 2 ≤ 2 ^ 20 := by nlinarith
  have l2 : ρ.L * ρ.L ≤ 44 * 44 := Nat.mul_le_mul hL.2 hL.2
  have hw : w.val * ρ.L ≤ 44 * 44 * 2 ^ 20 := by
    rw [ew]
    calc two ρ * ρ.L ≤ ρ.L * ρ.cap ^ 2 * ρ.L := Nat.mul_le_mul_right _ t2
      _ = ρ.L * ρ.L * ρ.cap ^ 2 := by ring
      _ ≤ 44 * 44 * 2 ^ 20 := Nat.mul_le_mul l2 c2
  have ho : o.val ≤ 44 * 2 ^ 10 := by rw [eo]; nlinarith [hL.2]
  have fs := from64 x.s0
  have fc := from64 x.cap
  rw [h.s0] at fs
  rw [h.cap] at fc
  have mx := U64.max_eq
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  have m1 : i.val * i1.val ≤ 2048 * 8 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i2, ei2⟩
  have m3 : w.val * (core.convert.num.FromU64U32.from x.l).val ≤ 44 * 44 * 2 ^ 20 := by rw [fl]; exact hw
  step as ⟨i3, ei3⟩
  have m4 : o.val * o.val ≤ 44 * 44 * 2 ^ 20 := (Nat.mul_le_mul ho ho).trans (by norm_num)
  step as ⟨i4, ei4⟩
  have c4 : i4.val ≤ i3.val := by rw [ei3, ei4, fl, eo, ew, ← Nat.pow_two]; exact cs
  step as ⟨i5, ei5⟩
  have m6 : i2.val * i5.val ≤ 2048 * 8 * (44 * 44 * 2 ^ 20) := by
    rw [ei2, ei5]; exact Nat.mul_le_mul m1 ((Nat.sub_le _ _).trans (ei3 ▸ m3))
  step as ⟨i6, ei6⟩
  have m7 : all.val * (core.convert.num.FromU64U32.from x.l).val ≤ 8 * 44 := by rw [fl]; exact Nat.mul_le_mul (by omega) hL.2
  step as ⟨i7, ei7⟩
  have m8 : i7.val * (core.convert.num.FromU64U32.from x.l).val ≤ 8 * 44 * 44 := by
    rw [ei7]; exact Nat.mul_le_mul m7 (fl ▸ hL.2)
  step as ⟨i8, ei8⟩
  have p8 : 0 < i8.val := by rw [ei8, ei7, fl]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  step as ⟨i9, ei9⟩
  simp only [core.num.U64.isqrt, bind_tc_ok]
  have le9 : i9.val ≤ 2048 * 8 * (44 * 44 * 2 ^ 20) := by
    rw [ei9]; exact (Nat.div_le_self _ _).trans (ei6 ▸ m6)
  have sp : (⟨BitVec.ofNat 64 i9.val.sqrt⟩ : U64).val = i9.val.sqrt := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ((Nat.sqrt_le_self _).trans_lt (by omega))
  have sq : i9.val.sqrt < 2 ^ 23 := Nat.sqrt_lt'.2 (by omega)
  have m11 : r.val * (core.convert.num.FromU64U32.from x.s0).val ≤ 8 * 2 ^ 20 := by rw [fs]; exact Nat.mul_le_mul (by omega) hS.le
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  have b12 : i12.val ≤ i11.val := e12 ▸ Nat.div_le_self _ _
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  step as ⟨i15, e15⟩
  step as ⟨i17, e17⟩
  step as ⟨i18, e18⟩
  have e9 : i9.val = 256 * r.val * (ρ.k - 1 - r.val) * (two ρ * ρ.L - one ρ ^ 2) / ((ρ.k - 1) * ρ.L ^ 2) := by
    rw [ei9, ei6, ei2, ei5, ei3, ei4, ei, ei1, ei8, ei7, fl, eo, ew, ea]; simp only [pow_two, mul_assoc]
  rw [cast32 _ (by rw [e18, e15, e14, e13, sp, e17, fc]; omega), e18, e15, e12, e14, e13, sp, e11, e17, fs, fc, ea,
    screenOf, ← e9]
/-- The image of v0. -/
def imageOf (g : Group) (F : File) : Vector Rq g.ρ.k := g.A.times fun i => if i < 256 then F.v0 i else 0
/-- The tables of the search: the image P, its laid-out phases, and the bounds of the screen. -/
structure IsSteering (ρ : Row) (P : Vector Rq ρ.k) (s : steer.Steering) : Prop where
  (image : s.image.val.length = ρ.k ∧ AllRed s.image.val ρ.k ∧ vq s.image.val ρ.k = P)
  (first : s.first.val.length = ρ.k - 1 ∧ ∀ r < ρ.k - 1, Laid (s.first.val[r]!).val (s.image.val[r + 1]!).val)
  (bounds : s.bounds.val.length = ρ.k - 1 ∧ ∀ r < ρ.k - 1, (s.bounds.val[r]!).val = screenOf ρ (r + 1))
theorem new_spec (h : IsGroup gx g) {f F} (hf : IsFile f F) : steer.Steering.new gx f ⦃ s => IsSteering g.ρ (imageOf g F) s ⦄ := by
  have zk := h.row.sizes.k
  have := usize_big
  unfold steer.Steering.new steer.Steering.new_loop
  refine spec_bind (Files.first_column_spec h f.v0 hf.v0) fun im ⟨l0, r0, e0⟩ => ?_
  have l0 : im.val.length = g.ρ.k := l0
  refine spec_bind (scored_spec h.row) fun n k2 => ?_
  refine spec_bind (index_loop _ (fun k (t : alloc.vec.Vec (alloc.vec.Vec U16) × alloc.vec.Vec U32) =>
    t.1.val.length = k ∧ (∀ r < k, Laid (t.1.val[r]!).val (im.val[r + 1]!).val) ∧ t.2.val.length = k ∧
      ∀ r < k, (t.2.val[r]!).val = screenOf g.ρ (r + 1))
    (fun t => IsSteering g.ρ (imageOf g F) ⟨im, t.1, t.2⟩) _ _ _ (by simp) ⟨by simp, nofun, by simp, nofun⟩ ?_ ?_) ?_
  · rintro s it it' ⟨v, b⟩ hs e ⟨h1, h3, h4, h5⟩
    have hs : s.val < g.ρ.k - 1 := k2 ▸ hs
    unfold steer.Steering.new_loop.body
    simp only [e, bind_tc_ok] at h1 h3 h4 h5 ⊢
    step as ⟨s1, es1⟩
    refine spec_bind (Basics.vec_index im s1 (by omega)) fun a ea => ?_
    rw [es1] at ea
    step with phases_spec a (ea ▸ r0.2 _ (by omega)) as ⟨w, hw⟩
    step as ⟨f', ef'⟩
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    have hi1 : i1.val = s.val + 1 := by rw [ei1, ei]; simp
    step with bound_spec h.row i1 (by omega) as ⟨i2, ei2⟩
    step as ⟨b', eb'⟩
    refine ⟨_, rfl, by simp [ef', h1], fun r hr => ?_, by simp [eb', h4], fun r hr => ?_⟩
    · simp only [ef', push_get]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with c | rfl
      · rw [if_pos (by omega)]; exact h3 r c
      · rw [if_neg (by omega), if_pos h1.symm, ← ea]; exact hw
    · simp only [eb', push_get]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with c | rfl
      · rw [if_pos (by omega)]; exact h5 r c
      · rw [if_neg (by omega), if_pos h4.symm, ei2, hi1]
  · rintro it it' ⟨v, b⟩ e ⟨h1, h3, h4, h5⟩
    unfold steer.Steering.new_loop.body
    simp only [e, bind_tc_ok]
    rw [k2] at h1 h3 h4 h5
    exact (spec_ok _).2 ⟨_, rfl, ⟨l0, r0, e0⟩, ⟨h1, h3⟩, h4, h5⟩
  · rintro ⟨v, b⟩ hf
    exact (spec_ok _).2 hf
end Steer
end Refine.RimeEarned
