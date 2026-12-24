import Refine.RimeEarned.Proof.Groups.Sets
import Refine.RimeEarned.Proof.Rows
import Refine.RimeEarned.Proof.Prime
/-! # The short calls of class.rs -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
variable {x : groups.class.Class}
/-- The class has a row of kind 3. Its other fields are not read. -/
structure Pre (x : groups.class.Class) (ρ : Row) : Prop where (row : IsRow x.row ρ) (kind : ρ.kind = .groups)
theorem Pre.three (h : Pre x ρ) : Three ρ := ⟨h.row.1, h.kind⟩
omit [rime_earned.Ext] in
theorem Three.ranges (h : Three ρ) : 13 ≤ ρ.T ∧ ρ.T ≤ 17 ∧ 19 ≤ ρ.N ∧ ρ.N ≤ 25 ∧ 3 ≤ ρ.h ∧ ρ.h ≤ 5 ∧ 7 ≤ m ρ ∧ m ρ ≤ 9 ∧
    m ρ + ρ.T = ρ.N + 1 ∧ ρ.l = 7 ∧ ρ.k = 8 := by have := h.nums; omega
theorem IsClass.pre (h : IsClass x ρ) : Pre x ρ := ⟨h.row, h.kind⟩
theorem to_i64 (u : Usize) (h : u.val < 2 ^ 32) : (UScalar.hcast .I64 u).val = u.val := by
  rw [UScalar.hcast_val_eq]; exact Signed.b64 (by rw [abs_lt]; omega)
theorem to_size (v : I64) {n : ℕ} (e : v.val = n) (h : n < 2 ^ 32) : (IScalar.hcast .Usize v).val = n := by
  have : (2 : ℤ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
    pow_le_pow_right₀ (by norm_num) (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
  rw [IScalar.hcast_val_eq, e, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
theorem Pre.t (h : Pre x ρ) : groups.class.Class.t x ⦃ r => r.val = ρ.T ⦄ := (spec_ok _).2 h.row.t
theorem Pre.n (h : Pre x ρ) : groups.class.Class.n x ⦃ r => r.val = ρ.N ⦄ := (spec_ok _).2 h.row.n
theorem Pre.h (h : Pre x ρ) : groups.class.Class.h x ⦃ r => r.val = ρ.h ⦄ := (spec_ok _).2 h.row.h
theorem Pre.m (h : Pre x ρ) : groups.class.Class.m x ⦃ r => r.val = m ρ ⦄ := RimeEarned.holders_spec h.row
theorem Pre.small (h : Pre x ρ) : groups.class.Class.small x ⦃ r => r.val = 3 ⦄ := by
  have := h.three.ranges
  have := @usize_big
  unfold groups.class.Class.small
  refine spec_bind h.h fun a ha => ?_
  rw [if_neg (show ¬ a < 3#usize from show ¬ a.val < 3 by omega)]
  exact (spec_ok _).2 rfl
theorem Pre.l (h : Pre x ρ) : groups.class.Class.l x ⦃ r => r.val = 7 ⦄ :=
  spec_mono (l1_spec h.row) fun _ e => e.trans h.three.nums.2.1
theorem Pre.polys (h : Pre x ρ) : groups.class.Class.polys x ⦃ r => r.val = 15 ⦄ :=
  spec_mono (both_spec h.row) fun _ e => by have := h.three.ranges; omega
theorem Pre.seeds (h : Pre x ρ) : groups.class.Class.seeds x ⦃ r => r.val = seeds ρ ⦄ := by
  have := h.three.ranges
  have := @usize_big
  unfold groups.class.Class.seeds
  refine spec_bind h.n fun a ha => ?_
  step as ⟨b, hb⟩
  refine spec_bind h.h fun c hc => ?_
  step as ⟨d, hd⟩
  exact spec_mono (choose_spec b d (by omega)) fun r hr => by rw [hr, hb, hd, ha, hc]; rfl
omit [rime_earned.Ext] in
theorem kappa_range (h : Three ρ) (z : ℕ) : 1 ≤ kappa ρ z ∧ kappa ρ z ≤ 5 := by
  have := h.ranges
  unfold kappa
  split_ifs
  · omega
  · exact ⟨Nat.div_pos (Nat.gcd_le_right _ (by omega)) (Nat.gcd_pos_of_pos_right _ (by omega)), (Nat.div_le_self _ _).trans (by omega)⟩
theorem Pre.kappa (h : Pre x ρ) (z : Usize) : groups.class.Class.kappa x z ⦃ r => r.val = kappa ρ z.val ⦄ := by
  have := h.three.ranges
  have := @usize_big
  have kr := kappa_range h.three z.val
  unfold groups.class.Class.kappa
  refine spec_bind h.h fun a ha => ?_
  unfold Groups.kappa at kr ⊢
  split_ifs with c d d
  · exact (spec_ok _).2 rfl
  · exact absurd (ha ▸ c : z.val ≤ ρ.h) d
  · exact absurd (show z.val ≤ a.val from ha ▸ d) c
  rw [if_neg d] at kr
  refine spec_bind h.h fun a1 h1 => spec_bind h.h fun a2 h2 => spec_bind (gcd_spec z a2) fun g hg => ?_
  have : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ (by omega)
  step as ⟨r, hr⟩
  rw [hg, h1, h2] at hr
  rw [to_i64 r (by omega), hr]
/-- The least common multiple of kappa(1) to kappa(k - 1). -/
def barTo (ρ : Row) (k : ℕ) : ℕ := (List.range' 1 (k - 1)).foldl (fun a z => a.lcm (Groups.kappa ρ z)) 1
theorem Pre.bar (h : Pre x ρ) : groups.class.Class.kappa_bar x ⦃ r => r.val = bar ρ ⦄ := by
  have := h.three.ranges
  have := @usize_big
  have small : ∀ ρ ∈ rows, ρ.kind = .groups → ∀ k < 11, 1 ≤ barTo ρ k ∧ barTo ρ k ≤ 5 := by decide +kernel
  unfold groups.class.Class.kappa_bar
  refine spec_bind h.m fun a ha => ?_
  step as ⟨b, hb⟩
  unfold groups.class.Class.kappa_bar_loop
  refine index_loop _ (fun k (s : I64) => 1 ≤ k ∧ s.val = barTo ρ k) _ _ _ _ (by simp; omega) ⟨by simp, rfl⟩ ?_ ?_
  · rintro z it it' s hz e ⟨h1, h2⟩
    have kr := kappa_range h.three z.val
    have br := small ρ h.row.1 h.kind z.val (by omega)
    simp only [groups.class.Class.kappa_bar_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (h.kappa z) fun k1 e1 => ?_
    have p : s.val * k1.val = (barTo ρ z.val * Groups.kappa ρ z.val : ℕ) := by rw [h2, e1]; push_cast; rfl
    have p' : barTo ρ z.val * Groups.kappa ρ z.val ≤ 5 * 5 := Nat.mul_le_mul br.2 kr.2
    step as ⟨i1, hi1⟩
    refine spec_bind (h.kappa z) fun k2 e2 => spec_bind (gcd_spec _ _) fun g hg => ?_
    rw [to_size s h2 (by omega), to_size k2 e2 (by omega)] at hg
    have g0 : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ (by omega)
    have g1 : g.val ≤ 5 := by rw [hg]; exact (Nat.gcd_le_right _ (by omega)).trans kr.2
    have eg := to_i64 g (by omega)
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [ho, hi1, p, eg, hg, Int.tdiv_eq_ediv_of_nonneg (by positivity), ← Int.natCast_div]
    unfold barTo
    rw [Nat.add_sub_cancel, show z.val = z.val - 1 + 1 by omega, List.range'_concat, List.foldl_append, Nat.add_sub_cancel,
      show 1 + 1 * (z.val - 1) = z.val - 1 + 1 by omega]
    rfl
  · rintro it it' s e ⟨-, h2⟩
    simp only [groups.class.Class.kappa_bar_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, hb, ha]; rfl⟩
theorem put_spec (out : alloc.vec.Vec U8) (y : U64) (h : out.length ≤ 2 ^ 20) :
    groups.class.put out y ⦃ r => bytes r.val = bytes out.val ++ le 8 y.val ∧ r.length = out.length + 8 ⦄ := by
  have := @usize_big
  unfold groups.class.put
  simp only [lift, bind_tc_ok]
  refine spec_mono (extend_spec out _ (by simp at h ⊢; omega)) fun r hr => ?_
  exact ⟨by rw [hr, bytes_append, Array.val_to_slice, u64_to_le], by simp [hr]⟩
theorem ceil128 (a b : U128) (hb : 2 ≤ b.val) : core.num.U128.div_ceil a b ⦃ r => r.val = a.val ⌈/⌉ b.val ⦄ := by
  rw [Nat.ceilDiv_eq_add_pred_div]; exact Rust.roundUp_spec a b (by omega)
theorem class_steps (h : IsClass x ρ) (z : Usize) (hz : 1 ≤ z.val ∧ z.val ≤ m ρ) : groups.class.Class.steps x z
    ⦃ a => (a.val[0]!).val = (steps ρ z.val).1 ∧ (a.val[1]!).val = (steps ρ z.val).2 ⦄ := by
  have := h.three.ranges
  have := @usize_big
  have facts : ∀ ρ ∈ rows, ρ.kind = .groups → ρ.P1 ≤ 1000 ∧ ρ.P2 ≤ 1000 ∧ ∀ z < 9, (line (ρ.T, ρ.N, ρ.h)).1[z]! ≤ 10 ^ 7 := by
    decide +kernel
  obtain ⟨f1, f2, f3⟩ := facts ρ h.row.1 h.kind
  have ea := h.alpha (z.val - 1) (by omega)
  have ba := f3 (z.val - 1) (by omega)
  have e1 := h.row.p1
  have e2 := h.row.p2
  unfold groups.class.Class.steps groups.class.Class.steps_loop
  refine spec_mono (fill_loop _ (fun p (u : U64) => u.val =
    (1024 * (line (ρ.T, ρ.N, ρ.h)).1[z.val - 1]! * (if p = 0 then ρ.P1 else ρ.P2) ^ 2) ⌈/⌉ 10 ^ 9) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => ⟨hr.1 0 (by simp) (by simp), hr.1 1 (by simp) (by simp)⟩
  · intro p it it' o _ hp e _ _
    have hp : p.val < 2 := hp
    simp only [groups.class.Class.steps_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    refine spec_bind (array_index x.alpha i (by simp; omega)) fun a ha => ?_
    have ew : ((Array.make 2#usize [x.row.p1, x.row.p2]).val[p.val]!).val = if p.val = 0 then ρ.P1 else ρ.P2 := by
      rcases (by omega : p.val = 0 ∨ p.val = 1) with c | c <;> simp [c, Array.make, e1, e2]
    have bw : (if p.val = 0 then ρ.P1 else ρ.P2) ≤ 1000 := by split_ifs <;> omega
    generalize (if p.val = 0 then ρ.P1 else ρ.P2) = w at ew bw ⊢
    rw [hi] at ha
    rw [← ha] at ea
    rw [← ea] at ba ⊢
    refine spec_bind (array_index _ p (by simpa using hp)) fun w1 h1 => ?_
    have q1 : a.val * w ≤ 10 ^ 7 * 1000 := Nat.mul_le_mul ba bw
    have q2 : a.val * w * w ≤ 10 ^ 7 * 1000 * 1000 := Nat.mul_le_mul q1 bw
    rw [← h1] at ew
    have q3 : a.val * w1.val ≤ 10 ^ 7 * 1000 := ew ▸ q1
    step as ⟨i3, h3⟩
    refine spec_bind (array_index _ p (by simpa using hp)) fun w2 h2 => ?_
    rw [← h1] at h2
    have q4 : i3.val * w2.val ≤ 10 ^ 7 * 1000 * 1000 := by rw [h3, h2, ew]; exact q2
    step as ⟨i5, h5⟩
    rw [h3, h2, ew] at h5
    have eg : groups.class.GRID.val = 5 := by unfold groups.class.GRID; rfl
    step as ⟨i7, h7⟩
    step as ⟨wh, hw⟩
    have ewh : wh.val = 1024 * a.val * w ^ 2 := by
      rw [hw, h7, eg, show (core.convert.num.FromU128U64.from i5).val = i5.val by simp, h5, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)]
      ring
    refine spec_bind (ceil128 wh _ (by simp)) fun c hc => ?_
    have bc : c.val ≤ wh.val := by
      rw [hc, Nat.ceilDiv_eq_add_pred_div]
      show (wh.val + 1000000000 - 1) / 1000000000 ≤ _
      omega
    have : 1024 * a.val * w ^ 2 = 1024 * (a.val * w * w) := by ring
    step as ⟨o', ho⟩
    refine ⟨_, ?_, by rw [ho]⟩
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (show c.val < 2 ^ UScalarTy.U64.numBits from show c.val < 2 ^ 64 by omega), hc, ewh]; rfl
  · intro it it' o e
    unfold groups.class.Class.steps_loop.body
    simp [e]
theorem class_shape (h : IsClass x ρ) (a : Array U64 2#usize) (hf : Gauss.Fits ((a.val[0]!).val, 1) ((a.val[1]!).val, 1) ρ.l ρ.k) :
    groups.class.Class.shape x a ⦃ s => Gauss.IsShape s ((a.val[0]!).val, 1) ((a.val[1]!).val, 1) ρ.l ρ.k ⦄ := by
  have := h.three.ranges
  have := @usize_big
  unfold groups.class.Class.shape
  refine spec_bind (array_index a 0#usize (by simp)) fun u hu => spec_bind (array_index a 1#usize (by simp)) fun v hv => ?_
  refine spec_bind h.pre.l fun l hl => spec_bind h.pre.polys fun p hp => spec_bind h.pre.l fun l' hl' => ?_
  step as ⟨k, hk⟩
  have el : l.val = ρ.l := by omega
  have ek : k.val = ρ.k := by omega
  rw [← el, ← ek] at hf ⊢
  subst hu hv
  exact Gauss.new_spec (_, 1#u64) (_, 1#u64) l k hf
end Refine.RimeEarned.Groups
