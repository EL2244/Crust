import Refine.Pingo.Proof.Engine.Check.WideCoin
/-! # The claim at the coin, and the error -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open ControlFlow Rust.Scalar
variable (τ : Tower) {c : check.Claim} {n : ℕ} {t : Triple τ.E} (h : IsClaim τ c n t)
include h

theorem fold_of (b size : Usize) (hb : 2 ≤ b.val ∧ b.val ≤ 8) (hs : size.val ≤ n ∧ n ≤ b.val * size.val ∧ n < 2 ^ 28 ∧ 0 < size.val)
    (hw : IsSmall c.y → 32 ∣ size.val) (shown : Slice ext.Ext) (s : ℕ → τ.E)
    (hl : shown.val.map (extVal τ) = (List.range (2 * b.val - 2)).map fun m => s (m + 1))
    (coin : ext.Ext) : check.Claim.fold c b size shown coin ⦃ r => ∃ d, r = .Ok d ∧ ¬ IsSmall d.y ∧
      IsClaim τ d size.val (t.next τ.byte b.val size.val s (extVal τ coin)) ⦄ := by
  have at' {l : List ext.Ext} {m : ℕ} {f : ℕ → τ.E} (e : l.map (extVal τ) = (List.range m).map f) :
      l.length = m ∧ ∀ i < m, extVal τ l[i]! = f i := by
    have hm : l.length = m := by simpa using congrArg List.length e
    refine ⟨hm, fun i hi => ?_⟩
    have := congrArg (·[i]?) e
    rw [getElem!_pos l i (by omega)]
    simpa [List.getElem?_eq_getElem (show i < l.length by omega), hi] using this
  obtain ⟨s1, s2⟩ := at' hl
  obtain ⟨i, e1, v1⟩ := mulU 2#usize b (by simp; omega)
  replace v1 : i.val = 2 * b.val := v1
  obtain ⟨i1, e2, v2⟩ := subU i 1#usize (by simp; omega)
  replace v2 : i1.val = 2 * b.val - 1 := by rw [v2, v1]; rfl
  unfold check.Claim.fold
  step with basis_spec τ b (by omega) coin as ⟨near, hn⟩
  simp only [e1, e2, bind_tc_ok]
  step with basis_spec τ i1 (by omega) coin as ⟨far, hf⟩
  obtain ⟨n1, n2⟩ := at' hn
  obtain ⟨f1, f2⟩ := at' hf
  rw [v2] at f1 f2
  have l : check.Claim.fold_loop ⟨1#usize, i1⟩ b shown far c.z ext.Ext.ZERO ⦃ x z => extVal τ x = t.Z + ∑ k ∈ Finset.Ico 1 b.val, s k ∧
      extVal τ z = ∑ m ∈ Finset.Ico 1 (2 * b.val - 1), Engine.lag τ.byte (2 * b.val - 1) m (extVal τ coin) * s m ⦄ := by
    unfold check.Claim.fold_loop
    refine index_loop _ (fun j (q : ext.Ext × ext.Ext) => 1 ≤ j ∧ extVal τ q.1 = t.Z + ∑ k ∈ Finset.Ico 1 (min j b.val), s k ∧
      extVal τ q.2 = ∑ m ∈ Finset.Ico 1 j, Engine.lag τ.byte (2 * b.val - 1) m (extVal τ coin) * s m) _ _ _ _ (by simp; omega)
      ⟨le_rfl, by rw [show min (1#usize).val b.val = 1 by simp; omega]; simp [h.2.2], by simp [ext_zero]⟩ ?_ ?_
    · rintro m it it' ⟨x, z⟩ hm e ⟨g0, g1, g2⟩
      dsimp only at g1 g2
      obtain ⟨k, e3, v3⟩ := subU m 1#usize g0
      replace v3 : k.val = m.val - 1 := v3
      have sk : extVal τ shown.val[k.val]! = s m.val := by rw [s2 _ (by omega), v3, Nat.sub_add_cancel g0]
      simp only [check.Claim.fold_loop.body, e, bind_tc_ok, uncurry_apply_pair, e3, getS shown k (by omega), getV far m (by omega)]
      have p : (if m < b then ext.Ext.plus x shown.val[k.val]! else ok x) ⦃ r => extVal τ r = t.Z + ∑ k ∈ Finset.Ico 1 (min (m.val + 1) b.val), s k ⦄ := by
        split_ifs with u
        · replace u : m.val < b.val := u
          refine spec_mono (ext_plus_spec τ _ _) fun r hr => ?_
          rw [hr, g1, sk, min_eq_left u.le, min_eq_left (by omega), Finset.sum_Ico_succ_top g0, add_assoc]
        · replace u : ¬ m.val < b.val := u
          rw [spec_ok, g1, min_eq_right (by omega), min_eq_right (by omega)]
      step with p as ⟨x1, h1⟩
      step with times_spec τ as ⟨y, h2⟩
      step with ext_plus_spec τ as ⟨z1, h3⟩
      exact ⟨_, rfl, by omega, h1, by rw [h3, h2, g2, sk, f2 _ (by omega), Finset.sum_Ico_succ_top g0]⟩
    · rintro it it' ⟨x, z⟩ e ⟨_, g1, g2⟩
      simp only [check.Claim.fold_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rwa [min_eq_right (by omega)] at g1, v2 ▸ g2⟩
  step with l as ⟨first, z, l1, l2⟩
  rw [← alloc.vec.Vec.index_slice_index, getV far 0#usize (by simp; omega), bind_tc_ok]
  step with times_spec τ as ⟨y, h2⟩
  step with ext_plus_spec τ as ⟨z1, h3⟩
  obtain ⟨w, hw'⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) first
  simp only [ext.Ext.Insts.ZeroizeZeroize.zeroize, hw', bind_tc_ok]
  have nl : near.deref.length = b.val := by simpa using n1
  have conv (X : ℕ → τ.E) : (fun k => if k < size.val then ∑ j ∈ range near.deref.length, extVal τ near.deref.val[j]! * X (j * size.val + k) else 0) =
      Engine.fold τ.byte b.val size.val X (extVal τ coin) := funext fun k => by
    rw [Engine.fold, nl, deref_val]
    split_ifs
    · exact Finset.sum_congr rfl fun j hj => by rw [n2 j (Finset.mem_range.1 hj)]
    · rfl
  refine spec_bind (at_coin_spec τ h.1 near.deref size (by omega) ⟨hs.1, hs.2.2.1⟩) ?_
  rintro _ ⟨x', rfl, hx⟩
  simp only [branch_ok, bind_tc_ok]
  have right : check.Right.at_coin c.y near.deref size ⦃ r => ∃ o, r = .Ok o ∧ IsVector τ o size.val fun k =>
      if k < size.val then ∑ j ∈ range near.deref.length, extVal τ near.deref.val[j]! * t.Y (j * size.val + k) else 0 ⦄ := by
    have hy := h.2.1
    cases e : c.y with
    | Small y => rw [e] at hy hw; exact small_at_coin_spec τ hy _ size (by omega) (by omega) (hw trivial)
    | Wide y => rw [e] at hy; exact at_coin_spec τ hy _ size (by omega) ⟨hs.1, hs.2.2.1⟩
  refine spec_bind right ?_
  rintro _ ⟨y', rfl, hy⟩
  simp only [branch_ok, bind_tc_ok, spec_ok]
  rw [conv] at hx hy
  refine ⟨_, rfl, id, hx, hy, ?_⟩
  rw [h3, h2, l1, l2, f2 _ (by simp; omega), Triple.next, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < 2 * b.val - 1 by omega), add_comm]
  congr 1
  exact Finset.sum_congr rfl fun m hm => by rw [Triple.told, if_neg (by have := (Finset.mem_Ico.1 hm).1; omega)]

theorem error_of (hn : 0 < n) (hw : ¬ IsSmall c.y) (x γ : ext.Ext) :
    check.Claim.error c x γ ⦃ r => extVal τ r = t.delta (extVal τ x) (extVal τ γ) ⦄ := by
  have hy := h.2.1
  unfold check.Claim.error
  cases e : c.y with
  | Small y => rw [e] at hw; exact absurd trivial hw
  | Wide y =>
    rw [e] at hy
    simp only [check.Right.runs]
    step with vector_runs_spec τ hy 0#usize 1#usize (by simp) as ⟨u, hu⟩
    have l (o) : check.Claim.error_loop ⟨0#usize, 8#usize⟩ u o ⦃ r => extVal τ r = runAt τ u 0 ⦄ := by
      unfold check.Claim.error_loop
      refine index_loop _ (fun j (q : Std.Array U32 8#usize) => ∀ d < j, q.val[d]! = (u.val[d]!).val[0]!) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro d it it' q hd e g
        simp (disch := decide) only [check.Claim.error_loop.body, e, bind_tc_ok, uncurry_apply_pair, getA _ _ hd, getA, updA _ _ _ hd, spec_ok]
        refine ⟨_, rfl, fun j hj => ?_⟩
        rw [set8 _ _ hd]; split_ifs with s
        · rw [s]; rfl
        · exact g j (by omega)
      · intro it it' q e g
        simp only [check.Claim.error_loop.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, planes_congr τ fun d hd => by rw [g d hd]⟩
    step with l as ⟨r, hr⟩
    step with vector_first_spec τ h.1 hn as ⟨e0, h0⟩
    step with ext_plus_spec τ as ⟨e1, h1⟩
    step with times_spec τ as ⟨e2, h2⟩
    step with times_spec τ as ⟨e3, h3⟩
    step with ext_plus_spec τ as ⟨e4, h4⟩
    refine spec_mono (ext_plus_spec τ _ _) fun z hz => ?_
    rw [hz, h4, h3, h2, h1, h0, hr, hu 0 (by norm_num), h.2.2, Triple.delta]
    simp

end Refine.Pingo.Eng
