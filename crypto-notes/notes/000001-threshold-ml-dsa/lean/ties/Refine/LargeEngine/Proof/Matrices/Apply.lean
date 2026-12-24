import Refine.LargeEngine.Proof.Matrices.Pair
/-! The product of a matrix with planes. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Apply
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]
include L
variable {m : base.Matrix} {M : Mat} (hm : IsMat ρ m M)
include hm

/-- All rows of one block. -/
theorem block_spec (w size first len half : Usize) (block : alloc.vec.Vec (UScalar ty)) {X U : ℕ → ℕ → ZMod (LargeEngine.size ρ)}
    (hs : size.val = blockOf ρ) (hw : w.val < 2 ^ 44) (hl : len.val ≤ size.val) (hf : first.val + len.val ≤ w.val)
    (hb : block.val.length = M.cols * blockOf ρ) (rb : Reduced ρ block.val)
    (hX : ∀ c < M.cols, ∀ i < per ρ * len.val, see ρ block.val (c * (per ρ * blockOf ρ) + i) = X c (per ρ * first.val + i))
    (hh : half.val = (M.rows + 1) / 2) (v pair : alloc.vec.Vec (UScalar ty))
    (hv : Mid ρ M.rows w.val (fun r j => U r j + ∑ c ∈ range M.cols, M.val r c * X c j) U (fun _ j => j < per ρ * first.val) v.val)
    (hp : pair.val.length = 2 * blockOf ρ) (rp : Reduced ρ pair.val) :
    base.Matrix.apply_loop0_loop0 B ⟨0#usize, half⟩ m.rows m.cols m.at m.high v w size block pair first len ⦃ v' pair' =>
      Mid ρ M.rows w.val (fun r j => U r j + ∑ c ∈ range M.cols, M.val r c * X c j) U (fun _ j => j < per ρ * (first.val + len.val)) v'.val ∧
      pair'.val.length = 2 * blockOf ρ ∧ Reduced ρ pair'.val ⦄ := by
  refine index_loop _ (fun k (s : alloc.vec.Vec (UScalar ty) × alloc.vec.Vec (UScalar ty)) =>
    Mid ρ M.rows w.val (fun r j => U r j + ∑ c ∈ range M.cols, M.val r c * X c j) U
      (fun r j => j < per ρ * first.val ∨ r < 2 * k ∧ j < per ρ * (first.val + len.val)) s.1.val ∧
      s.2.val.length = 2 * blockOf ρ ∧ Reduced ρ s.2.val) _ _ _ _ (Nat.zero_le _) ⟨hv.congr fun _ _ _ _ => by simp, hp, rp⟩
    (fun h it it' s hi e hs' => ?_) fun it it' s e hs' => ?_
  · exact spec_mono (turn_spec B hm w size first len block hs hw hl hf hb rb hX h (by omega) it it' e s.1 s.2 hs'.1 hs'.2.1 hs'.2.2)
      fun _ ⟨v', p', e', k⟩ => ⟨(v', p'), e', k⟩
  · simp only [base.Matrix.apply_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, hs'.1.congr fun r u j _ => ?_, hs'.2⟩
    rw [Nat.mul_add]; omega

theorem apply_spec (x y : Planes Self (UScalar ty)) (g h : Grid) (hx : Holds ρ x g) (hy : Holds ρ y h) (hg : g.planes = M.cols)
    (hp : h.planes = M.rows) (hc : h.count = g.count) : base.Matrix.apply B m x y ⦃ r => Holds ρ r (M.apply g h) ⦄ := by
  have W := Calls.wide
  have caps := hm.caps
  have := block_le ρ
  have := block_pos ρ
  have mr := hm.rows
  have mc := hm.cols
  have small := (wordsFor_le ρ g.count).trans_lt hx.caps.2
  have a1 : x.planes = m.cols := UScalar.eq_of_val_eq (by rw [hx.planes, hg, mc])
  have a2 : y.planes = m.rows := UScalar.eq_of_val_eq (by rw [hy.planes, hp, mr])
  have a3 : x.count = y.count := UScalar.eq_of_val_eq (by rw [hx.count, hy.count, hc])
  unfold base.Matrix.apply
  step with massert_spec _ a1
  step with massert_spec _ a2
  step with massert_spec _ a3
  step with Planes.words_spec B x as ⟨w, hw⟩
  rw [hx.count] at hw
  step as ⟨size, hs⟩
  step as ⟨z, hz⟩
  have : m.cols.val * size.val ≤ 2 ^ 16 * 32 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i, hi⟩
  step as ⟨block, hb⟩
  step as ⟨z', hz'⟩
  step as ⟨i1, h1⟩
  step as ⟨pair, hq⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val = if M.cols = 0 then 0 else (w.val + size.val - 1) / size.val) ?_ fun n hn => ?_
  · split
    · rw [spec_ok, if_pos (by scalar_tac)]; rfl
    · rw [if_neg (by scalar_tac)]; step*
  have lx : x.data.val.length = M.cols * w.val := by rw [hx.length, hg, hw]
  generalize hX : (fun c j => see ρ x.data.val (c * (per ρ * w.val) + j)) = X
  generalize hU : (fun r j => see ρ y.data.val (r * (per ρ * w.val) + j)) = U
  have key : base.Matrix.apply_loop0 B ⟨0#usize, n⟩ m.rows m.cols m.at m.high x.data y.data w size block pair ⦃ v _ _ =>
      Mid ρ M.rows w.val (fun r j => U r j + ∑ c ∈ range M.cols, M.val r c * X c j) U (fun _ j => j < per ρ * (size.val * n.val)) v.val ⦄ := by
    refine index_loop _ (fun k (s : alloc.vec.Vec (UScalar ty) × alloc.vec.Vec (UScalar ty) × alloc.vec.Vec (UScalar ty)) =>
      Mid ρ M.rows w.val (fun r j => U r j + ∑ c ∈ range M.cols, M.val r c * X c j) U (fun _ j => j < per ρ * (size.val * k)) s.1.val ∧
      (s.2.1.val.length = M.cols * blockOf ρ ∧ Reduced ρ s.2.1.val) ∧ s.2.2.val.length = 2 * blockOf ρ ∧ Reduced ρ s.2.2.val) _ _ _ _
      (Nat.zero_le _) ⟨⟨by rw [hy.length, hp, hc, hw], hy.reduced, fun _ _ _ _ d => absurd d (Nat.not_lt_zero _), fun _ _ _ _ _ => by rw [← hU]⟩,
        ⟨by rw [hb, List.length_replicate, hi, mc, hs], hb ▸ reduced_zeros hz _⟩, by rw [hq, List.length_replicate, h1, hs],
        hq ▸ reduced_zeros hz' _⟩ (fun b it it' s hi e hs' => ?_) fun it it' s e hs' => ?_
    · obtain ⟨v, block, pair⟩ := s
      obtain ⟨hv, ⟨lb, rb⟩, lp, rp⟩ := hs'
      have c0 : M.cols ≠ 0 := fun z => by rw [if_pos z] at hn; omega
      rw [if_neg c0] at hn
      have inside : size.val * b.val < w.val := by
        have := (Nat.le_div_iff_mul_le (by omega)).1 (show b.val + 1 ≤ _ from hn ▸ hi)
        rw [Nat.add_mul, Nat.mul_comm] at this; omega
      have : w.val ≤ M.cols * w.val := Nat.le_mul_of_pos_left _ (by omega)
      simp only [base.Matrix.apply_loop0.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
      step as ⟨first, hf⟩
      step as ⟨j1, e1⟩
      step as ⟨j2, e2⟩
      step with min_spec size j2 as ⟨len, hl⟩
      step as ⟨s1, e3, l3⟩
      step with cut_spec (ρ := ρ) _ block.slice s1 size w len M.cols (by omega) (by omega) (hs ▸ lb) rb (e3 ▸ hx.reduced.drop _) (fun c k => by
        have := succ_mul_le (n := w.val) k
        rw [e3, List.length_drop]; omega) as ⟨s2, l2, r2, e4⟩
      step as ⟨half, hh⟩
      step with block_spec B hm w size first len half ⟨s2⟩ (X := X) (U := U) hs (by omega) (by omega) (by omega) (hs ▸ l2) r2 (fun c k i u => by
        rw [← hs, ← hX]
        exact (e4 c k i u).trans (by rw [e3, see_drop]; congr 1; ring)) (by omega) v pair (hf ▸ hv) lp rp as ⟨v', pair', k1, k2, k3⟩
      refine ⟨_, rfl, k1.congr fun r _ j u => ?_, hs ▸ l2, r2, k2, k3⟩
      rcases Nat.le_total size.val j2.val with c | c
      · rw [hf, hl, min_eq_left c, Nat.mul_succ]
      · have : per ρ * w.val ≤ per ρ * (size.val * (b.val + 1)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_succ]; omega)
        rw [show first.val + len.val = w.val by omega]; omega
    · obtain ⟨v, block, pair⟩ := s
      simp only [base.Matrix.apply_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hs'.1⟩
  step with key as ⟨v, b', p', hv⟩
  step
  step
  have all : ∀ r < M.rows, ∀ j < per ρ * w.val, see ρ v.val (r * (per ρ * w.val) + j) = U r j + ∑ c ∈ range M.cols, M.val r c * X c j :=
    fun r u j k => by
      by_cases c0 : M.cols = 0
      · rw [hv.old r u j k (by simp [hn, c0])]; simp [c0]
      · refine hv.new r u j k (k.trans_le (Nat.mul_le_mul_left _ ?_))
        have := Nat.div_add_mod (w.val + size.val - 1) size.val
        have := Nat.mod_lt (w.val + size.val - 1) (show 0 < size.val by omega)
        rw [hn, if_neg c0]; omega
  refine holds_of_see hy.planes hy.count hy.caps (by rw [hv.length, apply_planes, apply_count, hp, hc, hw]) hv.reduced fun r u j k => ?_
  rw [apply_planes] at u
  rw [apply_count, hc, ← hw] at k ⊢
  have ey := hy.see u (by rwa [hc, ← hw])
  rw [hc, ← hw] at ey
  rw [all r (hp ▸ u) j k, ← hU, ← hX]
  simp only [ey]
  rw [sum_congr rfl fun c z => by rw [hw, hx.see (hg ▸ mem_range.1 z) (hw ▸ k)]]
  split <;> simp
theorem times_spec (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g) (hg : g.planes = M.cols) :
    base.Matrix.times B m x ⦃ r => Holds ρ r (M.times g) ⦄ := by
  unfold base.Matrix.times
  step with Planes.new_spec B m.rows x.count (hm.rows ▸ hm.caps.1) (hx.count ▸ hx.caps.2) as ⟨y, hy⟩
  exact spec_mono (apply_spec B hm x y g _ hx hy hg hm.rows hx.count) fun r h =>
    h.congr_int hm.rows.symm hx.count.symm fun _ _ _ _ => by simp

end Refine.LargeEngine.Proof.Apply
