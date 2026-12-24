import Refine.MoulinMajorityFull.Proof.CheckCalls
open _root_.Rust MoulinMajority MoulinMajority.ResharingField
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full moulin_majority_full.engine Finset
open Common (Bytes)
open MoulinMajority.Byte Moulin.Proof
open Moulin.Engine (nth)

theorem fit_sum_any {F W : Type} {I : field.Scalar F} {E : field.Element W F} {m : ℕ} [Fact m.Prime] (L : Laws I m) {K : Type} [_root_.Field K]
    [Algebra (ZMod m) K] {d : ℕ} (A : ElemLaws L E K d) (hd : 0 < d) (hd' : d ≤ 32)
    (enc : (ℕ → ZMod m) → Bytes)
    (hw : ∀ (s : Slice F) f, Tab (fun x v => L.good x ∧ L.val x = v) s.val d f →
      wire.write_values I s ⦃ w => bytes w.val = enc f ⦄)
    {r : W} (hr : A.good r) {a b : Slice F} {n k : ℕ} {f : ℕ → ZMod m}
    (ha : Tab (fun x v => L.good x ∧ L.val x = v) a.val n f)
    (hb : Tab (fun x v => L.good x ∧ L.val x = v) b.val (k + d) fun i => f (n + i)) :
    check.fit_sum I E r a b ⦃ w => bytes w.val = enc (nth (A.coords
      (A.coords.symm (fun c => f (n + k + c)) + ∑ i ∈ range (n + k), f i • A.val r ^ (i + 1)))) ⦄ := by
  have := hb.1
  unfold check.fit_sum
  have hdeg := A.degree
  step with hdeg as ⟨D, hD⟩
  step as ⟨i, hi⟩; step as ⟨l, bl, _, _, e1, e2⟩
  have hi : i.val = k := by scalar_tac
  have h1 := hb.take (Nat.le_add_right k d); have h2 := hb.drop k
  rw [← hi, ← e1, hi] at h1; rw [← hi, ← e2, hi] at h2
  have l2 := h2.1
  step with A.read bl 0#usize (by simp; omega) (tab_map h2).1 as ⟨x, gx, hx⟩
  step with weigh_spec L A hd hd' r a l hr (tab_map ha).1 (tab_map h1).1 as ⟨y, gy, hy⟩
  step with A.add x y gx gy as ⟨z, gz, hz⟩
  step with A.values z gz as ⟨s, ls, hs⟩
  have ex : A.val x = A.coords.symm fun c => f (n + k + c) := by
    rw [LinearEquiv.eq_symm_apply]; funext c
    rw [hx c]; simpa [Nat.add_assoc] using (h2.2 c (by have := c.isLt; omega)).2
  rw [(tab_map (ha.append h1)).2, weighed_range] at hy
  step with hw s (nth (A.coords (A.val z))) ⟨ls, fun i hi => by
    have := hs ⟨i, ls ▸ hi⟩
    exact ⟨this.1, by rw [nth, dif_pos (ls ▸ hi)]; exact this.2⟩⟩ as ⟨w, hw⟩
  step as ⟨u, hu⟩
  rw [hu, hw, hz, ex, hy]
theorem read_any {F W : Type} {I : field.Scalar F} {E : field.Element W F} {m : ℕ} {L : Laws I m} {K : Type} [_root_.Field K]
    [Algebra (ZMod m) K] {d : ℕ} (A : ElemLaws L E K d) {l : Slice F} {n : ℕ} {f : ℕ → ZMod m}
    (hl : Tab (fun x v => L.good x ∧ L.val x = v) l.val n f) (hn : d ≤ n) :
    E.read l 0#usize ⦃ x => A.good x ∧ A.val x = A.coords.symm fun c => f c ⦄ := by
  have := hl.1
  refine spec_mono (A.read l 0#usize (by simp; omega) (tab_map hl).1) fun x ⟨h, e⟩ => ⟨h, ?_⟩
  rw [LinearEquiv.eq_symm_apply]; funext c
  rw [e c]; simpa using (hl.2 c (by have := c.isLt; omega)).2
theorem fit_sum_lp {W : Type} {E : field.Element W field.Fp} (A : ElemLaws fpLaws E KP 16) (hA : A.coords = valsP)
    {r : W} {ρ : KP × ResharingField.Kq} (hr : A.good r ∧ A.val r = ρ.1) {a b : Slice field.Fp} {n m m' : ℕ} {v : Vals}
    (ha : Tab IsP a.val n fun k => (v k).1) (hb : Tab IsP b.val (m + 16) fun k => (v (n + k)).1) :
    check.fit_sum field.Fp.Insts.Moulin_majority_fullFieldScalar E r a b ⦃ w =>
      bytes w.val = MoulinMajority.pack [(false, 16)] (ResharingField.fitSum (n + m, m') ρ v) ⦄ := by
  refine spec_mono (fit_sum_any fpLaws A (by decide) (by decide)
    (fun f => MoulinMajority.pack [(false, 16)] (ofP f)) (fun s f h => write_p h (by norm_num)) hr.1 ha hb) fun w hw => ?_
  rw [hw, ← pack_p 16 (ResharingField.fitSum _ _ _), hA, hr.2]
  rfl
theorem fit_sum_lq {W : Type} {E : field.Element W field.Fq} (A : ElemLaws fqLaws E ResharingField.Kq 32) (hA : A.coords = valsq)
    {r : W} {ρ : KP × ResharingField.Kq} (hr : A.good r ∧ A.val r = ρ.2) {a b : Slice field.Fq} {n m m' : ℕ} {v : Vals}
    (ha : Tab IsQ a.val n fun k => (v k).2) (hb : Tab IsQ b.val (m + 32) fun k => (v (n + k)).2) :
    check.fit_sum field.Fq.Insts.Moulin_majority_fullFieldScalar E r a b ⦃ w =>
      bytes w.val = MoulinMajority.pack [(true, 32)] (ResharingField.fitSum (m', n + m) ρ v) ⦄ := by
  refine spec_mono (fit_sum_any fqLaws A (by decide) (by decide)
    (fun f => MoulinMajority.pack [(true, 32)] (ofQ f)) (fun s f h => write_q h (by norm_num)) hr.1 ha hb) fun w hw => ?_
  rw [hw, ← pack_q 32 (ResharingField.fitSum _ _ _), hA, hr.2]
  rfl
end Refine.MoulinMajorityFull.Check
