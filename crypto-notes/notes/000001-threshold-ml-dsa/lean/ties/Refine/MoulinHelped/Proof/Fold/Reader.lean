import Refine.MoulinHelped.Proof.Fold.Base
open Moulin MoulinMajority.Check
/-! # Readers of a claim -/
noncomputable section
namespace Refine.Helped.Fold
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Refine.Helped.Check Refine.Helped.Eng
variable {c : relations.Claim} {w r σ : Kp} {M : MClaim}

abbrev Matrix8 := Array (Array field.Fp 8#usize) 8#usize
/-- The matrix of the product with r. -/
abbrev StepIs (m : Matrix8) (r : Kp) : Prop := Ext.MatrixIs fpLaws (7 : Fp) m r
theorem take_mono (ps : List ℕ) {i j : ℕ} (h : i ≤ j) : (ps.take i).sum ≤ (ps.take j).sum :=
  (List.take_sublist_take_left h).sum_le_sum fun _ _ => Nat.zero_le _
theorem take_step (ps : List U8) {i : ℕ} (h : i < ps.length) :
    ((ps.map (·.val)).take (i + 1)).sum = ((ps.map (·.val)).take i).sum + ps[i].val := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.sum_append]; simp
theorem relOf_eq {ps : List ℕ} {p j : ℕ} (hj : j < ps.length) (h1 : (ps.take j).sum ≤ p) (h2 : p < (ps.take (j + 1)).sum) :
    relOf ps p = j := by
  rw [relOf, List.filter_congr (q := fun i => decide (i < j)) fun i _ => decide_eq_decide.2
    ⟨fun h => by by_contra c; have := take_mono ps (show j + 1 ≤ i + 1 by omega); omega,
      fun h => (take_mono ps (show i + 1 ≤ j from h)).trans h1⟩]
  obtain ⟨d, hd⟩ : ∃ d, ps.length = j + d := ⟨ps.length - j, by omega⟩
  rw [hd, List.range_add, List.filter_append, List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp)]
  simp
/-- The counts of products in the first n relations. -/
def upTo (c : relations.Claim) (n : ℕ) : ℕ := ((c.products.val.map (·.val)).take n).sum
/-- The right entry at place p. -/
def yOf (c : relations.Claim) (p : ℕ) : Fp := (c.y.val.map fpOf).getD p 0
theorem y_eq (hc : ClaimIs c w r M) (p : ℕ) : M.y p = algebraMap Fp Kp (yOf c p) := by
  by_cases h : p < c.y.val.length
  · rw [hc.y p h, yOf, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
  · rw [(hc.past p (by omega)).2, yOf, List.getD_eq_default _ _ (by simpa using h), map_zero]
/-- The reader stands at place p with the scale σ. Among the factors it knows its relation, the products left in it, and the
weight. -/
def ReaderIs (c : relations.Claim) (w r σ : Kp) (a : relations.Reader) (p : ℕ) : Prop := a.place.val = p ∧ KIs a.scale σ ∧
  (p < c.x.val.length → 0 < a.relation.val ∧ a.relation.val ≤ c.products.val.length ∧ upTo c (a.relation.val - 1) ≤ p ∧
    upTo c a.relation.val = p + a.left.val ∧ KIs a.weight (σ * w * r ^ (a.relation.val - 1)))
theorem upTo_all (hc : ClaimIs c w r M) {n : ℕ} (h : c.products.val.length ≤ n) : upTo c n = c.x.val.length := by
  rw [upTo, List.take_of_length_le (by simpa using h), hc.products]
theorem upTo_le (hc : ClaimIs c w r M) (n : ℕ) : upTo c n ≤ c.x.val.length :=
  (take_mono _ (Nat.le_max_left n c.products.val.length)).trans (upTo_all hc (Nat.le_max_right ..)).le

theorem read_spec (hc : ClaimIs c w r M) {a : relations.Reader} {p : ℕ} (ha : ReaderIs c w r σ a p) (hp : p < 2 ^ 31)
    {mat : Matrix8} (hs : StepIs mat r) :
    relations.Claim.read c a mat ⦃ o => ReaderIs c w r σ o.2 (p + 1) ∧ IsP o.1.2.2 (yOf c p) ∧
      ∃ s u, KIs o.1.1 s ∧ IsP o.1.2.1 u ∧ u • s = σ * M.x p ⦄ := by
  obtain ⟨rfl, h2, h3⟩ := ha
  have le := hc.le
  have y_at (h : a.place.val < c.y.val.length) : IsP c.y.val[a.place.val] (yOf c a.place.val) :=
    ⟨hc.ys _ (List.getElem_mem _), by simp [yOf, List.getD_eq_getElem?_getD, h]⟩
  unfold relations.Claim.read
  simp only [Moulin.secret_deref, bind_tc_ok]
  step as ⟨i, ei⟩
  split
  · next past =>
    have past : c.y.val.length ≤ a.place.val := by scalar_tac
    step as ⟨z, hz⟩
    exact ⟨⟨ei, h2, fun h => by omega⟩, by rw [yOf, List.getD_eq_default _ _ (by simpa using past)]; exact isP_zero,
      0, 0, hz, isP_zero, by rw [(hc.past _ past).1]; simp⟩
  next inside =>
  have inside : a.place.val < c.y.val.length := by scalar_tac
  split
  · next late =>
    have late : c.x.val.length ≤ a.place.val := by scalar_tac
    have := hc.tail
    step as ⟨k, ek⟩
    have ek : k.val = a.place.val - c.x.val.length := by scalar_tac
    step as ⟨t, et⟩
    have ht := hc.tailIs k.val (by omega)
    rw [← et, show c.x.val.length + k.val = a.place.val by omega] at ht
    step with k_mul h2 ht as ⟨e, he⟩
    step as ⟨f, ef⟩
    exact ⟨⟨ei, h2, fun h => by omega⟩, ef ▸ y_at inside, _, 1, he, isP_one, one_smul ..⟩
  next early =>
  have early : a.place.val < c.x.val.length := by scalar_tac
  obtain ⟨r0, r1, r2, r3, r4⟩ := h3 early
  refine spec_bind (Pₘ := fun o => 0 < o.1.val ∧ o.1.val ≤ c.products.val.length ∧ upTo c (o.1.val - 1) ≤ a.place.val ∧
    upTo c o.1.val = a.place.val + o.2.1.val ∧ 0 < o.2.1.val ∧ KIs o.2.2 (σ * w * r ^ (o.1.val - 1))) ?_ ?_
  · unfold relations.Claim.read_loop
    refine loop.spec_decr_nat (fun x => c.products.val.length - x.1.val) (fun x => 0 < x.1.val ∧ x.1.val ≤ c.products.val.length ∧
      upTo c (x.1.val - 1) ≤ a.place.val ∧ upTo c x.1.val = a.place.val + x.2.1.val ∧ KIs x.2.2 (σ * w * r ^ (x.1.val - 1))) _ _ _ ?_
      ⟨r0, r1, r2, r3, r4⟩
    rintro ⟨n, left, e⟩ ⟨r0, r1, r2, r3, r4⟩
    dsimp only at r0 r1 r2 r3 r4
    unfold relations.Claim.read_loop.body
    dsimp only
    split
    · next z =>
      have z : left.val = 0 := by scalar_tac
      have lt : n.val < c.products.val.length := by
        by_contra h; have := upTo_all hc (not_lt.1 h); omega
      have := c.products.property
      step as ⟨b, eb⟩
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (Ext.under_spec fpLaws 7 (by decide) r4 hs) fun e' he => ?_
      step as ⟨n', en⟩
      have cast : (UScalar.cast .Usize b).val = b.val := by scalar_tac
      refine ⟨by omega, by omega, by rw [en, Nat.add_sub_cancel]; omega, ?_, ?_, by omega⟩
      · rw [en, cast, upTo, take_step _ lt, ← eb]; exact congrArg (· + _) (r3.trans (by omega))
      · rw [en, Nat.add_sub_cancel, show σ * w * r ^ n.val = r * (σ * w * r ^ (n.val - 1)) by
          rw [mul_left_comm r, ← pow_succ', Nat.sub_add_cancel r0]]
        exact he
    · next z => exact (spec_ok _).2 ⟨r0, r1, r2, r3, Nat.pos_of_ne_zero fun h => z (UScalar.eq_of_val_eq h), r4⟩
  rintro ⟨n, left, e⟩ ⟨r0, r1, r2, r3, r5, r4⟩
  dsimp only at r0 r1 r2 r3 r4 r5
  step as ⟨l, el⟩
  step as ⟨f, ef⟩
  step as ⟨g, eg⟩
  refine ⟨⟨ei, h2, fun _ => ⟨r0, r1, by dsimp only; omega, by dsimp only; omega, r4⟩⟩, eg ▸ y_at inside, _, fpOf f, r4, ⟨ef ▸ hc.xs _ (List.getElem_mem _), rfl⟩, ?_⟩
  rw [hc.x _ early, relOf_eq (j := n.val - 1) (by simp; omega) r2 (by rw [show n.val - 1 + 1 = n.val by omega]; exact lt_of_lt_of_eq (by omega) r3.symm),
    ← ef, mul_smul_comm, mul_assoc]

theorem readers_from (hc : ClaimIs c w r M) (start stride : Usize) {scales : Slice K} {n : ℕ} {f : ℕ → Kp} (hs : Tab KIs scales.val n f)
    (h : start.val + stride.val * n < 2 ^ 31) : relations.Claim.readers c start stride scales ⦃ v =>
      Tab (fun a j => ReaderIs c w r (f j) a (start.val + j * stride.val)) v.val n id ⦄ := by
  have hl := hs.len
  have size := hc.size; have le := hc.le
  unfold relations.Claim.readers relations.Claim.readers_loop0
  refine span_loop _ (fun k (s : relations.Claim × alloc.vec.Vec relations.Reader × Usize × Usize) => s.1 = c ∧
    Tab (fun a j => ReaderIs c w r (f j) a (start.val + j * stride.val)) s.2.1.val k id ∧ s.2.2.1.val ≤ c.products.val.length ∧
    upTo c s.2.2.1.val = s.2.2.2.val ∧ upTo c (s.2.2.1.val - 1) ≤ start.val + k * stride.val) _ _ _ _ (by simp)
    ⟨rfl, Tab.nil _, Nat.zero_le _, rfl, Nat.zero_le _⟩ ?_ ?_
  · rintro j it it' ⟨c', out, rel, e⟩ - hj nx ⟨ec, h1, h2, h3, h4⟩
    obtain rfl : c = c' := ec.symm
    dsimp only at h1 h2 h3 h4
    have hj : j.val < n := by scalar_tac
    have := h1.len
    have small : start.val + stride.val * j.val < 2 ^ 31 := (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj.le) _).trans_lt h
    simp only [relations.Claim.readers_loop0.body, nx, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨p, ep⟩
    have ep : p.val = start.val + j.val * stride.val := by rw [ep, ei, mul_comm]
    refine spec_bind (Pₘ := fun o => o.1 = c ∧ o.2.1.val ≤ c.products.val.length ∧ upTo c o.2.1.val = o.2.2.val ∧
      upTo c (o.2.1.val - 1) ≤ p.val ∧ (p.val < o.2.2.val ∨ o.2.2.val = c.x.val.length)) ?_ ?_
    · unfold relations.Claim.readers_loop0_loop0
      refine loop.spec_decr_nat (fun x => c.products.val.length - x.1.val) (fun x => x.1.val ≤ c.products.val.length ∧
        upTo c x.1.val = x.2.val ∧ upTo c (x.1.val - 1) ≤ p.val) _ _ _ ?_ ⟨h2, h3, ep ▸ h4⟩
      rintro ⟨m, d⟩ ⟨a1, a2, a3⟩
      dsimp only at a1 a2 a3
      unfold relations.Claim.readers_loop0_loop0.body
      dsimp only
      split
      · next b =>
        have b : d.val ≤ p.val := b
        split
        · next lt =>
          have lt : m.val < c.products.val.length := by scalar_tac
          have := c.products.property
          step as ⟨x, ex⟩
          simp only [Std.lift, bind_tc_ok]
          have cast : (UScalar.cast .Usize x).val = x.val := by scalar_tac
          have nxt : upTo c (m.val + 1) = d.val + x.val := by rw [upTo, take_step _ lt, ← ex]; exact congrArg (· + _) a2
          have := upTo_le hc (m.val + 1)
          step as ⟨d', ed⟩
          step as ⟨m', em⟩
          exact ⟨by omega, by rw [em, nxt, ed, cast], by rw [em, Nat.add_sub_cancel]; omega, by omega⟩
        · next ge => exact (spec_ok _).2 ⟨rfl, a1, a2, a3, .inr (a2 ▸ upTo_all hc (by scalar_tac))⟩
      · next b => exact (spec_ok _).2 ⟨rfl, a1, a2, a3, .inl (by scalar_tac)⟩
    rintro ⟨c', m, d⟩ ⟨ec, a1, a2, a3, a4⟩
    obtain rfl : c = c' := ec.symm
    dsimp only at a1 a2 a3 a4
    step with tab_slice scales j hs as ⟨s, hsj⟩
    have nxt : upTo c (m.val - 1) ≤ start.val + (j.val + 1) * stride.val := by rw [Nat.succ_mul]; omega
    split
    · next b =>
      have b : p.val < d.val := b
      have m0 : 0 < m.val := Nat.pos_of_ne_zero fun z => by rw [z] at a2; simp [upTo] at a2; omega
      simp only [bind_assoc, Std.lift, bind_tc_ok]
      step with k_mul hsj hc.first as ⟨e1, h1'⟩
      have cast : (UScalar.cast .U64 m).val = m.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (m.hBounds.trans_le (by
          rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]))
      step as ⟨k, ek⟩
      refine spec_bind (Ext.pow_spec fpLaws 7 names (by decide) hc.ratio k) fun e2 h2' => ?_
      step with k_mul h1' h2' as ⟨e3, h3'⟩
      rw [if_pos (by simp)]
      step as ⟨l, el⟩
      step as ⟨out', eo⟩
      exact ⟨_, rfl, rfl, eo ▸ h1.push ⟨ep, hsj, fun _ => ⟨m0, a1, ep ▸ a3, by dsimp only [id]; omega, by
        rw [ek, cast] at h3'; exact h3'⟩⟩, a1, a2, nxt⟩
    · next b =>
      have b : ¬ p.val < d.val := b
      simp only [bind_assoc, bind_tc_ok]
      step as ⟨z, _⟩
      rw [if_neg (by simp)]
      step as ⟨out', eo⟩
      exact ⟨_, rfl, rfl, eo ▸ h1.push ⟨ep, hsj, fun h => by dsimp only [id] at h; omega⟩, a1, a2, nxt⟩
  · rintro it it' ⟨_, out, rel, e⟩ nx ⟨-, h1, -⟩
    simp only [relations.Claim.readers_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, by simpa [hl] using h1⟩
theorem readers_spec (hc : ClaimIs c w r M) (stride : Usize) {scales : Slice K} {n : ℕ} {f : ℕ → Kp} (hs : Tab KIs scales.val n f)
    (h : stride.val * n < 2 ^ 31) : relations.Claim.readers c 0#usize stride scales ⦃ v =>
      Tab (fun a j => ReaderIs c w r (f j) a (j * stride.val)) v.val n id ⦄ :=
  spec_mono (readers_from hc 0#usize stride hs (by simpa using h)) fun _ e => by simpa using e
theorem step_spec (hc : ClaimIs c w r M) : relations.Claim.step c ⦃ m => StepIs m r ⦄ :=
  Ext.matrix_spec fpLaws 7 names (by decide) hc.ratio
end Refine.Helped.Fold
