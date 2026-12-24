import Refine.Pingo.Statement.Relation
import Refine.Pingo.Proof.Fold
import Refine.Pingo.Proof.Names.Commit
import Refine.GlazeProof.Proof.Runs
/-! # The loops of the claim -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Finset
namespace Cl
abbrev V := alloc.vec.Vec Fe

theorem push_is {v : V} {l y w} (h : Holds v.val l) (hl : l.length < 2 ^ 31) (hy : Is y w) :
    alloc.vec.Vec.push v y ⦃ r => Holds r.val (l ++ [w]) ⦄ := by
  have := h.length
  have := @usize_big
  step as ⟨r, hr⟩
  exact hr ▸ h.snoc hy
theorem neg_is {a x} (ha : Is a x) : Fe.Insts.CoreOpsArithNegFe.neg a ⦃ r => Is r (-x) ⦄ := ha.2 ▸ neg_spec a ha.1
theorem small_is (x : U64) (n : ℕ) (h : x.val = n) : Fe.small x ⦃ r => Is r n ⦄ := h ▸ small_spec x
theorem signed_is (x : I128) (n : ℤ) (h : x.val = n) : Fe.signed x ⦃ r => Is r n ⦄ := h ▸ signed_spec x
theorem wipe_vec (v : V) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize Fe.Insts.ZeroizeZeroize v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns Fe.Insts.ZeroizeZeroize.zeroize wipe_spec v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
theorem wipe_array {N : Usize} (v : Std.Array Fe N) : Array.Insts.ZeroizeZeroize.zeroize Fe.Insts.ZeroizeZeroize v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.array_zeroize_returns Fe.Insts.ZeroizeZeroize wipe_spec v
  simp [hm]
theorem grow (A : List F) (f : ℕ → F) (k : ℕ) : A ++ (List.range k).map f ++ [f k] = A ++ (List.range (k + 1)).map f := by
  simp [List.range_succ]
theorem grow' (A : List F) (f : ℕ → F) (a k : ℕ) (h : a ≤ k) :
    A ++ (List.range' a (k - a)).map f ++ [f k] = A ++ (List.range' a (k + 1 - a)).map f := by
  rw [show k + 1 - a = k - a + 1 by omega, List.range'_1_concat, show a + (k - a) = k by omega]; simp

theorem up_loop {σ β : Type} (body : core.ops.range.Range I32 × σ → Result (ControlFlow (core.ops.range.Range I32 × σ) β))
    (I : ℕ → σ → Prop) (post : β → Prop) (n : I32) (m : ℕ) (hm : n.val = m) (s : σ) (h0 : I 0 s)
    (hs : ∀ k i it it' s, k < m → core.iter.range.IteratorRange.next core.iter.range.StepI32 it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next core.iter.range.StepI32 it = ok (none, it') → I m s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨0#i32, n⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => (n.val - x.1.start.val).toNat)
    (fun x => x.1.end = n ∧ ∃ k : ℕ, x.1.start.val = (k : ℤ) ∧ k ≤ m ∧ I k x.2) _ _ _ ?_ ⟨rfl, 0, rfl, by omega, h0⟩
  rintro ⟨it, s⟩ ⟨h1, k, h2, h3, h4⟩
  dsimp only at h1 h2 h4
  by_cases c : it.start.val < it.end.val
  · obtain ⟨t, ht, e⟩ := Nm.next_i32 it c
    refine spec_mono (hs k _ _ _ s (by rw [h1] at c; omega) e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    rw [h1] at c
    exact ⟨⟨h1, k + 1, by simp [ht, h2], by omega, h⟩, by dsimp only; omega⟩
  · obtain rfl : k = m := by rw [h1] at c; omega
    refine spec_mono (hd _ _ s (Nm.end_i32 it c) h4) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem loop0 {kappa : Slice Fe} {κ} (hk : Upto kappa.val 128 κ) {full : V} (hl : full.val.length = 256)
    (hf : Upto full.val 256 fun m => if m < 1 then κ m else 0) : relation.claim_loop0 ⟨1#usize, params.KAPPA⟩ kappa full ⦃ r =>
      r.val.length = 256 ∧ Upto r.val 256 fun m => if m < 128 then κ m else if 128 < m then -κ (256 - m) else 0 ⦄ := by
  unfold relation.claim_loop0
  have n : params.KAPPA.val = 128 := by simp [params.KAPPA]
  refine index_loop _ (fun k (x : V) => 1 ≤ k ∧ x.val.length = 256 ∧
    Upto x.val 256 fun m => if m < k then κ m else if 256 - k < m then -κ (256 - m) else 0) _ _ _ _ (by simp [n])
    ⟨le_rfl, hl, hf.congr le_rfl fun i hi => by
      show _ = if i < 1 then _ else if 256 - 1 < i then _ else _
      split_ifs <;> first | rfl | omega⟩ ?_ ?_
  · intro i it it' x hi e ⟨h1, h2, h3⟩
    rw [n] at hi
    simp only [relation.claim_loop0.body, e, bind_tc_ok]
    step with hk.slice i hi as ⟨f, hf⟩
    step with h3.write i (by omega) as ⟨_, back, hb⟩
    step with hk.slice i hi as ⟨f1, hf1⟩
    step with neg_is hf1 as ⟨f2, hf2⟩
    step as ⟨j, hj⟩
    obtain ⟨b1, b2⟩ := hb f _ hf
    step with b2.write j (by omega) as ⟨_, back', hb'⟩
    obtain ⟨c1, c2⟩ := hb' f2 _ hf2
    refine ⟨_, rfl, by omega, by omega, c2.congr le_rfl fun m hm => ?_⟩
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega | (subst_vars; rfl) | (congr 2; omega)
  · intro it it' x e ⟨_, h2, h3⟩
    simp only [relation.claim_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, by simpa [n] using h3⟩

variable {b x : Slice Fe} {W X : ℕ → F} (hb : Upto b.val 37 W) (hx : Upto x.val 311 X) {xs ys : V} {A B : List F}
  (hA : Holds xs.val A) (hB : Holds ys.val B) (lA : A.length < 2 ^ 10) (lB : B.length < 2 ^ 10)
include hA hB lA lB

include hb hx in
theorem loop1 {t : V} {T} (ht : Upto t.val 257 T) {n ν} (hn : Is n ν) : relation.claim_loop1 ⟨0#usize, params.DIM⟩ b x t xs ys n ⦃ u v =>
    Holds u.val (A ++ (List.range 257).map X) ∧ Holds v.val (B ++ (List.range 257).map fun i => ν * X i + W 5 * T i) ⦄ := by
  unfold relation.claim_loop1
  have d : params.DIM.val = 257 := by simp [params.DIM]
  refine index_loop _ (fun k (s : V × V) => Holds s.1.val (A ++ (List.range k).map X) ∧
    Holds s.2.val (B ++ (List.range k).map fun i => ν * X i + W 5 * T i)) _ _ _ _ (by simp) (by simpa using ⟨hA, hB⟩) ?_ ?_
  · intro i it it' ⟨u, v⟩ hi e ⟨h1, h2⟩
    rw [d] at hi
    simp only [relation.claim_loop1.body, e, bind_tc_ok]
    step with hx.slice i (by omega) as ⟨f, hf⟩
    step with push_is h1 (by simp; omega) hf as ⟨u1, hu⟩
    step with hx.slice i (by omega) as ⟨f1, hf1⟩
    step with mul_is hn hf1 as ⟨f2, hf2⟩
    step with hb.slice relation.rule.PRODUCT (by simp [relation.rule.PRODUCT]) as ⟨f3, hf3⟩
    step with ht.read i hi as ⟨f4, hf4⟩
    step with mul_is hf3 hf4 as ⟨f5, hf5⟩
    step with add_is hf2 hf5 as ⟨f6, hf6⟩
    step with push_is h2 (by simp; omega) hf6 as ⟨v1, hv⟩
    simp only [relation.rule.PRODUCT] at hv
    exact ⟨_, rfl, grow .. ▸ hu, grow _ (fun i => ν * X i + W 5 * T i) _ ▸ hv⟩
  · intro it it' ⟨u, v⟩ e h
    simp only [relation.claim_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, d ▸ h⟩

theorem loop2 {kappa : Slice Fe} {κ} (hk : Upto kappa.val 128 κ) {t : V} {T} (ht : Upto t.val 128 T) {n ν} (hn : Is n ν) :
    relation.claim_loop2 ⟨0#usize, params.KAPPA⟩ kappa t xs ys n ⦃ u v => Holds u.val (A ++ (List.range 128).map κ) ∧
      Holds v.val (B ++ (List.range 128).map fun i => ν * ((if i = 0 then 1 else 2) * T i)) ⦄ := by
  unfold relation.claim_loop2
  have d : params.KAPPA.val = 128 := by simp [params.KAPPA]
  refine index_loop _ (fun k (s : V × V) => Holds s.1.val (A ++ (List.range k).map κ) ∧
    Holds s.2.val (B ++ (List.range k).map fun i => ν * ((if i = 0 then 1 else 2) * T i))) _ _ _ _ (by simp) (by simpa using ⟨hA, hB⟩) ?_ ?_
  · intro i it it' ⟨u, v⟩ hi e ⟨h1, h2⟩
    rw [d] at hi
    simp only [relation.claim_loop2.body, e, bind_tc_ok]
    step with hk.slice i hi as ⟨f, hf⟩
    step with push_is h1 (by simp; omega) hf as ⟨u1, hu⟩
    split
    · rename_i c
      step with ht.read i hi as ⟨f1, hf1⟩
      step with mul_is hn hf1 as ⟨f2, hf2⟩
      step with push_is h2 (by simp; omega) (hf2.congr (y := ν * ((if i.val = 0 then 1 else 2) * T i.val)) (by simp [c])) as ⟨v1, hv⟩
      exact ⟨_, rfl, grow .. ▸ hu, grow _ (fun i => ν * ((if i = 0 then 1 else 2) * T i)) _ ▸ hv⟩
    · rename_i c
      have c : i.val ≠ 0 := fun h => c (by scalar_tac)
      step with add_is hn hn as ⟨p, hp⟩
      step with ht.read i hi as ⟨f1, hf1⟩
      step with mul_is hp hf1 as ⟨f2, hf2⟩
      step with push_is h2 (by simp; omega) (hf2.congr (y := ν * ((if i.val = 0 then 1 else 2) * T i.val)) (by rw [if_neg c]; ring)) as ⟨v1, hv⟩
      exact ⟨_, rfl, grow .. ▸ hu, grow _ (fun i => ν * ((if i = 0 then 1 else 2) * T i)) _ ▸ hv⟩
  · intro it it' ⟨u, v⟩ e h
    simp only [relation.claim_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, d ▸ h⟩

/-- The places at which the five groups of roots begin. -/
def off (g : ℕ) : ℕ := [292, 295, 299, 302, 305, 308].getD g 308
include hx in
theorem loop3 (signs : Std.Array (I32 × Fe) 5#usize) (S : ℕ → F) (n p : Usize) (hn : n.val = 5) (hp : p.val = 292)
    (hs : ∀ g (h : g < 5), (signs.val[g]'(by simpa)).1.val = (off (g + 1) - off g : ℕ) ∧
      ∀ j, off g ≤ j → j < off (g + 1) → Is (signs.val[g]'(by simpa)).2 (S j)) :
    relation.claim_loop3 ⟨0#usize, n⟩ x xs ys signs p ⦃ u v q => q.val = 308 ∧ Holds u.val (A ++ (List.range' 292 16).map X) ∧
      Holds v.val (B ++ (List.range' 292 16).map fun j => S j * X j) ⦄ := by
  unfold relation.claim_loop3
  let I (k : ℕ) (s : V × V × Usize) := s.2.2.val = k ∧ Holds s.1.val (A ++ (List.range' 292 (k - 292)).map X) ∧
    Holds s.2.1.val (B ++ (List.range' 292 (k - 292)).map fun j => S j * X j)
  refine index_loop _ (fun g s => I (off g) s) _ _ _ _ (by simp) ⟨hp, by simpa [off] using hA, by simpa [off] using hB⟩ ?_ ?_
  · intro g it it' ⟨u, v, q⟩ hg e h
    rw [hn] at hg
    obtain ⟨s1, s2⟩ := hs g.val hg
    have o : 292 ≤ off g.val ∧ off g.val ≤ off (g.val + 1) ∧ off (g.val + 1) ≤ 308 := by
      generalize g.val = k at hg; interval_cases k <;> simp [off]
    simp only [relation.claim_loop3.body, e, bind_tc_ok]
    step as ⟨c, w, hc⟩
    have inner : relation.claim_loop3_loop0 ⟨0#i32, c⟩ x u v signs q g ⦃ r => I (off (g.val + 1)) r ⦄ := by
      unfold relation.claim_loop3_loop0
      refine up_loop _ (fun k s => I (off g.val + k) s) _ c _ (by rw [← hc] at s1; exact s1) _ h ?_ ?_
      · intro k i it it' ⟨u, v, q⟩ hk e ⟨h0, h1, h2⟩
        dsimp only at h0 h1 h2
        simp only [relation.claim_loop3_loop0.body, e, bind_tc_ok]
        step with hx.slice q (by omega) as ⟨f, hf⟩
        step with push_is h1 (by simp; omega) hf as ⟨u1, hu⟩
        step as ⟨c', w', hc'⟩
        have hw : Is w' (S q.val) := by have := s2 q.val (by omega) (by omega); rwa [← hc'] at this
        step with hx.slice q (by omega) as ⟨f2, hf2⟩
        step with mul_is hw hf2 as ⟨f3, hf3⟩
        step with push_is h2 (by simp; omega) hf3 as ⟨v1, hv⟩
        have := @usize_big
        step as ⟨q1, hq⟩
        rw [h0] at hu hv
        exact ⟨_, rfl, by dsimp only; omega, by rw [grow' _ _ _ _ (by omega)] at hu; exact hu,
          by rw [grow' _ (fun j => S j * X j) _ _ (by omega)] at hv; exact hv⟩
      · intro it it' ⟨u, v, q⟩ e h
        simp only [relation.claim_loop3_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [show off g.val + (off (g.val + 1) - off g.val) = off (g.val + 1) by omega] at h⟩
    refine spec_bind inner ?_
    rintro ⟨u1, v1, q1⟩ h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · intro it it' ⟨u, v, q⟩ e h
    simp only [relation.claim_loop3.body, e, bind_tc_ok]
    rw [hn] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

include hb in
theorem loop4 {p q r P Q R} (hp : Is p P) (hq : Is q Q) (hr : Is r R) : relation.claim_loop4 ⟨[p, q, r]⟩ b xs ys ⦃ u v =>
    Holds u.val (A ++ [P, Q, R]) ∧ Holds v.val (B ++ [W 7 * P, W 7 * Q, W 7 * R]) ⦄ := by
  have turn : ∀ {y Y} (l : List Fe) {xs ys : V} {A B : List F}, Is y Y → Holds xs.val A → Holds ys.val B → A.length < 2 ^ 11 → B.length < 2 ^ 11 →
      relation.claim_loop4.body b ⟨y :: l⟩ xs ys ⦃ r => ∃ u v, r = cont (⟨l⟩, u, v) ∧ Holds u.val (A ++ [Y]) ∧ Holds v.val (B ++ [W 7 * Y]) ⦄ := by
    intro y Y l xs ys A B hy hA hB lA lB
    simp only [relation.claim_loop4.body, core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_tc_ok]
    step with push_is hA (by omega) hy as ⟨u, hu⟩
    step with hb.slice relation.rule.BOUND (by simp [relation.rule.BOUND]) as ⟨f, hf⟩
    step with mul_is hf hy as ⟨f1, hf1⟩
    step with push_is hB (by omega) hf1 as ⟨v, hv⟩
    simp only [relation.rule.BOUND] at hv
    exact ⟨_, _, rfl, hu, hv⟩
  unfold relation.claim_loop4
  rw [Glaze.loop_turn]
  refine spec_bind (turn _ hp hA hB (by omega) (by omega)) ?_
  rintro _ ⟨u1, v1, rfl, a1, b1⟩
  dsimp only
  rw [Glaze.loop_turn]
  refine spec_bind (turn _ hq a1 b1 (by simp; omega) (by simp; omega)) ?_
  rintro _ ⟨u2, v2, rfl, a2, b2⟩
  dsimp only
  rw [Glaze.loop_turn]
  refine spec_bind (turn _ hr a2 b2 (by simp; omega) (by simp; omega)) ?_
  rintro _ ⟨u3, v3, rfl, a3, b3⟩
  dsimp only
  rw [Glaze.loop_turn]
  have last : relation.claim_loop4.body b ⟨[]⟩ u3 v3 = ok (done (u3, v3)) := by
    simp [relation.claim_loop4.body, core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
  rw [last, bind_tc_ok]
  have : Holds u3.val (A ++ [P, Q, R]) ∧ Holds v3.val (B ++ [W 7 * P, W 7 * Q, W 7 * R]) := ⟨by simpa using a3, by simpa using b3⟩
  exact (spec_ok (u3, v3)).2 this
end Cl

end Refine.Pingo
