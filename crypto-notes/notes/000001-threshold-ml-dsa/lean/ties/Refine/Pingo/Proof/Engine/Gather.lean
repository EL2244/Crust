import Refine.Pingo.Proof.Engine.Poly
import Refine.Pingo.Proof.Squares.Words
import Refine.Pingo.Proof.Names.Tree
import Refine.Pingo.Proof.Names.Commit
/-! # From leaves to planes -/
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
variable (τ : Tower) {N : Usize}

/-- Entry k of row c. -/
def at2 {ty} (p : List (Std.Array (UScalar ty) N)) (c k : ℕ) : ℕ := ((p[c]!).val[k]!).val
theorem at2_set {ty} (p : List (Std.Array (UScalar ty) N)) (c : ℕ) (hc : c < p.length) (k : Usize) (hk : k.val < N.val) (v) (c' k' : ℕ) :
    at2 (p.set c ((p[c]!).set k v)) c' k' = if c' = c ∧ k' = k.val then v.val else at2 p c' k' := by
  unfold at2
  by_cases h : c' = c
  · subst h
    rw [getElem!_pos _ c' (by simpa using hc), List.getElem_set_self, Sq.set_get _ _ _ _ hk]
    split_ifs <;> simp_all
  · rw [if_neg (by tauto), List.getElem!_eq_getElem?_getD (l := p.set _ _), List.getElem?_set_ne (Ne.symm h), ← List.getElem!_eq_getElem?_getD]
theorem at2_rep {ty} (M : Usize) (z : UScalar ty) {c k : ℕ} (hc : c < M.val) (hk : k < N.val) :
    at2 (Array.repeat M (Array.repeat N z)).val c k = z.val := by rw [at2, Sq.rep_get _ _ hc, Sq.rep_get _ _ hk]
section
variable {α : Type} [Inhabited α] {M : Usize}
theorem getA (a : Std.Array α M) (i : Usize) (h : i.val < M.val) : Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (Sq.get_spec a i h); exact e
theorem mutA (a : Std.Array α M) (i : Usize) (h : i.val < M.val) : Array.index_mut_usize a i = ok (a.val[i.val]!, a.set i) := by
  simp [Array.index_mut_usize, getA a i h]
omit [Inhabited α] in
theorem updA (a : Std.Array α M) (i : Usize) (v) (h : i.val < M.val) : Array.update a i v = ok (a.set i v) := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (Sq.upd_spec a i v h); exact e
theorem getS (a : Slice α) (i : Usize) (h : i.val < a.val.length) : Slice.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec a i h); rw [e, getElem!_pos]
theorem mutS (a : Slice α) (i : Usize) (h : i.val < a.val.length) : Slice.index_mut_usize a i = ok (a.val[i.val]!, a.set i) := by
  simp [Slice.index_mut_usize, getS a i h]
end
theorem lit15 : (15#usize).val = 15 := rfl
theorem lit8 : (8#usize).val = 8 := rfl
theorem addU (a b : Usize) (h : a.val + b.val < 2 ^ 32) : ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val :=
  spec_imp_exists (Usize.add_spec (by have := usize_big; scalar_tac))
theorem mulU (a b : Usize) (h : a.val * b.val < 2 ^ 32) : ∃ c : Usize, a * b = ok c ∧ c.val = a.val * b.val :=
  spec_imp_exists (Usize.mul_spec (by have := usize_big; scalar_tac))
theorem subU (a b : Usize) (h : b.val ≤ a.val) : ∃ c : Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, e, h⟩ := spec_imp_exists (Usize.sub_spec (x := a) (y := b) h); exact ⟨c, e, by omega⟩
/-- A loop on 0..n over i32. -/
theorem up_loop {σ β : Type} (body : core.ops.range.Range I32 × σ → Result (ControlFlow (core.ops.range.Range I32 × σ) β))
    (I : ℕ → σ → Prop) (post : β → Prop) (n : I32) (m : ℕ) (hm : n.val = m) (s : σ) (h0 : I 0 s)
    (hs : ∀ (k : ℕ) (i : I32) it it' s, k < m → i.val = k → core.iter.range.IteratorRange.next core.iter.range.StepI32 it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next core.iter.range.StepI32 it = ok (none, it') → I m s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨0#i32, n⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => (n.val - x.1.start.val).toNat)
    (fun x => x.1.end = n ∧ ∃ k : ℕ, x.1.start.val = (k : ℤ) ∧ k ≤ m ∧ I k x.2) _ _ _ ?_ ⟨rfl, 0, rfl, by omega, h0⟩
  rintro ⟨it, s⟩ ⟨h1, k, h2, h3, h4⟩
  dsimp only at h1 h2 h4
  by_cases c : it.start.val < it.end.val
  · obtain ⟨t, ht, e⟩ := Nm.next_i32 it c
    refine spec_mono (hs k _ _ _ s (by rw [h1] at c; omega) h2 e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    rw [h1] at c
    exact ⟨⟨h1, k + 1, by simp [ht, h2], by omega, h⟩, by dsimp only; omega⟩
  · obtain rfl : k = m := by rw [h1] at c; omega
    refine spec_mono (hd _ _ s (Nm.end_i32 it c) h4) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

/-- The sum of z^c times the rows from a on, in column k. -/
def rows (p : List (Std.Array U64 N)) (a n k : ℕ) : τ.E := ∑ c ∈ range n, τ.z ^ c * poly τ (at2 p (a + c) k)
/-- All entries lie below 2^B. -/
def Below (p : List (Std.Array U64 N)) (B : ℕ) : Prop := ∀ c < 15, ∀ k < N.val, at2 p c k < 2 ^ B
/-- The element that the 27 rows of leaves stand for, in column k. -/
def leavesAt (p : List (Std.Array U64 N)) (k : ℕ) : τ.E := leafSum τ fun l => poly τ (at2 p l k)

/-- v is added into entry k of row c. -/
def xo (p : List (Std.Array U64 N)) (c : ℕ) (k : Usize) (v : U64) := p.set c ((p[c]!).set k ((p[c]!).val[k.val]! ^^^ v))
theorem xo_length (p : List (Std.Array U64 N)) (c k v) : (xo p c k v).length = p.length := List.length_set
theorem at2_xo (p : List (Std.Array U64 N)) (c : ℕ) (hc : c < p.length) (k : Usize) (hk : k.val < N.val) (v) (c' k' : ℕ) :
    at2 (xo p c k v) c' k' = if c' = c ∧ k' = k.val then at2 p c k.val ^^^ v.val else at2 p c' k' := by
  rw [xo, at2_set p c hc k hk, UScalar.val_xor]; rfl
theorem poly_xo (p : List (Std.Array U64 N)) (c : ℕ) (hc : c < p.length) (k : Usize) (hk : k.val < N.val) (v) (c' k' : ℕ) :
    poly τ (at2 (xo p c k v) c' k') = poly τ (at2 p c' k') + if c' = c ∧ k' = k.val then poly τ v.val else 0 := by
  rw [at2_xo p c hc k hk]; split_ifs with h
  · rw [poly_xor, h.1, h.2]
  · simp
theorem rows_xo (p : List (Std.Array U64 N)) (c : ℕ) (hc : c < p.length) (k : Usize) (hk : k.val < N.val) (v) (a n k' : ℕ) :
    rows τ (xo p c k v) a n k' = rows τ p a n k' + if k' = k.val ∧ a ≤ c ∧ c < a + n then τ.z ^ (c - a) * poly τ v.val else 0 := by
  simp only [rows, poly_xo τ p c hc k hk, mul_add, Finset.sum_add_distrib]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single (c - a)]
    · rw [if_pos ⟨by omega, h.1⟩]
    · intro b _ hb; rw [if_neg (by omega), mul_zero]
    · intro hb; simp at hb; omega
  · exact Finset.sum_eq_zero fun b hb => by rw [if_neg (by simp at hb; omega), mul_zero]
theorem Below.xo {p : List (Std.Array U64 N)} {B} (h : Below p B) (c : ℕ) (hc : c < p.length) (k : Usize) (hk : k.val < N.val) (v : U64)
    (hv : v.val < 2 ^ B) : Below (xo p c k v) B := fun c' h1 k' h2 => by
  rw [at2_xo p c hc k hk]; split_ifs with e
  exacts [Nat.xor_lt_two_pow (h _ (e.1 ▸ h1) _ hk) hv, h _ h1 _ h2]

theorem lower_inner (p : Std.Array (Std.Array U64 N) 15#usize) (c : Usize) (h8 : 8 ≤ c.val) (h15 : c.val < 15) :
    ext.lower_loop0_loop0 ⟨0#usize, N⟩ p c ⦃ r => (∀ k < N.val, rows τ r.val 0 c.val k = rows τ p.val 0 (c.val + 1) k) ∧
      ∀ B, Below p.val B → Below r.val B ⦄ := by
  unfold ext.lower_loop0_loop0
  refine index_loop _ (fun n (q : Std.Array (Std.Array U64 N) 15#usize) => (∀ k, at2 q.val c.val k = at2 p.val c.val k) ∧
    (∀ k, rows τ q.val 0 c.val k = rows τ p.val 0 c.val k + if k < n then τ.z ^ c.val * poly τ (at2 p.val c.val k) else 0) ∧
    ∀ B, Below p.val B → Below q.val B) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' q hk e ⟨h1, h2, h3⟩
    obtain ⟨i1, e1, v1⟩ := subU c 8#usize (by simpa)
    obtain ⟨i2, e2, v2⟩ := subU c 7#usize (by simp; omega)
    obtain ⟨i3, e3, v3⟩ := subU c 5#usize (by simp; omega)
    obtain ⟨i4, e4, v4⟩ := subU c 4#usize (by simp; omega)
    replace v1 : i1.val = c.val - 8 := v1
    replace v2 : i2.val = c.val - 7 := v2
    replace v3 : i3.val = c.val - 5 := v3
    replace v4 : i4.val = c.val - 4 := v4
    simp (disch := first | exact hk | (rw [lit15]; omega)) only [ext.lower_loop0_loop0.body, e, bind_tc_ok, e1, e2, e3, e4, getA, mutA, updA, lift,
      uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Array.set_val_eq]
    have l : q.val.length = 15 := q.property
    let q1 := xo q.val i1.val k (q.val[c.val]!).val[k.val]!
    let q2 := xo q1 i2.val k (q1[c.val]!).val[k.val]!
    let q3 := xo q2 i3.val k (q2[c.val]!).val[k.val]!
    let q4 := xo q3 i4.val k (q3[c.val]!).val[k.val]!
    have l1 : q1.length = 15 := (xo_length ..).trans l
    have l2 : q2.length = 15 := (xo_length ..).trans l1
    have l3 : q3.length = 15 := (xo_length ..).trans l2
    have a1 (j) : at2 q1 c.val j = at2 p.val c.val j := by rw [at2_xo _ _ (by omega) _ hk, if_neg (by omega), h1]
    have a2 (j) : at2 q2 c.val j = at2 p.val c.val j := by rw [at2_xo _ _ (by omega) _ hk, if_neg (by omega), a1]
    have a3 (j) : at2 q3 c.val j = at2 p.val c.val j := by rw [at2_xo _ _ (by omega) _ hk, if_neg (by omega), a2]
    show (∀ j, at2 q4 c.val j = _) ∧ (∀ j, rows τ q4 0 c.val j = _) ∧ ∀ B, _ → Below q4 B
    refine ⟨fun j => by rw [at2_xo _ _ (by omega) _ hk, if_neg (by omega), a3], fun j => ?_, fun B hB => ?_⟩
    · rw [rows_xo τ _ _ (by omega) _ hk, rows_xo τ _ _ (by omega) _ hk, rows_xo τ _ _ (by omega) _ hk, rows_xo τ _ _ (by omega) _ hk, h2]
      rw [show ((q3[c.val]!).val[k.val]!).val = _ from a3 _, show ((q2[c.val]!).val[k.val]!).val = _ from a2 _,
        show ((q1[c.val]!).val[k.val]!).val = _ from a1 _, show ((q.val[c.val]!).val[k.val]!).val = _ from h1 _]
      by_cases hj : j = k.val
      · subst hj
        obtain ⟨d, hd⟩ : ∃ d, c.val = d + 8 := ⟨c.val - 8, by omega⟩
        rw [if_neg (lt_irrefl _), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
          show i1.val - 0 = d by omega, show i2.val - 0 = d + 1 by omega, show i3.val - 0 = d + 3 by omega, show i4.val - 0 = d + 4 by omega]
        generalize poly τ _ = x
        rw [hd]
        linear_combination -(τ.z ^ d * x) * τ.small
      · simp only [hj, false_and, if_false, add_zero, show j < k.val + 1 ↔ j < k.val by omega]
    · have b1 : Below q1 B := (h3 B hB).xo _ (by omega) _ hk _ (h3 B hB _ h15 _ hk)
      have b2 : Below q2 B := b1.xo _ (by omega) _ hk _ (b1 _ h15 _ hk)
      have b3 : Below q3 B := b2.xo _ (by omega) _ hk _ (b2 _ h15 _ hk)
      exact b3.xo _ (by omega) _ hk _ (b3 _ h15 _ hk)
  · intro it it' q e ⟨h1, h2, h3⟩
    simp only [ext.lower_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun k hk => by rw [h2, if_pos hk, rows, rows, Finset.sum_range_succ, zero_add], h3⟩
theorem lower_spec (p : Std.Array (Std.Array U64 N) 15#usize) :
    ext.lower p ⦃ r => (∀ k < N.val, rows τ r.val 0 8 k = rows τ p.val 0 15 k) ∧ ∀ B, Below p.val B → Below r.val B ⦄ := by
  unfold ext.lower ext.lower_loop0
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  refine Nm.falling_loop _ (fun n (q : Std.Array (Std.Array U64 N) 15#usize) => (∀ k < N.val, rows τ q.val 0 n k = rows τ p.val 0 15 k) ∧
    ∀ B, Below p.val B → Below q.val B) _ _ _ _ (by simp) ⟨fun _ _ => rfl, fun _ h => h⟩ ?_ ?_
  · intro c it it' q h8 h15 e ⟨h1, h2⟩
    simp only [ext.lower_loop0.body, e, bind_tc_ok]
    step with lower_inner τ q c h8 h15 as ⟨r, g1, g2⟩
    exact ⟨_, rfl, fun k hk => (g1 k hk).trans (h1 k hk), fun B hB => g2 B (h2 B hB)⟩
  · intro it it' q e h
    simp only [ext.lower_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

set_option maxHeartbeats 1000000 in
theorem join_spec (p out : Slice (Std.Array U64 N)) (s h t : Usize) (h0 : 1 ≤ h.val) (hs : s.val + 3 * (2 * h.val - 1) ≤ p.val.length)
    (ht : t.val + (4 * h.val - 1) ≤ out.val.length) (hl : p.val.length < 2 ^ 16 ∧ out.val.length < 2 ^ 16) :
    ext.join p s h out t ⦃ r => r.val.length = out.val.length ∧ ∀ k < N.val,
      rows τ r.val t.val (4 * h.val - 1) k = rows τ out.val t.val (4 * h.val - 1) k + J τ h.val (rows τ p.val s.val (2 * h.val - 1) k)
        (rows τ p.val (s.val + (2 * h.val - 1)) (2 * h.val - 1) k) (rows τ p.val (s.val + 2 * (2 * h.val - 1)) (2 * h.val - 1) k) ∧
      ∀ a m, a + m ≤ t.val ∨ t.val + (4 * h.val - 1) ≤ a → rows τ r.val a m k = rows τ out.val a m k ⦄ := by
  obtain ⟨h2, e0, v0⟩ := mulU 2#usize h (by simp; omega)
  obtain ⟨n, e1, v1⟩ := subU h2 1#usize (by simp at v0 ⊢; omega)
  replace v0 : h2.val = 2 * h.val := v0
  replace v1 : n.val = h2.val - 1 := v1
  have hn : 2 * h.val - 1 = n.val := by omega
  rw [hn] at hs ⊢
  let term (i k : ℕ) := τ.z ^ i * J τ h.val (poly τ (at2 p.val (s.val + i) k)) (poly τ (at2 p.val (s.val + n.val + i) k))
    (poly τ (at2 p.val (s.val + 2 * n.val + i) k))
  have inner (i : Usize) (hi : i.val < n.val) (o : Slice (Std.Array U64 N)) (ho : o.val.length = out.val.length) :
      ext.join_loop0_loop0 ⟨0#usize, N⟩ p s h o t n i ⦃ r => r.val.length = out.val.length ∧ ∀ k < N.val,
        rows τ r.val t.val (4 * h.val - 1) k = rows τ o.val t.val (4 * h.val - 1) k + term i.val k ∧
        ∀ a m, a + m ≤ t.val ∨ t.val + (4 * h.val - 1) ≤ a → rows τ r.val a m k = rows τ o.val a m k ⦄ := by
    unfold ext.join_loop0_loop0
    refine index_loop _ (fun j (q : Slice (Std.Array U64 N)) => q.val.length = out.val.length ∧ ∀ k,
      rows τ q.val t.val (4 * h.val - 1) k = rows τ o.val t.val (4 * h.val - 1) k + (if k < j then term i.val k else 0) ∧
      ∀ a m, a + m ≤ t.val ∨ t.val + (4 * h.val - 1) ≤ a → rows τ q.val a m k = rows τ o.val a m k) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
    · intro k it it' q hk e ⟨l, g⟩
      obtain ⟨i1, f1, w1⟩ := addU s i (by omega)
      obtain ⟨i2, f2, w2⟩ := addU s n (by omega)
      obtain ⟨i3, f3, w3⟩ := addU i2 i (by omega)
      obtain ⟨i4, f4, w4⟩ := mulU 2#usize n (by simp; omega)
      replace w4 : i4.val = 2 * n.val := w4
      obtain ⟨i5, f5, w5⟩ := addU s i4 (by omega)
      obtain ⟨i6, f6, w6⟩ := addU i5 i (by omega)
      obtain ⟨i7, f7, w7⟩ := addU t i (by omega)
      obtain ⟨i12, f12, w12⟩ := addU t h (by omega)
      obtain ⟨i13, f13, w13⟩ := addU i12 i (by omega)
      obtain ⟨i17, f17, w17⟩ := addU t h2 (by omega)
      obtain ⟨i18, f18, w18⟩ := addU i17 i (by omega)
      simp (disch := first | exact hk | omega | (simp only [Slice.set_val_eq, List.length_set]; omega)) only [ext.join_loop0_loop0.body, e,
        bind_tc_ok, e0, f1, f2, f3, f4, f5, f6, f7, f12, f13, f17, f18, getA, getS, mutS, updA, lift, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Slice.set_val_eq]
      let lo := (p.val[i1.val]!).val[k.val]!
      let hi := (p.val[i3.val]!).val[k.val]!
      let q1 := xo q.val i7.val k lo
      let q2 := xo q1 i13.val k ((p.val[i6.val]!).val[k.val]! ^^^ lo ^^^ hi)
      have l1 : q1.length = out.val.length := (xo_length ..).trans l
      have l2 : q2.length = out.val.length := (xo_length ..).trans l1
      show (xo q2 i18.val k hi).length = _ ∧ ∀ j, rows τ (xo q2 i18.val k hi) _ _ j = _ ∧ ∀ a m, _ → rows τ (xo q2 i18.val k hi) a m j = _
      refine ⟨(xo_length ..).trans l2, fun j => ⟨?_, fun a m c => ?_⟩⟩
      · rw [rows_xo τ _ _ (by omega) _ hk, rows_xo τ _ _ (by omega) _ hk, rows_xo τ _ _ (by omega) _ hk, (g j).1]
        by_cases hj : j = k.val
        · subst hj
          rw [if_neg (lt_irrefl _), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), UScalar.val_xor, UScalar.val_xor,
            poly_xor, poly_xor, show i7.val - t.val = i.val by omega, show i13.val - t.val = h.val + i.val by omega,
            show i18.val - t.val = 2 * h.val + i.val by omega]
          simp only [term, J, lo, hi, at2, w1, w3, w6, w2, w5, w4]
          ring
        · simp only [hj, false_and, if_false, add_zero, show j < k.val + 1 ↔ j < k.val by omega]
      · rw [rows_xo τ _ _ (by omega) _ hk, rows_xo τ _ _ (by omega) _ hk, rows_xo τ _ _ (by omega) _ hk, (g j).2 a m c,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero, add_zero]
    · intro it it' q e ⟨l, g⟩
      simp only [ext.join_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, l, fun k hk => ⟨by rw [(g k).1, if_pos hk], (g k).2⟩⟩
  unfold ext.join ext.join_loop0
  simp only [e0, e1, bind_tc_ok]
  refine index_loop _ (fun j (q : Slice (Std.Array U64 N)) => q.val.length = out.val.length ∧ ∀ k < N.val,
    rows τ q.val t.val (4 * h.val - 1) k = rows τ out.val t.val (4 * h.val - 1) k + ∑ i ∈ range j, term i k ∧
    ∀ a m, a + m ≤ t.val ∨ t.val + (4 * h.val - 1) ≤ a → rows τ q.val a m k = rows τ out.val a m k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' q hi e ⟨l, g⟩
    simp only [ext.join_loop0.body, e, bind_tc_ok]
    step with inner i hi q l as ⟨r, g1, g2⟩
    exact ⟨_, rfl, g1, fun k hk => ⟨by rw [(g2 k hk).1, (g k hk).1, Finset.sum_range_succ, add_assoc],
      fun a m c => ((g2 k hk).2 a m c).trans ((g k hk).2 a m c)⟩⟩
  · intro it it' q e ⟨l, g⟩
    simp only [ext.join_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, l, fun k hk => ⟨?_, (g k hk).2⟩⟩
    rw [(g k hk).1]
    simp only [term, J, rows, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

/-- One pass of Z^32 = Z^3 + z Z + z^2. -/
theorem pass_spec (all : Std.Array (Std.Array U64 N) 15#usize) (B : ℕ) (hB : 32 ≤ B) (h : ∀ c < 15, ∀ k < N.val, at2 all.val c k / 2 ^ 32 * 8 < 2 ^ B) :
    ext.gather_loop2_loop0 ⟨0#usize, 8#usize⟩ all (Array.repeat 15#usize (Array.repeat N 0#u64)) ⦃ r =>
      (∀ k < N.val, rows τ r.val 0 15 k = rows τ all.val 0 8 k) ∧ Below r.val B ⦄ := by
  have inner (c : Usize) (hc : c.val < 8) (o : Std.Array (Std.Array U64 N) 15#usize) (ho : Below o.val B) :
      ext.gather_loop2_loop0_loop0 ⟨0#usize, N⟩ all o c ⦃ r => (∀ k < N.val, rows τ r.val 0 15 k = rows τ o.val 0 15 k +
        τ.z ^ c.val * poly τ (at2 all.val c.val k)) ∧ Below r.val B ⦄ := by
    unfold ext.gather_loop2_loop0_loop0
    refine index_loop _ (fun j (q : Std.Array (Std.Array U64 N) 15#usize) => (∀ k, rows τ q.val 0 15 k = rows τ o.val 0 15 k +
      if k < j then τ.z ^ c.val * poly τ (at2 all.val c.val k) else 0) ∧ Below q.val B) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
    · intro k it it' q hk e ⟨h1, h2⟩
      obtain ⟨i1, e1, v1⟩ := addU c 1#usize (by simp; omega)
      obtain ⟨i2, e2, v2⟩ := addU c 2#usize (by simp; omega)
      replace v1 : i1.val = c.val + 1 := v1
      replace v2 : i2.val = c.val + 2 := v2
      have hx := h c.val (by omega) k.val hk
      unfold at2 at hx
      generalize ex : (all.val[c.val]!).val[k.val]! = x at hx
      have xl : x.val < 2 ^ 64 := U64.lt_succ_max _
      obtain ⟨hi, e3, v3, -⟩ := spec_imp_exists (U64.ShiftRight_IScalar_spec x 32#i32 (by decide) (by decide))
      obtain ⟨s3, e4, v4, -⟩ := spec_imp_exists (U64.ShiftLeft_IScalar_spec hi 3#i32 (by decide) (by decide))
      obtain ⟨s1, e5, v5, -⟩ := spec_imp_exists (U64.ShiftLeft_IScalar_spec hi 1#i32 (by decide) (by decide))
      replace v3 : hi.val = x.val / 2 ^ 32 := by rw [v3, Nat.shiftRight_eq_div_pow]; rfl
      replace v4 : s3.val = hi.val * 2 ^ 3 := by
        rw [v4, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
      replace v5 : s1.val = hi.val * 2 ^ 1 := by
        rw [v5, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
      have v6 : (x &&& 4294967295#u64).val = x.val % 2 ^ 32 := by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
      simp (disch := first | exact hk | (rw [lit15]; omega)) only [ext.gather_loop2_loop0_loop0.body, e, bind_tc_ok, e1, e2, ex, e3, e4, e5,
        getA, mutA, updA, lift, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Array.set_val_eq]
      have l : q.val.length = 15 := q.property
      let q1 := xo q.val c.val k ((x &&& 4294967295#u64) ^^^ s3)
      let q2 := xo q1 i1.val k s1
      have l1 : q1.length = 15 := (xo_length ..).trans l
      have l2 : q2.length = 15 := (xo_length ..).trans l1
      have pB : 2 ^ 32 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
      show (∀ j, rows τ (xo q2 i2.val k hi) 0 15 j = _) ∧ Below (xo q2 i2.val k hi) B
      refine ⟨fun j => ?_, ((h2.xo _ (by omega) _ hk _ ?_).xo _ (show _ < q1.length by omega) _ hk _ (by omega)).xo _ (show _ < q2.length by omega) _ hk _ (by omega)⟩
      · rw [rows_xo τ _ _ (by omega) _ hk, rows_xo τ _ _ (by omega) _ hk, rows_xo τ _ _ (by omega) _ hk, h1]
        by_cases hj : j = k.val
        · subst hj
          rw [if_neg (lt_irrefl _), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), UScalar.val_xor, poly_xor, v6, v4, v5,
            poly_shift τ (by omega) _ (by omega), poly_shift τ (by omega) _ (by omega), at2, ex, poly_split τ x.val xl, ← v3, v1, v2, τ.wide]
          simp only [Nat.sub_zero]; ring
        · simp only [hj, false_and, if_false, add_zero, show j < k.val + 1 ↔ j < k.val by omega]
      · rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow (by omega) (by omega)
    · intro it it' q e ⟨h1, h2⟩
      simp only [ext.gather_loop2_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun k hk => by rw [h1, if_pos hk], h2⟩
  unfold ext.gather_loop2_loop0
  refine index_loop _ (fun j (q : Std.Array (Std.Array U64 N) 15#usize) => (∀ k < N.val, rows τ q.val 0 15 k = rows τ all.val 0 j k) ∧ Below q.val B)
    _ _ _ _ (by simp) ⟨fun k hk => Finset.sum_eq_zero fun c hc => by rw [at2_rep _ _ (by simpa using hc) hk]; simp [poly_zero],
      fun c hc k hk => by rw [at2_rep _ _ hc hk]; exact Nat.two_pow_pos B⟩ ?_ ?_
  · intro c it it' q hc e ⟨h1, h2⟩
    simp only [ext.gather_loop2_loop0.body, e, bind_tc_ok]
    step with inner c hc q h2 as ⟨r, g1, g2⟩
    exact ⟨_, rfl, fun k hk => by rw [g1 k hk, h1 k hk, rows, rows, Finset.sum_range_succ, zero_add], g2⟩
  · intro it it' q e h
    simp only [ext.gather_loop2_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
theorem cast_spec (all : Std.Array (Std.Array U64 N) 15#usize) (out) : ext.gather_loop3 ⟨0#usize, 8#usize⟩ all out ⦃ r =>
    ∀ c < 8, ∀ k < N.val, at2 r.val c k = at2 all.val c k % 2 ^ 32 ⦄ := by
  unfold ext.gather_loop3
  refine index_loop _ (fun j (q : Std.Array (Std.Array U32 N) 8#usize) => ∀ c < j, ∀ k < N.val, at2 q.val c k = at2 all.val c k % 2 ^ 32)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' q hc e h
    replace hc : c.val < 8 := hc
    simp only [ext.gather_loop3.body, e, bind_tc_ok]
    have inner : ext.gather_loop3_loop0 ⟨0#usize, N⟩ all q c ⦃ r => ∀ d < c.val + 1, ∀ k < N.val, at2 r.val d k = at2 all.val d k % 2 ^ 32 ⦄ := by
      unfold ext.gather_loop3_loop0
      refine index_loop _ (fun j (u : Std.Array (Std.Array U32 N) 8#usize) => ∀ d k, k < N.val → d < c.val ∨ d = c.val ∧ k < j →
        at2 u.val d k = at2 all.val d k % 2 ^ 32) _ _ _ _ (by simp) (fun d k hk g => h d (by simpa using g) k hk) ?_ ?_
      · intro k it it' u hk e g
        simp (disch := first | exact hk | (rw [lit8]; omega) | (rw [lit15]; omega)) only [ext.gather_loop3_loop0.body, e, bind_tc_ok, getA, mutA, updA, lift,
          uncurry_apply_pair, spec_ok]
        refine ⟨_, rfl, fun d j hj c' => ?_⟩
        rw [Array.set_val_eq, at2_set _ _ (by have : u.val.length = 8 := u.property; omega) _ hk]
        split_ifs with s
        · rw [UScalar.cast_val_eq, s.1, s.2]; rfl
        · exact g d j hj (by omega)
      · intro it it' u e g
        simp only [ext.gather_loop3_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, fun d hd k hk => g d k hk (by omega)⟩
    step with inner as ⟨r, g⟩
    exact ⟨_, rfl, g⟩
  · intro it it' q e h
    simp only [ext.gather_loop3.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

theorem gather_spec (p : Std.Array (Std.Array U64 N) 27#usize) :
    ext.gather p ⦃ r => ∀ k < N.val, planes τ (fun c => at2 r.val c k) = leavesAt τ p.val k ⦄ := by
  have zero (M : Usize) (a n k) (h : a + n ≤ M.val) (hk : k < N.val) : rows τ (Array.repeat M (Array.repeat N 0#u64)).val a n k = 0 :=
    Finset.sum_eq_zero fun c hc => by rw [at2_rep M _ (by simp at hc; omega) hk]; simp [poly_zero]
  have l0 : ext.gather_loop0 ⟨0#usize, 9#usize⟩ p (Array.repeat 27#usize (Array.repeat N 0#u64)) ⦃ r => ∀ k < N.val, ∀ g < 9,
      rows τ r.val (3 * g) 3 k = K1 τ (fun l => poly τ (at2 p.val l k)) (3 * g) ⦄ := by
    unfold ext.gather_loop0
    refine index_loop _ (fun j (q : Std.Array (Std.Array U64 N) 27#usize) => ∀ k < N.val, ∀ g < 9,
      rows τ q.val (3 * g) 3 k = if g < j then K1 τ (fun l => poly τ (at2 p.val l k)) (3 * g) else 0) _ _ _ _ (by simp)
      (fun k hk g hg => zero _ _ _ _ (by simp; omega) hk) ?_ ?_
    · intro g it it' q hg e h
      replace hg : g.val < 9 := hg
      obtain ⟨i, f, w⟩ := mulU 3#usize g (by simp; omega)
      replace w : i.val = 3 * g.val := w
      simp only [ext.gather_loop0.body, e, bind_tc_ok, f, lift, Array.to_slice_mut, uncurry_apply_pair]
      step with join_spec τ p.to_slice q.to_slice i 1#usize i (by simp) (by simp; omega) (by simp; omega) (by simp) as ⟨r, g1, g2⟩
      refine ⟨_, rfl, fun k hk u hu => ?_⟩
      rw [back_val _ _ (by simpa using g1)]
      by_cases c : u = g.val
      · have := (g2 k hk).1
        simp only [to_slice_val, w, show (1#usize).val = 1 from rfl] at this
        rw [c, if_pos (by omega), this, h k hk _ hg, if_neg (by omega)]
        simp [rows, K1]
      · rw [(g2 k hk).2 _ _ (by simp; omega), to_slice_val, h k hk u hu]; simp only [show u < g.val + 1 ↔ u < g.val by omega]
    · intro it it' q e h
      simp only [ext.gather_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun k hk g hg => (h k hk g hg).trans (if_pos hg)⟩
  have l1 (three : Std.Array (Std.Array U64 N) 27#usize) : ext.gather_loop1 ⟨0#usize, 3#usize⟩ three (Array.repeat 21#usize (Array.repeat N 0#u64))
      ⦃ r => ∀ k < N.val, ∀ g < 3, rows τ r.val (7 * g) 7 k =
        J τ 2 (rows τ three.val (9 * g) 3 k) (rows τ three.val (9 * g + 3) 3 k) (rows τ three.val (9 * g + 6) 3 k) ⦄ := by
    unfold ext.gather_loop1
    refine index_loop _ (fun j (q : Std.Array (Std.Array U64 N) 21#usize) => ∀ k < N.val, ∀ g < 3, rows τ q.val (7 * g) 7 k = if g < j then
      J τ 2 (rows τ three.val (9 * g) 3 k) (rows τ three.val (9 * g + 3) 3 k) (rows τ three.val (9 * g + 6) 3 k) else 0) _ _ _ _ (by simp)
      (fun k hk g hg => zero _ _ _ _ (by simp; omega) hk) ?_ ?_
    · intro g it it' q hg e h
      replace hg : g.val < 3 := hg
      obtain ⟨i, f, w⟩ := mulU 9#usize g (by simp; omega)
      obtain ⟨i', f', w'⟩ := mulU 7#usize g (by simp; omega)
      replace w : i.val = 9 * g.val := w
      replace w' : i'.val = 7 * g.val := w'
      simp only [ext.gather_loop1.body, e, bind_tc_ok, f, f', lift, Array.to_slice_mut, uncurry_apply_pair]
      step with join_spec τ three.to_slice q.to_slice i 2#usize i' (by simp) (by simp; omega) (by simp; omega) (by simp) as ⟨r, g1, g2⟩
      refine ⟨_, rfl, fun k hk u hu => ?_⟩
      rw [back_val _ _ (by simpa using g1)]
      by_cases c : u = g.val
      · have := (g2 k hk).1
        simp only [to_slice_val, w, w', show (2#usize).val = 2 from rfl] at this
        rw [c, if_pos (by omega), this, h k hk _ hg, if_neg (by omega), zero_add]
      · rw [(g2 k hk).2 _ _ (by simp; omega), to_slice_val, h k hk u hu]; simp only [show u < g.val + 1 ↔ u < g.val by omega]
    · intro it it' q e h
      simp only [ext.gather_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun k hk g hg => (h k hk g hg).trans (if_pos hg)⟩
  have l2 (all : Std.Array (Std.Array U64 N) 15#usize) : ext.gather_loop2 ⟨0#i32, 2#i32⟩ all
      ⦃ r => (∀ k < N.val, rows τ r.val 0 8 k = rows τ all.val 0 8 k) ∧ Below r.val 32 ⦄ := by
    unfold ext.gather_loop2
    refine up_loop _ (fun j (q : Std.Array (Std.Array U64 N) 15#usize) => (∀ k < N.val, rows τ q.val 0 8 k = rows τ all.val 0 8 k) ∧
      Below q.val (if j = 0 then 64 else if j = 1 then 35 else 32)) _ _ 2 rfl _ ⟨fun _ _ => rfl, fun _ _ _ _ => U64.lt_succ_max _⟩ ?_ ?_
    · intro j i it it' q hj _ e ⟨h1, h2⟩
      simp only [ext.gather_loop2.body, e, bind_tc_ok]
      step with pass_spec τ q (if j = 0 then 35 else 32) (by split_ifs <;> omega) (by
        intro c hc k hk; have := h2 c hc k hk
        interval_cases j <;> simp only [if_true, one_ne_zero, if_false] at this ⊢ <;> omega) as ⟨u, g1, g2⟩
      step with lower_spec τ u as ⟨v, g3, g4⟩
      refine ⟨_, rfl, fun k hk => by rw [g3 k hk, g1 k hk, h1 k hk], ?_⟩
      have := g4 _ g2
      interval_cases j <;> exact this
    · intro it it' q e h
      simp only [ext.gather_loop2.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h⟩
  unfold ext.gather
  step with l0 as ⟨three, h0⟩
  step with l1 three as ⟨seven, h1⟩
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step with join_spec τ seven.to_slice (Array.repeat 15#usize (Array.repeat N 0#u64)).to_slice 0#usize 4#usize 0#usize (by simp) (by simp) (by simp) (by simp) as ⟨s, g1, g2⟩
  step with lower_spec τ as ⟨a2, h2, _⟩
  step with l2 a2 as ⟨a3, h3, h4⟩
  refine spec_mono (cast_spec a3 _) fun r hr k hk => ?_
  have e : planes τ (fun c => at2 r.val c k) = rows τ a3.val 0 8 k := Finset.sum_congr rfl fun c hc => by
    have hc := Finset.mem_range.1 hc
    beta_reduce
    rw [hr c hc k hk, zero_add, Nat.mod_eq_of_lt (h4 c (by omega) k hk), poly_plane τ (h4 c (by omega) k hk)]
  have := (g2 k hk).1
  simp only [to_slice_val, show (4#usize).val = 4 from rfl, show (0#usize).val = 0 from rfl] at this
  rw [e, h3 k hk, h2 k hk, back_val _ _ (by simpa using g1), this, zero _ _ _ _ (by simp) hk, zero_add, h1 k hk 0 (by omega), h1 k hk 1 (by omega),
    h1 k hk 2 (by omega)]
  rw [h0 k hk 0 (by omega), h0 k hk 1 (by omega), h0 k hk 2 (by omega), h0 k hk 3 (by omega), h0 k hk 4 (by omega), h0 k hk 5 (by omega),
    h0 k hk 6 (by omega), h0 k hk 7 (by omega), h0 k hk 8 (by omega)]
  rfl
theorem leavesAt_zero {k} (hk : k < N.val) : leavesAt τ (Array.repeat 27#usize (Array.repeat N 0#u64)).val k = 0 :=
  (leafSum_congr τ fun l hl => by rw [at2_rep _ _ hl hk]; exact poly_zero τ).trans (leafSum_zero τ)
theorem of_planes_spec (p : Std.Array (Std.Array U32 1#usize) 8#usize) :
    ext.Ext.of_planes p ⦃ r => extVal τ r = planes τ fun c => at2 p.val c 0 ⦄ := by
  simp (disch := decide) only [ext.Ext.of_planes, getA, bind_tc_ok, spec_ok]
  simp [extVal, planes, Finset.sum_range_succ, at2, Array.make]

end Refine.Pingo.Eng
