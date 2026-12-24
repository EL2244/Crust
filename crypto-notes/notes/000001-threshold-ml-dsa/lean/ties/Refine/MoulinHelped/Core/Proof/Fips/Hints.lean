import Refine.MoulinHelped.Core.Proof.Fips.Base
open Common Shared.GamesMoulin
/-! # The hints of a signature (Algorithm 21) -/
namespace Refine.Helped.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core Classical

def bt (y : Bytes) (j : ℕ) : ℕ := (y.getD j 0).val
def lastOf (y : Bytes) (i : ℕ) : ℕ := bt y (55 + i)
def firstOf (y : Bytes) (i : ℕ) : ℕ := if i = 0 then 0 else lastOf y (i - 1)
def RowOk (y : Bytes) (i : ℕ) : Prop :=
  (firstOf y i ≤ lastOf y i ∧ lastOf y i ≤ 55) ∧ ∀ j, firstOf y i < j → j < lastOf y i → bt y (j - 1) < bt y j
def Marked (y : Bytes) (c : ℕ) : Prop := ∃ j, firstOf y (c / 256) ≤ j ∧ j < lastOf y (c / 256) ∧ bt y j = c % 256
def Filled (y : Bytes) : Prop := ∀ j, lastOf y 5 ≤ j → j < 55 → bt y j = 0
theorem unpackH_eq (y : Bytes) : Strong.unpackH true true y =
    if (∀ i < 6, RowOk y i) ∧ Filled y then some fun c : Fin (6 * 256) => decide (Marked y c) else none := by
  unfold Strong.unpackH
  refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ (congrArg some (funext fun c => (@decide_eq_decide _ _ (_) (_)).2 Iff.rfl)) rfl
  simp only [forall_const]
  exact ⟨fun h => ⟨fun i hi => ⟨h.1 i hi, h.2.1 i hi⟩, h.2.2⟩, fun h => ⟨fun i hi => (h.1 i hi).1, fun i hi => (h.1 i hi).2, h.2⟩⟩
theorem bt_lt (y : Bytes) (j : ℕ) : bt y j < 256 := Fin.isLt _
theorem byte_read (s : Slice U8) (i : Usize) (hi : i.val < s.val.length) : s.index_usize i ⦃ x => x.val = bt (Rust.bytes s.val) i.val ⦄ :=
  spec_mono (Slice.index_usize_spec s i hi) fun x e => by simp [e, bt, Rust.bytes, List.getD_eq_getElem?_getD, hi]

theorem rising_spec (s : Slice U8) (a b : Usize) (ha : a.val ≤ 55) (hb : b.val ≤ s.val.length) : fips.rising s a b ⦃ r =>
    (r = true ↔ ∀ j, a.val < j → j < b.val → bt (Rust.bytes s.val) (j - 1) < bt (Rust.bytes s.val) j) ⦄ := by
  unfold fips.rising
  step as ⟨i, ei⟩
  unfold fips.rising_loop
  refine range_exit _ b.val (fun k r => a.val < k ∧ (k ≤ b.val ∨ k = a.val + 1) ∧
    (r = true ↔ ∀ j, a.val < j → j < k → bt (Rust.bytes s.val) (j - 1) < bt (Rust.bytes s.val) j)) _ _ _ rfl
    ⟨by dsimp only; omega, .inr ei, iff_of_true rfl fun j _ _ => by dsimp only at *; omega⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, -, h3⟩
    simp only [fips.rising_loop.body, e, bind_tc_ok]
    split_ifs with c
    · step as ⟨k1, e1⟩
      refine spec_bind (byte_read s k1 (by omega)) fun x ex => spec_bind (byte_read s k (by omega)) fun y ey => ?_
      refine (spec_ok _).2 (.inl ⟨_, rfl, by omega, by omega, ?_⟩)
      rw [decide_eq_true_iff, UScalar.lt_equiv, ex, ey, e1]
      refine ⟨fun h j l u => ?_, fun h => h k h1 (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 u with u | rfl
      exacts [h3.1 c j l u, h]
    · exact (spec_ok _).2 (.inl ⟨_, rfl, by omega, by omega, iff_of_false (by simp) fun h => c (h3.2 fun j l u => h j l (by omega))⟩)
  · rintro k it r hk e ⟨h1, h2, h3⟩
    simp only [fips.rising_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h3.trans ⟨fun h j l u => h j l (by omega), fun h j l u => h j l (by omega)⟩⟩

theorem zero_spec (s : Slice U8) (a b : Usize) (ha : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    fips.zero s a b ⦃ r => (r = true ↔ ∀ j, a.val ≤ j → j < b.val → bt (Rust.bytes s.val) j = 0) ⦄ := by
  unfold fips.zero fips.zero_loop
  refine range_loop _ b.val (fun k r => a.val ≤ k ∧ (r = true ↔ ∀ j, a.val ≤ j → j < k → bt (Rust.bytes s.val) j = 0)) _ _ _ rfl ha
    ⟨le_rfl, iff_of_true rfl fun j _ _ => by dsimp only at *; omega⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h3⟩
    simp only [fips.zero_loop.body, e, bind_tc_ok]
    split_ifs with c
    · refine spec_bind (byte_read s k (by omega)) fun x ex => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [decide_eq_true_iff, UScalar.eq_equiv, ex]
      refine ⟨fun h j l u => ?_, fun h => h k h1 (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 u with u | rfl
      exacts [h3.1 c j l u, h]
    · exact (spec_ok _).2 ⟨_, rfl, by omega, iff_of_false (by simp) fun h => c (h3.2 fun j l u => h j l (by omega))⟩
  · rintro it r e ⟨-, h3⟩
    simp only [fips.zero_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h3⟩

theorem within_spec {n : ℕ} {z : Slice I64} {x : Fin n → ℤ} (h : IntsAre z.val x) (b : I64) (hb : 0 ≤ b.val) :
    fips.within z b ⦃ r => (r = true ↔ ∀ i, -b.val < x i ∧ x i < b.val) ⦄ := by
  unfold fips.within fips.within_loop
  refine range_loop _ n (fun k r => (r = true ↔ ∀ i : Fin n, i.val < k → -b.val < x i ∧ x i < b.val)) _ _ _ h.length (by simp)
    (iff_of_true rfl fun _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
  · rintro k it it' r hk e h3
    have more (c : r = true) (p : -b.val < x ⟨k, hk⟩ ∧ x ⟨k, hk⟩ < b.val) (i : Fin n) (u : i.val < k.val + 1) :
        -b.val < x i ∧ x i < b.val := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 u with u | u
      exacts [h3.1 c i u, (Fin.ext u : i = ⟨k, hk⟩) ▸ p]
    simp only [fips.within_loop.body, e, bind_tc_ok]
    split_ifs with c
    · step as ⟨lo, e1⟩
      refine spec_bind (map_read h k hk) fun y ey => ?_
      have ey : y.val = _ := ey
      split_ifs with d
      · refine spec_bind (map_read h k hk) fun y' ey' => ?_
        have ey' : y'.val = _ := ey'
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [decide_eq_true_iff]
        exact ⟨fun p => more c ⟨by scalar_tac, by scalar_tac⟩, fun p => by have := p ⟨k, hk⟩ (Nat.lt_succ_self _); scalar_tac⟩
      · exact (spec_ok _).2 ⟨_, rfl, iff_of_false (by simp) fun p => d (by have := p ⟨k, hk⟩ (Nat.lt_succ_self _); scalar_tac)⟩
    · exact (spec_ok _).2 ⟨_, rfl, iff_of_false (by simp) fun p => c (h3.2 fun i u => p i (by omega))⟩
  · rintro it r e h3
    simp only [fips.within_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h3.trans ⟨fun h i => h i i.isLt, fun h i _ => h i⟩⟩

def Flags (l : List Bool) (P : ℕ → Prop) : Prop := l.length = 1536 ∧ ∀ c (h : c < l.length), l[c] = true ↔ P c
theorem Flags.congr {l : List Bool} {P P' : ℕ → Prop} (h : Flags l P) (e : ∀ c < 1536, P c ↔ P' c) : Flags l P' :=
  ⟨h.1, fun c hc => (h.2 c hc).trans (e c (h.1 ▸ hc))⟩
theorem mark_spec {v : Slice Bool} {P : ℕ → Prop} (hv : Flags v.val P) (start : Usize) (hs : start.val + 256 ≤ 1536) (s : Slice U8)
    (a b : Usize) (ha : a.val ≤ b.val) (hb : b.val ≤ s.val.length) : fips.mark v start s a b ⦃ r =>
      Flags r.val fun c => P c ∨ ∃ j, a.val ≤ j ∧ j < b.val ∧ start.val + bt (Rust.bytes s.val) j = c ⦄ := by
  unfold fips.mark fips.mark_loop
  refine range_loop _ b.val (fun k r => a.val ≤ k ∧ Flags r.val fun c => P c ∨ ∃ j, a.val ≤ j ∧ j < k ∧ start.val + bt (Rust.bytes s.val) j = c)
    _ _ _ rfl ha ⟨le_rfl, hv.congr fun c _ => (or_iff_left fun ⟨j, _, _, _⟩ => by dsimp only at *; omega).symm⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2, h3⟩
    simp only [fips.mark_loop.body, e, bind_tc_ok, Std.lift]
    refine spec_bind (byte_read s k (by omega)) fun x ex => ?_
    have := bt_lt (Rust.bytes s.val) k.val
    step as ⟨i, ei⟩
    rw [U8.cast_Usize_val_eq, ex] at ei
    step as ⟨r1, e1⟩
    refine ⟨_, rfl, by omega, by simp [e1, h2], fun c hc => ?_⟩
    simp only [e1, Slice.set_val_eq, List.getElem_set]
    split_ifs with d
    · exact iff_of_true rfl (.inr ⟨k, h1, by omega, by omega⟩)
    · rw [h3]
      refine or_congr_right (exists_congr fun j => ⟨fun p => ⟨p.1, by omega, p.2.2⟩, fun p => ⟨p.1, ?_, p.2.2⟩⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 p.2.1 with u | rfl
      exacts [u, absurd (ei.trans p.2.2) d]
  · rintro it r e ⟨-, h3⟩
    simp only [fips.mark_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h3⟩

/-- hints gives the marked places if the 61 bytes have their form, and else none. -/
theorem hints_spec (s : Slice U8) (hs : s.val.length = 61) : fips.hints s ⦃ r => match r with
    | some (v, count) => (∀ i < 6, RowOk (Rust.bytes s.val) i) ∧ count.val = lastOf (Rust.bytes s.val) 5 ∧
        v.val = List.ofFn fun c : Fin (6 * 256) => decide (Marked (Rust.bytes s.val) c)
    | none => ¬ ∀ i < 6, RowOk (Rust.bytes s.val) i ⦄ := by
  have cs := consts
  unfold fips.hints
  step as ⟨k, ek⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ k rfl) fun v hv => ?_
  unfold fips.hints_loop
  refine range_exit _ 6 (fun i st => i ≤ 6 ∧ st.2.val = firstOf (Rust.bytes s.val) i ∧ st.2.val ≤ 55 ∧ (∀ i' < i, RowOk (Rust.bytes s.val) i') ∧
    Flags st.1.val fun c => c / 256 < i ∧ Marked (Rust.bytes s.val) c) _ _ _ k_val
    ⟨by simp, rfl, by simp, fun _ h => absurd h (Nat.not_lt_zero _), hv.2.trans ek, fun c hc => by simp only [hv.1, List.getElem_replicate]; simp⟩ ?_ ?_
  · rintro i it it' ⟨v, a⟩ hi e ⟨-, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h4
    simp only [fips.hints_loop.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step as ⟨i1, e1⟩
    refine spec_bind (byte_read s i1 (by scalar_tac)) fun x ex => ?_
    generalize hb : UScalar.cast .Usize x = b
    have eb : b.val = lastOf (Rust.bytes s.val) i.val := by rw [← hb, U8.cast_Usize_val_eq, ex, e1, omega_val]; rfl
    split_ifs with c1 c2
    · exact (spec_ok _).2 (.inr ⟨_, rfl, fun h => by have := (h i hi).1.1; scalar_tac⟩)
    · exact (spec_ok _).2 (.inr ⟨_, rfl, fun h => by have := (h i hi).1.2; scalar_tac⟩)
    have b1 : a.val ≤ b.val ∧ b.val ≤ 55 := by scalar_tac
    refine spec_bind (rising_spec s a b h2 (by omega)) fun r hr => ?_
    rw [h1, eb] at hr
    split_ifs with c3
    · step as ⟨i3, e3⟩
      rw [n_val] at e3
      refine spec_bind (mark_spec h4 i3 (by omega) s a b b1.1 (by omega)) fun v1 h5 => (spec_ok _).2 (.inl ⟨_, rfl, hi, ?_, b1.2, ?_, ?_⟩)
      · rw [firstOf, if_neg (by omega)]; exact eb
      · intro i' u
        rcases Nat.lt_succ_iff_lt_or_eq.1 u with u | rfl
        exacts [h3 i' u, ⟨by omega, hr.1 c3⟩]
      · refine h5.congr fun c _ => ⟨?_, fun ⟨p1, p2⟩ => ?_⟩
        · rintro (⟨p1, p2⟩ | ⟨j, p1, p2, p3⟩)
          · exact ⟨by omega, p2⟩
          · have := bt_lt (Rust.bytes s.val) j
            have d : c / 256 = i.val := by omega
            exact ⟨by omega, j, by rw [d]; omega, by rw [d]; omega, by omega⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 p1 with u | d
          · exact .inl ⟨u, p2⟩
          · obtain ⟨j, p3, p4, p5⟩ := p2
            rw [d] at p3 p4
            exact .inr ⟨j, by omega, by omega, by omega⟩
    · exact (spec_ok _).2 (.inr ⟨_, rfl, fun h => c3 (hr.2 (h i hi).2)⟩)
  · rintro i it ⟨v, a⟩ hi e ⟨h0, h1, -, h3, h4, h5⟩
    obtain rfl : i = 6 := by omega
    simp only [fips.hints_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h3, h1, List.ext_getElem (by rw [List.length_ofFn]; exact h4) fun c p1 p2 => ?_⟩
    rw [List.getElem_ofFn, Bool.eq_iff_iff, decide_eq_true_iff, h5]
    exact and_iff_right (by dsimp only at h4; omega)
end Refine.Helped.Fips
