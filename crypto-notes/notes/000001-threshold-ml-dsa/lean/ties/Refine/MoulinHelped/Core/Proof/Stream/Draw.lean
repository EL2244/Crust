import Refine.MoulinCore.Proof.Encode.Loop
import Refine.MoulinHelped.Core.Proof.Encode.Std
import Refine.MoulinHelped.Core.Proof.Hash.Spec
import Refine.MoulinHelped.Core.Proof.Stream.Base
open MoulinHelped
namespace Refine.Helped
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Refine.Helped.Code ControlFlow
variable {s : hash.Stream} {t : Xof}

theorem integer_spec {N : Usize} (a : Std.Array U8 N) (hN : N.val ≤ 8) (h : Rust.bytes a.val = t.first N.val) :
    hash.integer a ⦃ x => x.val = Xof.lead t N.val ⦄ := by
  unfold hash.integer hash.integer_loop
  refine Moulin.Turns.span_loop _ (fun k (x : U64) => x.val = Xof.lead t k) _ _ _ _ (Nat.zero_le _) rfl ?_ ?_
  · intro i it it' x hi e hx
    have la : a.val.length = N.val := a.property
    simp only [hash.integer_loop.body, e, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨z, hz⟩
    step as ⟨k, hk⟩
    step as ⟨y, hy, _⟩
    step as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    have ec : c.val = (t i.val).val := by
      have := congrArg (·[i.val]?) h
      simp only [Rust.bytes, Xof.first, List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem (la ▸ hi : i.val < a.val.length),
        Option.map_some, Option.some.injEq] at this
      rw [hc, ← this]; rfl
    have hz' : z.val = c.val := by scalar_tac
    have lt := lead_lt i.val t
    have p : 256 ^ i.val = 2 ^ k.val := by rw [hk, pow_mul]; rfl
    have q : 2 ^ k.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
    have := (t i.val).isLt
    have hy' : y.val = 2 ^ k.val * c.val := by
      rw [hy, hz', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; norm_num; nlinarith)]; exact Nat.mul_comm ..
    rw [hr, UScalar.val_or, hy', Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega), Xof.lead, Finset.sum_range_succ, ← Xof.lead, ← hx, ec, p]
    ring
  · intro it it' x e hx
    simp only [hash.integer_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩
theorem mask_spec (bits : U32) (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64) {β : Type} {f : U64 → Result β} {post : β → Prop}
    (k : ∀ y : U64, y.val = 2 ^ bits.val - 1 → f y ⦃ post ⦄) :
    (do let i ← 64#u32 - bits; let y ← core.num.U64.MAX >>> i; f y) ⦃ post ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨y, hy, _⟩
  refine k y ?_
  have e : 2 ^ 64 = 2 ^ bits.val * 2 ^ i.val := by rw [← pow_add]; congr 1; omega
  have p : 0 < 2 ^ i.val := by positivity
  have q : 0 < 2 ^ bits.val := by positivity
  rw [hy, Nat.shiftRight_eq_div_pow, show U64.rMax = 2 ^ 64 - 1 by decide +kernel, e]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [Nat.sub_mul, Nat.one_mul]; omega
  · rw [Nat.sub_add_cancel q]; have := Nat.mul_pos q p; omega

/-- The draw gives the first candidate below the modulus, if it lies within the room. -/
theorem draw_within_spec (N : Usize) (h : StreamIs s t) (m : U64) (bits : U32) (room : Usize) (hN : N.val ≤ 8) (h1 : 1 ≤ bits.val)
    (h2 : bits.val ≤ 64) (e : ∃ i, t.word' bits.val N.val i < m.val) (hr : Nat.find e < room.val) :
    hash.Stream.draw_within N s m bits room ⦃ r => r.1.val = t.word' bits.val N.val (Nat.find e) ∧
      StreamIs r.2.1 (t.past (N.val * (Nat.find e + 1))) ∧ r.2.2.val = room.val - (Nat.find e + 1) ⦄ := by
  unfold hash.Stream.draw_within hash.Stream.draw_within_loop
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => ∃ k ≤ Nat.find e, x.2.val = room.val - k ∧ StreamIs x.1 (t.past (N.val * k)))
    _ _ _ ?_ ⟨0, Nat.zero_le _, rfl, by simpa using h⟩
  rintro ⟨s, left⟩ ⟨k, k1, k2, k3⟩
  dsimp only at k2 k3
  unfold hash.Stream.draw_within_loop.body
  dsimp only
  rw [if_pos (by scalar_tac)]
  step as ⟨left', hl⟩
  refine spec_bind (bytes_spec N k3) ?_
  rintro ⟨a, s'⟩ ⟨a1, a2⟩
  refine spec_bind (integer_spec a hN a1) fun i hi => mask_spec bits h1 h2 fun y hy => ?_
  step as ⟨x, hx⟩
  have ex : x.val = t.word' bits.val N.val k := by rw [hx, UScalar.val_and, hy, Nat.and_two_pow_sub_one_eq_mod, hi]; rfl
  rw [past_past, ← Nat.mul_add_one] at a2
  split
  · next lt =>
    obtain rfl : k = Nat.find e := le_antisymm k1 (Nat.find_min' e (by rw [← ex]; exact lt))
    exact (spec_ok _).2 ⟨ex, a2, by dsimp only; omega⟩
  · next ge =>
    have : k ≠ Nat.find e := fun c => ge (by have := Nat.find_spec e; rw [← c, ← ex] at this; exact this)
    exact (spec_ok _).2 ⟨⟨k + 1, by omega, by dsimp only; omega, a2⟩, by dsimp only; omega⟩
/-- Where none of the first room candidates lies below the modulus, the draw gives the modulus. -/
theorem draw_within_none (N : Usize) (h : StreamIs s t) (m : U64) (bits : U32) (room : Usize) (hN : N.val ≤ 8) (h1 : 1 ≤ bits.val)
    (h2 : bits.val ≤ 64) (e : ∀ i < room.val, ¬ t.word' bits.val N.val i < m.val) :
    hash.Stream.draw_within N s m bits room ⦃ r => r.1 = m ∧ StreamIs r.2.1 (t.past (N.val * room.val)) ⦄ := by
  unfold hash.Stream.draw_within hash.Stream.draw_within_loop
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => ∃ k ≤ room.val, x.2.val = room.val - k ∧ StreamIs x.1 (t.past (N.val * k)))
    _ _ _ ?_ ⟨0, Nat.zero_le _, rfl, by simpa using h⟩
  rintro ⟨s, left⟩ ⟨k, k1, k2, k3⟩
  dsimp only at k2 k3
  unfold hash.Stream.draw_within_loop.body
  dsimp only
  split
  · next pos =>
    have lt : k < room.val := by scalar_tac
    step as ⟨left', hl⟩
    refine spec_bind (bytes_spec N k3) ?_
    rintro ⟨a, s'⟩ ⟨a1, a2⟩
    refine spec_bind (integer_spec a hN a1) fun i hi => mask_spec bits h1 h2 fun y hy => ?_
    step as ⟨x, hx⟩
    have ex : x.val = t.word' bits.val N.val k := by rw [hx, UScalar.val_and, hy, Nat.and_two_pow_sub_one_eq_mod, hi]; rfl
    rw [past_past, ← Nat.mul_add_one] at a2
    rw [if_neg (fun c => e k lt (by rw [← ex]; exact c))]
    exact (spec_ok _).2 ⟨⟨k + 1, by omega, by dsimp only; omega, a2⟩, by dsimp only; omega⟩
  · next zero =>
    obtain rfl : k = room.val := by scalar_tac
    exact (spec_ok _).2 ⟨rfl, k3⟩
theorem log2_lt64 (m : U64) : m.val.log2 < 64 := by
  rcases Nat.eq_zero_or_pos m.val with c | c
  · rw [c]; decide
  · exact (Nat.log2_lt c.ne').2 m.bv.isLt
/-- draw gives the first candidate below the modulus, if one lies among the first 1,026. -/
theorem draw_spec (N : Usize) {g : MoulinHelped.Stream} {start : ℕ} (h : ReadsAt s g start) (m : U64) (bits : U32)
    (hb : bits.val = m.val.log2 + 1) (hN : N.val = (bits.val + 7) / 8) (hn : start + N.val * 1026 ≤ 2 ^ 25)
    (u : g.Unspent m.val start 1) : hash.Stream.draw N s m bits ⦃ r => r.1.val = ((g.kept m.val start).headD 0).1 ∧
      ReadsAt r.2 g (start + N.val * (((g.kept m.val start).headD 0).2 + 1)) ⦄ := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨e, e1, e2⟩ := h2.head hb hN hn u
  have := log2_lt64 m
  unfold hash.Stream.draw
  refine spec_bind (draw_within_spec N h1 m bits 1026#usize (by omega) (by omega) (by omega) e e1) ?_
  rintro ⟨x, s', _⟩ ⟨c1, c2, -⟩
  rw [e2]
  exact (spec_ok _).2 ⟨c1, _, c2, h2.past _⟩
/-- Else it gives the modulus. -/
theorem draw_spent (N : Usize) {g : MoulinHelped.Stream} {start : ℕ} (h : ReadsAt s g start) (m : U64) (bits : U32)
    (hb : bits.val = m.val.log2 + 1) (hN : N.val = (bits.val + 7) / 8) (hn : start + N.val * 1026 ≤ 2 ^ 25)
    (u : ¬ g.Unspent m.val start 1) : hash.Stream.draw N s m bits ⦃ r => r.1 = m ∧ ReadsAt r.2 g (start + N.val * 1026) ⦄ := by
  obtain ⟨t, h1, h2⟩ := h
  have := log2_lt64 m
  have none (i) (hi : i < 1026) : ¬ t.word' bits.val N.val i < m.val := fun c => u (by
    have k := h2.kept hb hN hn
    have p := (kept_prefix (t := t) (m := m.val) (bits := bits.val) (w := N.val) (show i + 1 ≤ 1026 by omega)).length_le
    rw [kept_succ, if_pos c, List.length_append, k] at p
    exact (Nat.le_add_left 1 _).trans p)
  unfold hash.Stream.draw
  refine spec_bind (draw_within_none N h1 m bits 1026#usize (by omega) (by omega) (by omega) none) ?_
  rintro ⟨x, s', _⟩ ⟨c1, c2⟩
  exact (spec_ok _).2 ⟨c1, _, c2, h2.past _⟩

theorem Laws.bits_eq {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) : I.BITS ⦃ r => r.val = m.log2 + 1 ⦄ :=
  spec_mono L.bits fun r h => by
    have p : 0 < 2 ^ (r.val - 1) := by positivity
    have a := (Nat.log2_lt (by omega)).2 h.2
    have b := (Nat.le_log2 (by omega)).2 h.1.le
    omega
/-- value gives the first candidate below the prime. -/
theorem value_spec {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (h : StreamIs s t) {bits w : ℕ} (hb : bits = m.log2 + 1)
    (hw : w = (bits + 7) / 8) (h3 : w = 3 ∨ w = 6) (e : ∃ i, t.word' bits w i < m) (hr : Nat.find e < Usize.max) :
    hash.Stream.value I s ⦃ r => L.good r.1 ∧ L.val r.1 = (t.word' bits w (Nat.find e) : ZMod m) ∧
      StreamIs r.2 (t.past (w * (Nat.find e + 1))) ⦄ := by
  obtain ⟨b, eb, hb'⟩ := spec_imp_exists L.bits_eq
  obtain ⟨mm, em, rfl⟩ := spec_imp_exists L.modulus
  obtain rfl : bits = b.val := by omega
  have one (N : Usize) (hN : N.val = w) : hash.Stream.draw_within N s mm b core.num.Usize.MAX ⦃ r =>
      r.1.val = t.word' b.val w (Nat.find e) ∧ StreamIs r.2.1 (t.past (w * (Nat.find e + 1))) ⦄ := by
    subst hN
    exact spec_mono (draw_within_spec N h mm b _ (by omega) (by omega) (by omega) e (by simpa using hr)) fun r c => ⟨c.1, c.2.1⟩
  unfold hash.Stream.value hash.Stream.value_within
  simp only [eb, em, bind_tc_ok, bind_assoc]
  have : b.val ≤ 48 := by omega
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  refine spec_bind (Pₘ := fun r : hash.Stream × Usize × U64 => r.2.2.val = t.word' b.val w (Nat.find e) ∧
    StreamIs r.1 (t.past (w * (Nat.find e + 1)))) ?_ ?_
  · rcases h3 with c | c
    · obtain rfl : i2 = 3#u32 := by scalar_tac
      exact spec_bind (one 3#usize c.symm) fun ⟨_, _, _⟩ c => (spec_ok _).2 c
    · obtain rfl : i2 = 6#u32 := by scalar_tac
      exact spec_bind (one 6#usize c.symm) fun ⟨_, _, _⟩ c => (spec_ok _).2 c
  rintro ⟨s', _, x⟩ ⟨c1, c2⟩
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (L.reduce x)
  simp only [Std.uncurry_apply_pair, ey, bind_tc_ok]
  exact (spec_ok _).2 ⟨hy.1, hy.2.trans (congrArg _ c1), c2⟩
end Refine.Helped
