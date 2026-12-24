import Refine.SeedEngine.Proof.Pads.Next
import Refine.Mldsa.Proof.Scalar
/-! # Pads of packed values -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open Take
namespace Pads

theorem wide_fill (W : Words64) (b : Slice U8) (bits : Usize) (held : U64) (hv a : Usize) (k : ℕ) (hb : bits.val ≤ 56) (hh : hv.val < 8)
    (e : 8 * a.val = k + hv.val) (hk : k + bits.val ≤ 8 * b.val.length)
    (h : held.val = number (bytes b.val) / 2 ^ k % 2 ^ hv.val) :
    wire.add_wide_loop0_loop0 b bits held hv a ⦃ held' hv' a' => bits.val ≤ hv'.val ∧ hv'.val < bits.val + 8 ∧
      8 * a'.val = k + hv'.val ∧ held'.val = number (bytes b.val) / 2 ^ k % 2 ^ hv'.val ⦄ := by
  unfold wire.add_wide_loop0_loop0
  apply loop.spec_decr_nat (fun s => bits.val - s.2.1.val) (fun s => s.2.1.val < bits.val + 8 ∧ 8 * s.2.2.val = k + s.2.1.val ∧
    s.1.val = number (bytes b.val) / 2 ^ k % 2 ^ s.2.1.val)
  · rintro ⟨x, u, c⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold wire.add_wide_loop0_loop0.body
    have := size W
    have := b.property
    split
    · have hu : u.val < bits.val := by scalar_tac
      step as ⟨y, hy⟩
      step as ⟨y1, hy1⟩
      step as ⟨y2, hy2⟩
      step as ⟨x1, hx1⟩
      step as ⟨c1, hc1⟩
      step as ⟨u1, hu1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      have hy8 : y.val < 2 ^ 8 := y.hBounds
      have e1 : y1.val = y.val := by rw [hy1]; simp
      have p : 2 ^ u.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : y2.val = y.val * 2 ^ u.val := by
        rw [hy2, e1, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; show _ < 2 ^ 64; nlinarith)
      rw [hx1, Scalar.or_high (k := u.val) (by rw [h3]; exact Nat.mod_lt _ (by positivity)) e2, hc1, pow_add, Nat.mod_mul, h3, hy,
        byte_digit, h2, pow_add, ← Nat.div_div_eq_div_mul, mul_comm]
    · step*
  · exact ⟨by dsimp only; omega, e, h⟩
theorem signed (plus : Bool) (a y s r z : U64) (hs : s.val = if plus then 1 else 2 ^ 64 - 1) (hz : z = core.num.U64.wrapping_mul y s)
    (hr : r = core.num.U64.wrapping_add a z) : r.val = (if plus then a.val + y.val else a.val + (2 ^ 64 - y.val)) % 2 ^ 64 := by
  have : y.val < 2 ^ 64 := y.hBounds
  simp only [hr, hz, core.num.U64.wrapping_mul, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq,
    Refine.Mldsa.size64, hs]
  cases plus <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
theorem wide_run (W : Words64) (x : Slice U64) (b : Slice U8) (bits : Usize) (plus : Bool) (hb : bits.val ≤ 56)
    (hl : b.val.length = (x.val.length * bits.val + 7) / 8) : wire.add_wide x b bits plus ⦃ y =>
      nats y.val = moved (2 ^ 64) plus (nats x.val) (split bits.val x.val.length (number (bytes b.val))) ⦄ := by
  unfold wire.add_wide
  apply spec_bind (Pₘ := fun s : U64 => s.val = if plus then 1 else 2 ^ 64 - 1)
  · cases plus
    · exact (spec_ok _).2 (by simp [core.num.U64.MAX, U64.rMax])
    · exact (spec_ok _).2 rfl
  intro s hs
  unfold wire.add_wide_loop0
  let N := number (bytes b.val)
  let f : ℕ → ℕ → ℕ := fun a c => (if plus then a + c else a + (2 ^ 64 - c)) % 2 ^ 64
  refine index_loop _ (fun i (z : Slice U64 × U64 × Usize × Usize) => z.1.val.length = x.val.length ∧
    (∀ u < x.val.length, (z.1.val[u]!).val = if u < i then f (x.val[u]!).val (N / 2 ^ (bits.val * u) % 2 ^ bits.val) else (x.val[u]!).val) ∧
    z.2.2.1.val < 8 ∧ 8 * z.2.2.2.val = bits.val * i + z.2.2.1.val ∧ z.2.1.val = N / 2 ^ (bits.val * i) % 2 ^ z.2.2.1.val)
    _ _ _ _ (by simp) (by simp [Nat.mod_one]) ?_ ?_
  · rintro i it it' ⟨v, h, u, c⟩ hi e ⟨h0, h1, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4
    have hi : i.val < x.val.length := by simpa using hi
    simp only [wire.add_wide_loop0.body, e, bind_tc_ok]
    have hk : bits.val * i.val + bits.val ≤ x.val.length * bits.val := by nlinarith
    step with wide_fill W b bits h u c (bits.val * i.val) hb h2 h3 (by omega) h4 as ⟨x1, u1, c1, f1, f2, f3, f4⟩
    have p : 2 ^ bits.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) hb
    have p0 : 0 < 2 ^ bits.val := by positivity
    step as ⟨a, ha⟩
    step as ⟨t, ht⟩
    have ht : t.val = 2 ^ bits.val := by
      rw [ht, Nat.shiftLeft_eq, one_mul]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; show _ < 2 ^ 64; omega)
    step as ⟨m, hm⟩
    step as ⟨y, hy⟩
    simp only [lift, bind_tc_ok]
    step as ⟨v1, hv1⟩
    step as ⟨x2, hx2⟩
    step as ⟨u2, hu2⟩
    obtain ⟨d, hd⟩ : ∃ d, u1.val = bits.val + d := ⟨u1.val - bits.val, by omega⟩
    have ey : y.val = N / 2 ^ (bits.val * i.val) % 2 ^ bits.val := by
      rw [hy, Scalar.and_low (k := bits.val) (by omega), f4, hd, pow_add, Nat.mod_mul_right_mod]
    have ea : a.val = (x.val[i.val]!).val := by
      have := h1 i.val hi
      rwa [if_neg (lt_irrefl _), getElem!_pos v.val _ (by omega), ← ha] at this
    refine ⟨_, rfl, by simp [hv1, h0], fun k hk => ?_, by dsimp only; omega, by dsimp only; rw [mul_add]; omega, ?_⟩
    · dsimp only
      rw [hv1, Slice.set_val_eq]
      by_cases c : k = i.val
      · subst c
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos (Nat.lt_succ_self _), signed plus a y s _ _ hs rfl rfl, ea, ey]
      · have : ∀ z, (v.val.set i.val z)[k]! = v.val[k]! := fun z => by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
        rw [this, h1 k hk]
        exact if_congr (by omega) rfl rfl
    · dsimp only
      rw [hx2, f4, hd, Nat.shiftRight_eq_div_pow, pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add, mul_add, mul_one,
        show u2.val = d by omega]
  · rintro it it' ⟨v, h, u, c⟩ e ⟨h0, h1, -⟩
    dsimp only at h0 h1
    simp only [wire.add_wide_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [moved, split, h0]) fun k k1 k2 => ?_⟩
    have hk : k < x.val.length := by simpa [h0] using k1
    have := h1 k hk
    rw [if_pos (by simpa using hk), getElem!_pos v.val k (by omega), getElem!_pos x.val k hk] at this
    simpa only [nats, moved, split, List.getElem_map, List.getElem_zipWith, List.getElem_range] using this

end Pads
open Pads
theorem add_wide_part_spec (W : Words64) {p n t next} (i : Usize) (x : alloc.vec.Vec U64) (w : Usize) (plus : Bool) (h : Holds p n t next)
    (hi : i.val < n) (hw : w.val ≤ 56) (hx : x.val.length < 2 ^ 56) (hc : next i.val + (x.val.length * w.val + 7) / 8 ≤ 2 ^ 56) :
    pads.Pads.add p i (.Wide x w) plus ⦃ p' r => ∃ y, r = .Wide y w ∧ nats y.val = moved (2 ^ 64) plus (nats x.val)
        (split w.val x.val.length (number (read (t i.val) (next i.val) ((x.val.length * w.val + 7) / 8)))) ∧
      Holds p' n t (Function.update next i.val (next i.val + (x.val.length * w.val + 7) / 8)) ⦄ := by
  simp only [pads.Pads.add]
  have M := size W
  apply spec_bind (Pₘ := fun c : Usize => c.val = (x.val.length * w.val + 7) / 8)
  · unfold wire.bytes
    have : x.val.length * w.val ≤ 2 ^ 56 * 56 := Nat.mul_le_mul hx.le hw
    have lx : x.len.val = x.val.length := by simp
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    rw [hc, ha, lx]; rfl
  intro c ec
  step with pads_next_spec W i c h hi (by omega) as ⟨b, p', hb, hp⟩
  rw [ec] at hb hp
  have lb : b.val.length = (x.val.length * w.val + 7) / 8 := by simpa using congrArg List.length hb
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (wide_run W x.slice b w plus hw lb) fun y hy => ?_
  exact (spec_ok _).2 ⟨⟨y⟩, rfl, hb ▸ hy, hp⟩

end Refine.SeedEngine.Proof
