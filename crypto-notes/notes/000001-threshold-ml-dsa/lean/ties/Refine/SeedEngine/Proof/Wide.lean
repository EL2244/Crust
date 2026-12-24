import Refine.SeedEngine.Statement.Wide
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Pads.Wide
/-! # Packed values of up to 56 bits -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Take hiding usize_max fill_spec values_loop
open Put hiding usize_max flush_spec

variable (W : Words64)
include W
theorem Wide.bytes_spec (count bits : Usize) (h : count.val < 2 ^ 56) (hb : bits.val ≤ 56) :
    wire.bytes count bits ⦃ r => r.val = (count.val * bits.val + 7) / 8 ⦄ := by
  unfold wire.bytes
  have := Take.usize_max W
  have : count.val * bits.val ≤ 2 ^ 56 * 56 := Nat.mul_le_mul h.le hb
  step*
theorem Wide.fill_spec (b : Slice U8) (bits : Usize) (held : U64) (hv a : Usize) (k : ℕ) (hb : bits.val ≤ 56) (hh : hv.val < 8)
    (e : 8 * a.val = k + hv.val) (hk : k + bits.val ≤ 8 * b.val.length)
    (h : held.val = number (bytes b.val) / 2 ^ k % 2 ^ hv.val) :
    wire.take_wide_loop0_loop0 b bits held hv a ⦃ held' hv' a' => bits.val ≤ hv'.val ∧ hv'.val < bits.val + 8 ∧
      8 * a'.val = k + hv'.val ∧ held'.val = number (bytes b.val) / 2 ^ k % 2 ^ hv'.val ⦄ := by
  unfold wire.take_wide_loop0_loop0
  apply loop.spec_decr_nat (fun s => bits.val - s.2.1.val) (fun s => s.2.1.val < bits.val + 8 ∧ 8 * s.2.2.val = k + s.2.1.val ∧
    s.1.val = number (bytes b.val) / 2 ^ k % 2 ^ s.2.1.val)
  · rintro ⟨x, u, c⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold wire.take_wide_loop0_loop0.body
    have := Take.usize_max W
    have := b.property
    split
    · have hu : u.val < bits.val := by scalar_tac
      step as ⟨y, hy⟩
      step as ⟨y1, hy1⟩
      step as ⟨y2, hy2⟩
      step as ⟨x1, hx1⟩
      step as ⟨u1, hu1⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      have hy8 : y.val < 2 ^ 8 := y.hBounds
      have e1 : y1.val = y.val := by rw [hy1]; simp
      have p : 2 ^ u.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : y2.val = y.val * 2 ^ u.val := by
        rw [hy2, e1, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; show _ < 2 ^ 64; nlinarith)
      rw [hx1, Scalar.or_high (k := u.val) (by rw [h3]; exact Nat.mod_lt _ (by positivity)) e2, hu1, pow_add, Nat.mod_mul, h3, hy,
        byte_digit, h2, pow_add, ← Nat.div_div_eq_div_mul, mul_comm]
    · step*
  · exact ⟨by dsimp only; omega, e, h⟩
theorem Wide.values_loop (b : Slice U8) (count bits : Usize) (out : alloc.vec.Vec U64) (hb : bits.val ≤ 56) (ho : out.val = [])
    (hl : b.val.length = (count.val * bits.val + 7) / 8) :
    wire.take_wide_loop0 ⟨0#usize, count⟩ b bits out 0#u64 0#usize 0#usize ⦃ v held =>
      nats v.val = split bits.val count.val (number (bytes b.val)) ∧ held.val = number (bytes b.val) / 2 ^ (bits.val * count.val) ⦄ := by
  unfold wire.take_wide_loop0
  refine index_loop _ (fun i (s : alloc.vec.Vec U64 × U64 × Usize × Usize) => nats s.1.val = split bits.val i (number (bytes b.val)) ∧
    s.2.2.1.val < 8 ∧ 8 * s.2.2.2.val = bits.val * i + s.2.2.1.val ∧
    s.2.1.val = number (bytes b.val) / 2 ^ (bits.val * i) % 2 ^ s.2.2.1.val) _ _ _ _ (by simp) (by simp [ho, split, nats, Nat.mod_one]) ?_ ?_
  · rintro i it it' ⟨v, x, u, c⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [wire.take_wide_loop0.body, e, bind_tc_ok]
    have hk : bits.val * i.val + bits.val ≤ count.val * bits.val := by nlinarith
    step with Wide.fill_spec W b bits x u c (bits.val * i.val) hb h2 h3 (by omega) h4 as ⟨x1, u1, c1, f1, f2, f3, f4⟩
    have hlen : v.val.length = i.val := by simpa [split] using congrArg List.length h1
    have : count.val ≤ Usize.max := by scalar_tac
    have p : 2 ^ bits.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) hb
    have p0 : 0 < 2 ^ bits.val := by positivity
    step as ⟨t, ht⟩
    have ht : t.val = 2 ^ bits.val := by
      rw [ht, Nat.shiftLeft_eq, one_mul]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; show _ < 2 ^ 64; omega)
    step as ⟨m, hm⟩
    step as ⟨y, hy⟩
    step as ⟨v1, hv1⟩
    step as ⟨x2, hx2⟩
    step as ⟨u2, hu2⟩
    obtain ⟨d, hd⟩ : ∃ d, u1.val = bits.val + d := ⟨u1.val - bits.val, by omega⟩
    have ey : y.val = number (bytes b.val) / 2 ^ (bits.val * i.val) % 2 ^ bits.val := by
      rw [hy, Scalar.and_low (k := bits.val) (by omega), f4, hd, pow_add, Nat.mod_mul_right_mod]
    refine ⟨_, rfl, ?_, by dsimp only; omega, by dsimp only; rw [mul_add]; omega, ?_⟩
    · rw [hv1, nats_append, h1, split, split, List.range_succ, List.map_append]
      simp [nats, ey]
    · dsimp only
      rw [hx2, f4, hd, Nat.shiftRight_eq_div_pow, pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add, mul_add, mul_one,
        show u2.val = d by omega]
  · rintro it it' ⟨v, x, u, c⟩ e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [wire.take_wide_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    show x.val = _
    rw [h4]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have := number_lt' b.val
    rwa [show 8 * b.val.length = u.val + bits.val * count.val by rw [mul_comm count.val] at hl; omega] at this

@[step] theorem take_wide_spec (b : Slice U8) (count bits : Usize) (h : count.val < 2 ^ 56) (hb : bits.val ≤ 56) :
    wire.take_wide b count bits ⦃ r => Matches (fun v l => nats v.val = l) r (orElse .Malformed (unpack bits.val count.val (bytes b.val))) ⦄ := by
  unfold wire.take_wide
  step with Wide.bytes_spec W count bits h hb as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 (refuse (if_neg fun c => by have := c.1; simp only [bytes_length] at this; scalar_tac))
  · have hl : b.val.length = (count.val * bits.val + 7) / 8 := by rw [← hn]; scalar_tac
    step with Wide.values_loop W b count bits (alloc.vec.Vec.with_capacity U64 count) hb rfl hl as ⟨v, x, hv, hx⟩
    have iz : x.val = 0 ↔ number (bytes b.val) < 2 ^ (bits.val * count.val) := by rw [hx, Nat.div_eq_zero_iff]; simp
    split
    · exact (spec_ok _).2 (accept (if_pos ⟨by simpa using hl, iz.1 (by scalar_tac)⟩) hv)
    · exact (spec_ok _).2 (refuse (if_neg fun c => by have := iz.2 c.2; scalar_tac))
theorem Wide.flush_spec {base n T} (out : alloc.vec.Vec U8) (held : U64) (left : Usize) (hb : base.length + T / 8 < 2 ^ 63)
    (h : Pending base n T (out, held, left)) :
    wire.put_wide_loop0_loop0 out held left ⦃ r => Pending base n T r ∧ r.2.2.val < 8 ⦄ := by
  have M := Take.usize_max W
  unfold wire.put_wide_loop0_loop0
  refine loop.spec_decr_nat (fun s => s.2.2.val) (Pending base n T) _ _ _ ?_ h
  rintro ⟨o, x, k⟩ ⟨m, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have hl : o.val.length = base.length + m := by simpa using congrArg List.length h1
  simp only [wire.put_wide_loop0_loop0.body]
  split
  · rename_i c
    have c : 8 ≤ k.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨o1, ho⟩
    step as ⟨x1, hx⟩
    step as ⟨k1, hk⟩
    refine ⟨⟨m + 1, ?_, ?_, by dsimp only; omega⟩, by omega⟩
    · dsimp only
      rw [ho, bytes_append, h1, le_push m n i (by rw [hi, low_byte, h2]), List.append_assoc]; rfl
    · dsimp only
      rw [hx, h2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ 256]
  · rename_i c
    have c : k.val < 8 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨⟨m, h1, h2, h3⟩, c⟩
@[step] theorem put_wide_spec (out : alloc.vec.Vec U8) (values : Slice U64) (bits : Usize) (ho : out.val.length < 2 ^ 60)
    (h : values.val.length < 2 ^ 56) (hb : bits.val ≤ 56) :
    wire.put_wide out values bits ⦃ r => bytes r.val = bytes out.val ++ pack bits.val ((nats values.val).map (· % 2 ^ bits.val)) ⦄ := by
  have M := Take.usize_max W
  generalize hL : (nats values.val).map (· % 2 ^ bits.val) = L
  have lL : L.length = values.val.length := by simp [← hL]
  have p0 : 0 < 2 ^ bits.val := by positivity
  have p : 2 ^ bits.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) hb
  have hn : ∀ k, ∀ x ∈ L.take k, x < 2 ^ bits.val := fun k x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (hL ▸ List.mem_of_mem_take hx); exact Nat.mod_lt _ p0
  have hT : ∀ k ≤ values.val.length, bits.val * k ≤ 56 * 2 ^ 56 := fun k hk => Nat.mul_le_mul hb (by omega)
  unfold wire.put_wide
  step with Wide.bytes_spec W values.len bits (by simpa using h) hb as ⟨n, en⟩
  have : n.val < 2 ^ 60 := by
    have := hT _ le_rfl
    rw [en, Slice.len_val, mul_comm]; simp only [Slice.length]; omega
  step as ⟨o0, e0⟩
  subst e0
  apply WP.spec_bind (Pₘ := fun r => Pending (bytes o0.val) (Nat.ofDigits (2 ^ bits.val) L) (bits.val * values.val.length) r ∧ r.2.2.val < 8)
  · unfold wire.put_wide_loop0
    refine index_loop _ (fun k r => Pending (bytes o0.val) (Nat.ofDigits (2 ^ bits.val) (L.take k)) (bits.val * k) r ∧
      r.2.2.val < 8) _ _ _ _ (by simp) ⟨⟨0, by simp [le], by simp, by simp⟩, by simp⟩ ?_ ?_
    · rintro i it it' ⟨o, x, k⟩ hi e ⟨⟨m, h1, h2, h3⟩, h4⟩
      dsimp only at h1 h2 h3 h4
      have hi : i.val < values.val.length := by simpa using hi
      simp only [wire.put_wide_loop0.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨t, ht⟩
      have ht : t.val = 2 ^ bits.val := by
        rw [ht, Nat.shiftLeft_eq, one_mul]
        exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; show _ < 2 ^ 64; omega)
      step as ⟨mask, hm⟩
      step as ⟨v, hv1⟩
      step as ⟨v3, hv3⟩
      step as ⟨x1, hx1⟩
      step as ⟨k1, hk1⟩
      have a0 : v.val = u.val % 2 ^ bits.val := by rw [hv1]; exact Scalar.and_low (by omega)
      have a1 : v.val < 2 ^ 56 := by rw [a0]; exact (Nat.mod_lt _ p0).trans_le p
      have a3 : 2 ^ k.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h4.le
      have a4 : v3.val = v.val * 2 ^ k.val := by
        rw [hv3, Nat.shiftLeft_eq]
        refine Nat.mod_eq_of_lt (lt_of_lt_of_le (show _ < 2 ^ 56 * 2 ^ 8 by nlinarith [Nat.two_pow_pos k.val]) ?_)
        simp [U64.size, U64.numBits]
      have a5 := ofDigits_lt (hn i.val)
      rw [List.length_take, lL, min_eq_left hi.le, ← h3, pow_add, pow_mul] at a5
      have a6 : x.val < 2 ^ k.val := by rw [h2]; exact Nat.div_lt_of_lt_mul a5
      have a7 : x1.val = x.val + v.val * 2 ^ k.val := hx1.trans (Scalar.or_high a6 a4)
      have a8 : Nat.ofDigits (2 ^ bits.val) (L.take (i.val + 1)) =
          Nat.ofDigits (2 ^ bits.val) (L.take i.val) + 256 ^ m * (v.val * 2 ^ k.val) := by
        rw [List.take_add_one, Nat.ofDigits_append, List.length_take, lL, min_eq_left hi.le, ← pow_mul, ← h3, pow_add, pow_mul,
          show L[i.val]? = some v.val by simp [← hL, nats, a0, hu, hi]]
        simp only [Option.toList_some, Nat.ofDigits_singleton]; ring
      have := hT (i.val + 1) hi
      step with Wide.flush_spec W (base := bytes o0.val) (n := Nat.ofDigits (2 ^ bits.val) (L.take (i.val + 1)))
        (T := bits.val * (i.val + 1)) o x1 k1 (by rw [bytes_length]; omega)
        ⟨m, by rw [h1, a8, le_high], by rw [a8, Nat.add_mul_div_left _ _ (by positivity), a7, h2], by
          dsimp only; rw [hk1, mul_add]; omega⟩ as ⟨r, y, z, hr1, hr2⟩
      exact ⟨_, rfl, hr1, hr2⟩
    · rintro it it' ⟨o, x, k⟩ e hs
      simp only [wire.put_wide_loop0.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp [lL]), Slice.len_val] at hs
  · rintro ⟨o, x, k⟩ ⟨⟨m, h1, h2, h3⟩, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    have hl : o.val.length = o0.val.length + m := by simpa using congrArg List.length h1
    have := hT _ le_rfl
    rw [pack, lL, mul_comm values.val.length, ← h3]
    change (if _ then _ else _) ⦃ _ ⦄
    split
    · rename_i c
      have c : 0 < k.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨o1, ho⟩
      rw [ho, bytes_append, h1, show (8 * m + k.val + 7) / 8 = m + 1 by omega, le_push m _ i (by rw [hi, low_byte, h2]), List.append_assoc]; rfl
    · rename_i c
      have c : k.val = 0 := by scalar_tac
      rw [WP.spec_ok, h1, show (8 * m + k.val + 7) / 8 = m by omega]
omit W
theorem wides_holds : Wides := fun W bits hb => ⟨fun b count h => take_wide_spec W b count bits h hb,
  fun out values ho h => put_wide_spec W out values bits ho h hb, fun x b plus h => Pads.wide_run W x b bits plus hb h⟩

end Refine.SeedEngine.Proof
