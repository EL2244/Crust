import Refine.MoulinBlock.Proof.Engine.TopBits
import Refine.MoulinUnaided.Proof.Ring.Slot
/-! # src/engine/multiply.rs: the coordinator's decoding, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.multiply
theorem co_poly_one (v : ℕ → ℤ) {i : ℕ} (h : i < 16384) : co (poly 1 v) i = v i := by rw [co_poly]; simp [h]
theorem slotted_succ {m : ℕ} (n : ℕ) (f : Fin m → Cell → Fp) : slotted (n + 1) f = slotted n f ++ List.ofFn (nth f n) := by
  simp only [slotted, List.range_succ, List.flatMap_append, List.flatMap_singleton]
theorem holding_more {l l' : List U64} {v : List Fp} {x : Cell → Fp} (h : Holding l v) (h' : Below Moulin.P l' x) :
    Holding (l ++ l') (v ++ List.ofFn x) := by
  unfold Holding Below nats at *
  rw [List.map_append, List.map_append, h, h', List.map_ofFn]; rfl
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp
theorem decode_row {sums : Slice U64} {b : U32} (hb : 44 ≤ b.val ∧ b.val ≤ 51) (lt : ∀ v ∈ sums.val, v.val < 2 ^ b.val) (p : Usize)
    (hp : 16384 * p.val + 16384 ≤ sums.val.length) (el : alloc.vec.Vec I64) (hl : el.val.length = 16384) :
    decode_loop0_loop0 ⟨0#usize, ring.N⟩ sums b el p ⦃ r => Ints r.val 16384 fun i =>
      rnd (Moulin.P * (nats sums.val).getD (16384 * p.val + i) 0) (2 ^ b.val) * 13444305554346 % Moulin.P ⦄ := by
  have n := n_val; have := sums.property
  have pB : (2 : ℕ) ^ (b.val - 1) ≤ 2 ^ 50 := Nat.pow_le_pow_right (by omega) (by omega)
  have eB : (2 : ℕ) ^ b.val = 2 * 2 ^ (b.val - 1) := by rw [← pow_succ']; congr 1; omega
  unfold decode_loop0_loop0
  refine cells (fun o : alloc.vec.Vec I64 => o.val) (fun _ => True) (fun i v => v.val =
      rnd (Moulin.P * (nats sums.val).getD (16384 * p.val + i) 0) (2 ^ b.val) * 13444305554346 % Moulin.P) _ _ _ el trivial
    (fun i it it' o hi hn _ hl' _ => ?_) (by omega) fun it it' o hn _ h => ?_
  · unfold decode_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    have f : ring.N.val * p.val = 16384 * p.val := by rw [n]
    step as ⟨i1, a1⟩
    step as ⟨i2, a2⟩
    step as ⟨s, hs⟩
    have s1 : s.val < 2 ^ b.val := lt s (hs ▸ List.getElem_mem _)
    have s2 : (nats sums.val).getD (16384 * p.val + i.val) 0 = s.val := by
      rw [← f, ← a1, ← a2, hs]; simp [nats, show i2.val < sums.val.length by omega]
    refine spec_bind Ring.p_spec fun q hq => spec_bind (wide_spec q s) fun w hw => ?_
    rw [hq] at hw
    step as ⟨i6, a6⟩
    step as ⟨i7, a7, _⟩
    have e7 : i7.val = 2 ^ (b.val - 1) := by
      rw [a7, a6, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; simp; clear * - pB; omega
    step as ⟨i8, a8⟩
    step as ⟨i9, a9, _⟩
    rw [Nat.shiftRight_eq_div_pow] at a9
    have l9 : i9.val < 16476570255361 + 1 := by rw [a9]; exact Nat.div_lt_of_lt_mul (by omega)
    have e9 : (i9.val : ℤ) = rnd (Moulin.P * s.val) (2 ^ b.val) := by
      have : (2 : ℤ) ^ b.val = 2 * 2 ^ (b.val - 1) := by exact_mod_cast eB
      rw [rnd, a9, a8, hw, e7, show 2 * ((Moulin.P : ℤ) * s.val) + 2 ^ b.val = 2 * (Moulin.P * s.val + 2 ^ (b.val - 1)) by rw [this]; ring,
        Int.mul_ediv_mul_of_pos _ _ (by norm_num)]
      push_cast; rfl
    step as ⟨r, hr⟩
    have er : r.val = i9.val := hr ▸ cast_down (by omega)
    refine spec_bind field_spec fun F hF => spec_bind (prime_mul hF r MINUS_Q) fun z hz => ?_
    have mq : MINUS_Q.val = 13444305554346 := by unfold MINUS_Q; rfl
    rw [signed_small (by omega), signed_small (by omega), er, e9, mq] at hz
    have := Int.emod_lt_of_pos (rnd (Moulin.P * s.val) (2 ^ b.val) * (13444305554346 : ℕ)) (show (0 : ℤ) < Moulin.P by norm_num)
    have z1 : z.val < 16476570255361 := by rw [← hz] at this; exact_mod_cast this
    step as ⟨_, back, _, t2⟩
    step as ⟨y, hy⟩
    refine ⟨back y, y, rfl, by simp [t2], ?_⟩
    rw [hy, UScalar.hcast_val_eq, s2]
    exact (Int.bmod_eq_of_le (m := 2 ^ 64) (by clear * - z1; omega) (by clear * - z1; omega)).trans hz
  · unfold decode_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1.trans hl, fun i hi => h.2.1 i (by omega) (by omega)⟩
variable [X : Ext]
theorem decodes : Decodes := by
  intro n sums hn' hl lt
  have nv := n_val
  unfold engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.slots decode
  refine spec_bind (product_bits_spec n hn') fun b hb => ?_
  step as ⟨el, _, hel⟩
  step as ⟨m, hm⟩
  have em : m.val = (nats sums.val).length / 16384 := by rw [hm, nv]; simp [nats]
  have em' : 16384 * m.val ≤ sums.val.length := by rw [hm, nv]; simpa using Nat.mul_div_le _ _
  unfold decoded decode_loop0
  rw [← em]
  refine index_loop _ (fun k (s : alloc.vec.Vec I64 × alloc.vec.Vec U64) => s.1.val.length = 16384 ∧ s.2.val.length = 16384 * k ∧
      Holding s.2.val (slotted k fun p : Fin 728 => cell (elem 1 (fun i => -Q * rnd (Moulin.P * (nats sums.val).getD i 0) (2 ^ bt n)) p)))
    _ _ _ _ (by simp) ⟨by scalar_tac, rfl, rfl⟩ (fun p it it' ⟨e, o⟩ hp hn ⟨h1, h2, h3⟩ => ?_) fun it it' ⟨e, o⟩ hn h => ?_
  · unfold decode_loop0.body
    simp only [hn, bind_tc_ok, secret_deref]
    dsimp only at *
    refine spec_bind (decode_row (hb.1 ▸ hb.2) (hb.1 ▸ lt) p (by omega) e h1) fun e' he => ?_
    refine spec_bind (slots_spec e'.deref (deref_val e' ▸ he)) fun s hs => ?_
    have ls : s.val.length = 16384 := hs.upto.1
    refine spec_bind (extend_spec' _ (fun _ => rfl) o s.deref (by have := usize_big; simp; omega)) fun o' ho => ?_
    refine (spec_ok _).2 ⟨(e', o'), rfl, he.1, by simp [ho]; omega, ?_⟩
    rw [ho, slotted_succ, deref_val]
    refine holding_more h3 (hs.congr (funext fun c => ?_))
    rw [nth, dif_pos (by omega), cell]
    refine sum_congr rfl fun i hi => congrArg (· * _) ?_
    rw [elem, co_poly_one _ (mem_range.1 hi), hb.1, (ZMod.intCast_eq_intCast_iff _ _ _).2]
    refine (Int.mod_modEq _ _).trans ?_
    rw [mul_comm]
    exact Int.ModEq.mul_right _ (by rw [q_val]; decide)
  · unfold decode_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2.2⟩
end Refine.MoulinBlock.Engine
