import Refine.GlazeLasting.Proof.Streams.Stream
import Refine.GlazeLasting.Proof.Lanes.Words
/-! # Uniform draws, bytes, and integers modulo P -/
noncomputable section
namespace Refine.GlazeLasting.Streams
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Mldsa (Gives read)
open Glaze (F Runs draws)
open Glaze.Argument (sample)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open MoulinUnaided.Ring (big)
open Coin (Has)

theorem draws_new' (secret sid : Std.Array U8 64#usize) : draws.Draws.new secret sid ⦃ r => DrawsIs r (Draws.key (bytes secret.val) (bytes sid.val)) ⦄ := by
  unfold draws.Draws.new
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  simp only [Coin.secret_new, Coin.secret_deref_mut, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine spec_bind (Glaze.draw_new_spec (spells _ (by simp)) _ (by simp)) fun d hd => ?_
  have e : v.slice.length = 64 := by show v.val.length = 64; rw [hv.1]; simp
  step with Glaze.fill_spec d v.slice hd as ⟨d', y, h1, h2, _⟩
  rw [e] at h2
  exact ⟨by simpa [Glaze.text, Draws.key, Glaze.digest, parts] using h2, by simp [Draws.key, Glaze.digest, Mldsa.read]⟩
theorem uniform_p' {d key s l} (k count : Usize) (hd : DrawsIs d key) (hs : Spells s l) :
    Runs (d.uniform_p s k count) (drawsP (Draws.stream key l k.val) count.val) fun r y => Holding r.val y ∧ y.length = count.val := by
  unfold draws.Draws.uniform_p drawsP
  refine Glaze.Runs.step (spec_mono (Draws.stream_spec k hd hs) fun t ht => ?_)
  refine Glaze.Runs.step (spec_mono (Coin.zeros_spec count) fun z hz => ?_)
  simp only [Coin.secret_new, bind_tc_ok]
  generalize Draws.stream key l k.val = f at *
  have key : Runs (draws.Draws.uniform_p_loop ⟨0#usize, count⟩ t z) (draws (sample f) count.val 0) fun r y => Holding r.val y.1 ∧ y.1.length = count.val := by
    unfold draws.Draws.uniform_p_loop
    refine Glaze.Runs.draws_loop _ _ (fun xs j (x : mldsa.keccak.Stream × alloc.vec.Vec U64) => Gives x.1 f j ∧ Has x.2.val count.val (xs.getD · 0)) _ count _ 0
      ⟨ht, hz.congr (by simp)⟩ ?_ ?_
    · rintro i it it' ⟨s1, out⟩ xs j hi e len ⟨g, ho⟩
      dsimp only at g ho
      simp only [draws.Draws.uniform_p_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Coin.secret_deref_mut]
      rw [← Option.map_id' (x := sample f j)]
      refine Glaze.Runs.map (Lanes.draw_p_runs s1 g) ?_
      · rintro ⟨w, s2⟩ q - ⟨c, g'⟩
        have := ho.1
        simp only [Std.uncurry_apply_pair]
        step as ⟨_, back, _, hb⟩
        refine ⟨_, rfl, g', ?_⟩
        rw [hb, alloc.vec.Vec.set_val_eq]
        refine (ho.set i.val c).congr fun x _ => ?_
        rcases lt_trichotomy x i.val with r | rfl | r
        · rw [Function.update_of_ne r.ne, List.getD_append _ _ _ _ (by omega)]
        · rw [Function.update_self, List.getD_append_right _ _ _ _ (by omega)]; simp [len]
        · rw [Function.update_of_ne r.ne', List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
    · rintro it it' ⟨s1, out⟩ xs j e len ⟨-, ho⟩
      simp only [draws.Draws.uniform_p_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, ho.holding len fun i hi => by rw [getElem!_pos xs i (by omega), List.getD_eq_getElem _ _ (by omega)], len⟩
  cases e : draws (sample f) count.val 0 <;> rw [e] at key <;> exact key
theorem uniform_q' [I : Arith.Laws] {d key s l} (k count : Usize) (hd : DrawsIs d key) (hs : Spells s l) :
    Runs (d.uniform_q s k count) (drawsQ (Draws.stream key l k.val) count.val) fun r y => AreZ r.val y ∧ y.length = count.val := by
  unfold draws.Draws.uniform_q drawsQ
  refine Glaze.Runs.step (spec_mono (Draws.stream_spec k hd hs) fun t ht => ?_)
  refine Glaze.Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => ?_)
  simp only [Coin.secret_new, Coin.secret_deref_mut, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  have e : z.slice.length = count.val := by show z.val.length = _; rw [hz.1]; simp
  refine Glaze.Runs.map (e ▸ I.fill t z.slice ht) ?_
  rintro ⟨s1, out⟩ y hy ⟨h, -⟩
  exact (spec_ok _).2 ⟨h, Glaze.draws_length hy⟩
theorem bytes' {d key s l} (k : Usize) (out : Slice U8) (hd : DrawsIs d key) (hs : Spells s l) :
    d.bytes s k out ⦃ r => r.length = out.length ∧ bytes r.val = read (Draws.stream key l k.val) 0 out.length ⦄ := by
  unfold draws.Draws.bytes
  step with Draws.stream_spec k hd hs as ⟨t, ht⟩
  step with Mldsa.squeeze_spec t out ht as ⟨_, y, h1, h2, _⟩
  exact ⟨h1, h2⟩

theorem word_spec : draws.WORD ⦃ r => Word r (2 ^ 64 : F) ⦄ := by
  unfold draws.WORD
  rw [Refine.Moulin.P_eq]
  step as ⟨i, hi⟩
  have e : i.val = 2 ^ 64 := by rw [hi]; simp [U128.size, U128.numBits]
  simp only [lift, bind_tc_ok]
  have c : (UScalar.cast .U128 16476570255361#u64).val = 16476570255361 := by decide
  step as ⟨j, hj⟩
  rw [e, c] at hj
  refine (spec_ok _).2 ?_
  show (UScalar.cast .U64 j).val = _
  rw [UScalar.cast_val_eq, hj]
  decide +kernel
theorem mod_p' (x) : draws.mod_p x ⦃ r => Word r (big x : F) ⦄ := by
  obtain ⟨a, b, c, rfl⟩ := MoulinUnaided.Ring.three x
  unfold draws.mod_p
  step as ⟨i, hi⟩; step with MoulinUnaided.fp_reduce as ⟨f, hf⟩; step with word_spec as ⟨w, hw⟩
  simp only [MoulinUnaided.fp_value, bind_tc_ok]
  step with MoulinUnaided.Ring.sign_spec as ⟨m, hm⟩
  simp only [core.hint.black_box, lift, bind_tc_ok, moulin_core.field.Fp.residue]
  have big3 := MoulinUnaided.Ring.big_three a b c
  have := MoulinUnaided.Ring.lt64 a; have := MoulinUnaided.Ring.lt64 b; have := MoulinUnaided.Ring.lt64 c
  have hu : Word (w &&& m) (if c.val < 2 ^ 63 then 0 else 2 ^ 64 : F) := by
    split
    · rename_i q; rw [if_pos q] at big3; exact (MoulinUnaided.Ring.zero_and (hm.2 (by omega)) w).trans ZMod.val_zero.symm
    · rename_i q; rw [if_neg q] at big3; exact (MoulinUnaided.Ring.ones_and (hm.1 (by omega)) w).trans hw
  step with MoulinUnaided.fp_sub hf hu as ⟨t, ht⟩; step with word_spec as ⟨w1, hw1⟩; step with MoulinUnaided.fp_mul ht hw1 as ⟨u, hu'⟩
  step as ⟨j, hj⟩; step with MoulinUnaided.fp_reduce as ⟨f5, h5⟩; step with MoulinUnaided.fp_add hu' h5 as ⟨f6, h6⟩
  step with word_spec as ⟨w2, hw2⟩; step with MoulinUnaided.fp_mul h6 hw2 as ⟨f8, h8⟩
  step as ⟨k, hk⟩; step with MoulinUnaided.fp_reduce as ⟨f9, h9⟩
  refine spec_mono (MoulinUnaided.fp_add h8 h9) fun r hr => Coin.Word.congr hr ?_
  rw [big3, show i = c from hi, show j = b from hj, show k = a from hk]
  generalize hT : (2 ^ 64 : F) = T
  have e (n : ℕ) : (((2 : ℤ) ^ (64 * n) : ℤ) : F) = T ^ n := by rw [← hT, ← pow_mul]; push_cast; rfl
  have e1 := e 1; have e2 := e 2; have e3 := e 3
  simp only [Nat.reduceMul] at e1 e2 e3
  split <;> simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, e1, e2, e3, Int.cast_natCast, Int.cast_zero] <;> ring
theorem near' {y} {v : F} (x) (hy : Word y v) (hx : |big x| < 2 ^ 190) : draws.near x y ⦃ r => big r = Draws.near (big x) v ⦄ := by
  unfold draws.near Draws.near
  step with mod_p' as ⟨f, hf⟩; step with MoulinUnaided.fp_sub hy hf as ⟨g, hg⟩; step with MoulinUnaided.fp_centred hg as ⟨i, hi⟩
  step with MoulinUnaided.Ring.from_i64_spec as ⟨j, hj⟩
  refine spec_mono (MoulinUnaided.Ring.big_add x j) fun r hr => ?_
  have : |i.val| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> scalar_tac
  rw [hr, hj, MoulinUnaided.Ring.wrap_eq (by rw [abs_lt] at *; rw [abs_le] at this; omega), hi]

end Refine.GlazeLasting.Streams
