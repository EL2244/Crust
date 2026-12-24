import Refine.Aggregate.Proof.Decode.Base
import Refine.Aggregate.Proof.Std
import Rust.AggregateVerify.Funs.TableDecode
open aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec aggregate_verify

def cd (c : coder.Coded) : Cd := ⟨nats c.body.val, c.pos.val, c.offset.val, c.width.val, nats c.probs.val⟩

structure Good (c : coder.Coded) : Prop where
  len : c.probs.val.length = 26112
  le : ∀ p ∈ c.probs.val, p.val ≤ 2048
  done : c.done.val ≤ c.n.val
  out : c.out = none

theorem widen_spec (c : coder.Coded) : coder.Coded.widen c ⦃ r c' => IfOk r fun _ =>
    cd c' = (cd c).refill ∧ c'.probs = c.probs ∧ c'.n = c.n ∧ c'.done = c.done ∧ c'.out = c.out ⦄ := by
  unfold coder.Coded.widen coder.Coded.next
  step as ⟨i, hi⟩
  have hi : i.val = 16777216 := by simp [hi, U32.size, U32.numBits]
  split
  · have : ¬ c.width.val < 16777216 := by scalar_tac
    simp [cd, Cd.refill, this]
  · have hw : c.width.val < 16777216 := by scalar_tac
    by_cases hp : c.pos.val < c.body.val.length
    · have hl := c.body.property
      simp [core.slice.Slice.get, core.slice.index.Usize.get, hp, core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨p, hp1⟩
      step as ⟨y, hy⟩
      step as ⟨w, hw1⟩
      step as ⟨t, ht⟩
      have ht : t.val = 16777216 := by simp [ht, U32.size, U32.numBits]
      step as ⟨o, ho⟩
      rw [ht] at ho
      step as ⟨o1, ho1⟩
      step as ⟨o2, ho2⟩
      have e1 : c.width.val * 256 % 4294967296 = w.val := by omega
      have e2 : c.offset.val * 256 % 4294967296 = o1.val :=
        (Nat.mul_mod_mul_right 256 c.offset.val 16777216).trans (by rw [ho1, ho])
      simp [cd, Cd.refill, hw, nats_getD _ _ hp, e1, e2, ho2, hy, hp1]
    · simp [core.slice.Slice.get, core.slice.index.Usize.get, hp, core.result.Result.Insts.CoreOpsTry.branch]

theorem moved_spec (p : U16) (one : Bool) (h : p.val ≤ 2048) : coder.Coded.moved p one ⦃ q =>
    q.val ≤ 2048 ∧ q.val = if one then p.val - p.val / 32 else p.val + (2048 - p.val) / 32 ⦄ := by
  unfold coder.Coded.moved
  cases one <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> step*

@[step] theorem decide_spec (c : coder.Coded) (a : Usize) (h : Good c) (ha : a.val < 26112) :
    coder.Coded.decide c a ⦃ r c' => IfOk r fun x =>
      Good c' ∧ c'.n = c.n ∧ c'.done = c.done ∧ (cd c).bit a.val = (x.toNat, cd c') ⦄ := by
  unfold coder.Coded.decide
  step with widen_spec as ⟨r, c1, h1⟩
  refine tried h1 fun _ ⟨e1, e2, e3, e4, e5⟩ => ?_
  dsimp only
  have hl : a.val < c1.probs.val.length := by rw [e2, h.len]; exact ha
  have hp : c1.probs.val[a.val].val ≤ 2048 := h.le _ (by rw [← e2]; exact List.getElem_mem _)
  have hr : c1.width.val / 2048 * c1.probs.val[a.val].val ≤ c1.width.val :=
    (Nat.mul_le_mul_left _ hp).trans (Nat.div_mul_le_self _ _)
  have good : ∀ (x : U16) (c2 : coder.Coded), x.val ≤ 2048 → c2.probs.val = c1.probs.val.set a.val x → c2.n = c1.n →
      c2.done = c1.done → c2.out = c1.out → Good c2 := by
    intro x c2 hx q1 q2 q3 q4
    refine ⟨by simp [q1, e2, h.len], fun p hm => ?_, by rw [q2, q3, e3, e4]; exact h.done, by rw [q4, e5, h.out]⟩
    rw [q1] at hm
    rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    · exact h.le p (e2 ▸ hm)
    · exact hx
  step as ⟨p, hp'⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1 : i1.val = c1.probs.val[a.val].val := by simp [hi1, hp']
  have hp2 : p.val = c1.probs.val[a.val].val := by simp [hp']
  step as ⟨lower, hb⟩
  rw [hi, hi1] at hb
  unfold Cd.bit
  rw [← e1]
  split
  · have : ¬ c1.offset.val < lower.val := by scalar_tac
    step as ⟨o, ho⟩
    simp only [ite_true]
    step as ⟨w, hw⟩
    step with moved_spec p true (by omega) as ⟨q, q1, q2⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨good q _ q1 (by simp [hback]) rfl rfl rfl, e3, e4, ?_⟩
    simp [Cd.pick, cd, nats_getD _ _ hl, ← hb, this, hback, nats_set, ho, hw, q2, hp2]
  · have : c1.offset.val < lower.val := by scalar_tac
    step as ⟨o, ho⟩
    simp only [Bool.false_eq_true, ite_false, bind_tc_ok]
    step with moved_spec p false (by omega) as ⟨q, q1, q2⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨good q _ q1 (by simp [hback]) rfl rfl rfl, e3, e4, ?_⟩
    simp [Cd.pick, cd, nats_getD _ _ hl, ← hb, this, hback, nats_set, ho, q2, hp2]

/-- The walk of `bitStep`, with the node at depth j held as 2 ^ j and the bits so far. -/
def depthStep (base j : ℕ) (t : ℕ × Cd) : ℕ × Cd :=
  let r := t.2.bit (base + 2 ^ j + t.1)
  (2 * t.1 + r.1, r.2)

theorem iter_depthStep (base : ℕ) : ∀ n j b s, iter (bitStep base) n j (2 ^ j + b, s) =
    (2 ^ (j + n) + (iter (depthStep base) n j (b, s)).1, (iter (depthStep base) n j (b, s)).2)
  | 0, _, _, _ => rfl
  | n + 1, j, b, s => by
    have e : bitStep base j (2 ^ j + b, s) = (2 ^ (j + 1) + (depthStep base j (b, s)).1, (depthStep base j (b, s)).2) := by
      simp only [bitStep, depthStep, Nat.add_assoc]; congr 1; omega
    rw [iter, iter, e, iter_depthStep base n, Nat.add_assoc, Nat.add_comm 1 n]

abbrev CS := coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc

theorem byte_spec (c : coder.Coded) (ch k : Usize) (h : Good c) :
    coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte c ch k ⦃ r c' => IfOk r fun x =>
      Good c' ∧ (cd c).byte ch.val k.val = (x.val, cd c') ⦄ := by
  unfold coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte
  split
  · simp
  split
  · simp
  rename_i h1 h2
  have h2 : ch.val < 34 := by simp [coder.CHANNELS] at h2; scalar_tac
  step as ⟨i, hi⟩
  have hm : ∃ i1 : Usize, core.cmp.Ord.min.trait_default core.cmp.OrdUsize k 2#usize = ok i1 ∧ i1.val = min k.val 2 := by
    simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body]
    simp only [liftFun2, bind_tc_ok]
    by_cases h : 2 < k.val <;> simp [h, core.cmp.impls.PartialOrdUsize.lt] <;> omega
  obtain ⟨i1, e, hi1⟩ := hm
  simp only [e, bind_tc_ok]
  step as ⟨ctx, hc⟩
  unfold coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte_loop
  refine iter_loop (fun s : coder.Coded × U8 => (s.2.val, cd s.1)) (depthStep (256 * ctx.val))
    (fun j s => Good s.1 ∧ s.1.done.val < s.1.n.val ∧ s.2.val < 2 ^ j) (by simp)
    ⟨h, by scalar_tac, by simp⟩ ?_ ?_
  · rintro j it it' ⟨c1, b⟩ - hj e ⟨g, d, m⟩
    unfold coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte_loop.body
    simp only [e, bind_tc_ok] at *
    have top : 2 ^ j.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by scalar_tac)
    have : j.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> scalar_tac
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    have ha2 : a2.val = 2 ^ j.val := by
      rw [ha2, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨a3, ha3⟩
    step as ⟨a4, ha4⟩
    have ha4 : a4.val = b.val := by simp [ha4]
    step as ⟨a5, ha5⟩
    step as ⟨r, c2, hr⟩
    refine tried hr fun x ⟨g2, n2, d2, hx⟩ => ?_
    dsimp only
    step as ⟨b2, hb2⟩
    step as ⟨y, hy⟩
    have hy : y.val = x.toNat := by cases x <;> simp [hy]
    have := x.toNat_le
    step as ⟨b', hb'⟩
    refine ⟨g2, by rw [n2, d2]; exact d, by omega, ?_⟩
    rw [ha5, ha3, ha1, ha2, ha4] at hx
    simp [depthStep, hx, hb', hb2, hy]
  · rintro it ⟨c1, b⟩ e ⟨g, d, -⟩ hit
    unfold coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte_loop.body
    simp only [e, bind_tc_ok] at *
    step as ⟨a1, ha1⟩
    simp only [g.out, spec_ok]
    refine ⟨_, rfl, ⟨g.len, g.le, by dsimp only; omega, rfl⟩, ?_⟩
    have walk := iter_depthStep (256 * ctx.val) 8 0 0 (cd c)
    simp at hit walk
    have : b.val < 256 := by scalar_tac
    simp only [Cd.byte, ← hi, ← hi1, ← hc, walk, ← hit]
    simp [cd, Nat.mod_eq_of_lt this]

theorem v_loop_spec {S σ : Type} (I : coder.Src S) (G : S → Prop) (ab : S → σ) (byte : σ → ℕ → ℕ → ℕ × σ)
    (hb : ∀ s ch k, G s → I.byte s ch k ⦃ r s' => IfOk r fun x => G s' ∧ byte (ab s) ch.val k.val = (x.val, ab s') ⦄)
    (ch : Usize) (rd : coder.Rd S) (h : G rd.s) :
    coder.Rd.v I rd ch ⦃ r rd' => IfOk r fun x => G rd'.s ∧ varint byte ch.val 10 0 0 (ab rd.s) = (x.val, ab rd'.s) ⦄ := by
  unfold coder.Rd.v
  suffices hl : coder.Rd.v_loop I rd ch 0#u64 0#usize ⦃ r s' => IfOk r fun x =>
      G s' ∧ varint byte ch.val 10 0 0 (ab rd.s) = (x.val, ab s') ⦄ by
    step with hl as ⟨r, s', h⟩
    exact h
  unfold coder.Rd.v_loop
  refine loop.spec_decr_nat (fun x => 10 - x.2.2.val) (fun x => G x.1.s ∧ x.2.2.val ≤ 9 ∧
    varint byte ch.val 10 0 0 (ab rd.s) = varint byte ch.val (10 - x.2.2.val) x.2.2.val x.2.1.val (ab x.1.s)) _ _ _ ?_
    ⟨h, by simp, by simp⟩
  rintro ⟨s, x, k⟩ ⟨g, hk, e⟩
  dsimp only at g hk e ⊢
  unfold coder.Rd.v_loop.body
  step with hb as ⟨r, t, hr⟩
  refine tried hr fun c ⟨g2, hc⟩ => ?_
  dsimp only
  obtain ⟨n, hn⟩ : ∃ n, 10 - k.val = n + 1 := ⟨9 - k.val, by omega⟩
  rw [hn] at e
  conv at e => rhs; rw [varint, hc]
  dsimp only at e
  have hc8 : c.val < 256 := by scalar_tac
  have low : c.val &&& 127 = c.val % 128 := Nat.and_two_pow_sub_one_eq_mod c.val 7
  have top : ∀ y < 256, (y &&& 128 = 0 ↔ y < 128) := by decide +kernel
  have top := top _ hc8
  step as ⟨i, hi⟩
  step as ⟨part, hpart⟩
  have hp : part.val = c.val % 128 := by simp [hpart, hi, low]
  rw [← ite_and]
  split
  · simp
  · rename_i h9
    have h9 : k.val = 9 → c.val ≤ 1 := fun h => by
      by_contra hh; exact h9 ⟨by scalar_tac, by scalar_tac⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨x1, hx⟩
    step as ⟨i3, h3⟩
    have hx : x1.val = x.val ||| c.val % 128 * 2 ^ (7 * k.val) % 2 ^ 64 := by
      simp [hx, h2, h1, hp, Nat.shiftLeft_eq, U64.size, U64.numBits]
    have h3 : i3.val = c.val &&& 128 := by simp [h3]
    split
    · rename_i h0
      have : c.val < 128 := top.1 (by rw [← h3, h0]; rfl)
      simp [g2, e, this, hx]
    · rename_i h0
      have : ¬ c.val < 128 := fun hh => h0 (by have := top.2 hh; scalar_tac)
      step as ⟨k1, hk1⟩
      rw [if_neg this] at e
      refine ⟨g2, by omega, ?_, by omega⟩
      rw [e, hk1, hx]; congr 1; omega

@[step] theorem v_spec (rd : coder.Rd coder.Coded) (ch : Usize) (h : Good rd.s) :
    coder.Rd.v CS rd ch ⦃ r rd' => IfOk r fun x => Good rd'.s ∧ v ch.val (cd rd.s) = (x.val, cd rd'.s) ⦄ :=
  v_loop_spec CS Good cd Cd.byte (fun s ch k g => byte_spec s ch k g) ch rd h

@[step] theorem z_spec (rd : coder.Rd coder.Coded) (ch : Usize) (h : Good rd.s) :
    coder.Rd.z CS rd ch ⦃ r rd' => IfOk r fun x => Good rd'.s ∧ z ch.val (cd rd.s) = (x.val, cd rd'.s) ⦄ := by
  unfold coder.Rd.z
  step as ⟨r, rd1, hr⟩
  refine tried hr fun x ⟨g, e⟩ => ?_
  dsimp only
  step as ⟨i, hi⟩
  have hi : i.val = x.val / 2 := by simp [hi, Nat.shiftRight_eq_div_pow]
  step as ⟨half, hh⟩
  have hh : half.val = (x.val / 2 : ℕ) := by
    rw [hh, UScalar.hcast_val_eq, hi]; exact Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)
  step as ⟨i1, h1⟩
  have h1 : i1.val = x.val % 2 := by simp [h1, Nat.and_one_is_mod]
  split
  · have : x.val % 2 = 0 := by scalar_tac
    simp [g, z, e, this, hh]
  · have : ¬ x.val % 2 = 0 := by scalar_tac
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    simp [g, z, e, this, h3, h2, hh]

@[step] theorem ix_spec (x : U64) : ix x ⦃ r => IfOk r fun y => y.val = x.val ⦄ := by
  unfold ix
  step as ⟨i, hi⟩
  split
  · simp
  · step as ⟨j, hj⟩
    have : i.val = Usize.max := by simp [hi]
    rw [hj]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

@[step] theorem u32_spec (rd : coder.Rd coder.Coded) (ch : Usize) (h : Good rd.s) :
    coder.Rd.u32 CS rd ch ⦃ r rd' => IfOk r fun x => Good rd'.s ∧ v ch.val (cd rd.s) = (x.val, cd rd'.s) ⦄ := by
  unfold coder.Rd.u32
  step as ⟨r, rd1, hr⟩
  refine tried hr fun x ⟨g, e⟩ => ?_
  dsimp only
  step as ⟨i, hi⟩
  split
  · simp
  · step as ⟨j, hj⟩
    have : i.val = U32.max := by simp [hi, U32.max_eq, U32.rMax]
    have : j.val = x.val := by rw [hj]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    simp [g, e, this]

@[step] theorem left_spec (c : coder.Coded) (h : Good c) :
    coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.left c ⦃ _ => True ⦄ := by
  unfold coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.left
  have := h.done
  step

@[step] theorem count_spec (rd : coder.Rd coder.Coded) (ch : Usize) (h : Good rd.s) :
    coder.Rd.count CS rd ch ⦃ r rd' => IfOk r fun x => Good rd'.s ∧ v ch.val (cd rd.s) = (x.val, cd rd'.s) ⦄ := by
  unfold coder.Rd.count
  step as ⟨r, rd1, hr⟩
  refine tried hr fun x ⟨g, e⟩ => ?_
  dsimp only
  step as ⟨i, hi⟩
  step as ⟨i1⟩
  step as ⟨i2, h2⟩
  split
  · simp
  · step as ⟨r1, h1⟩
    exact h1.mono fun y hy => ⟨g, by rw [e, hy]⟩

@[step] theorem spend_spec (left : U64) (n : Usize) :
    spend left n ⦃ r left' => IfOk r fun _ => left'.val + n.val = left.val ⦄ := by
  unfold spend
  step as ⟨i, hi⟩
  have : i.val = n.val := by simp [hi]
  split
  · simp
  · step as ⟨j, hj⟩
    have : j.val = n.val := by simp [hj]
    step as ⟨l, hl⟩
    simp only [ifOk_ok]; scalar_tac

end Refine.Aggregate.Load.Dec
