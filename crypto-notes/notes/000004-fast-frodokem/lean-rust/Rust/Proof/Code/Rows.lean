import Rust.Proof.Code.Bytes
import Rust.Proof.Code.Kernels
import Rust.Proof.Code.Sha3
import Rust.Proof.Code.Lend
import Rust.Proof.Math.AtRows

/-! The functions of frodo::rows meet their Verus contracts. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

macro "sc" : tactic => `(tactic| all_goals (try scalar_tac))

@[step] theorem frodo.rows.lead_spec (form : fastfrodo.kernels.frodo.Form) (n : Std.Usize)
    (h1 : valid_n n.val) :
    fastfrodo.frodo.rows.lead form n ⦃ r =>
      r.val = spec_lead form n.val ⦄ := by
  unfold fastfrodo.frodo.rows.lead
  cases form <;> simp only [spec_lead] <;> step* <;> grind

@[step] theorem frodo.rows.lanes_spec (form : fastfrodo.kernels.frodo.Form)  :
    fastfrodo.frodo.rows.lanes form ⦃ r =>
      r.val = spec_lanes form ⦄ := by
  unfold fastfrodo.frodo.rows.lanes
  rcases form with ⟨a, r, s, p, b⟩ | ⟨l, s⟩ <;> cases s <;>
    simp [fastfrodo.kernels.frodo.Runs.get, spec_lanes, shake_lanes, squeeze_lanes, vShakeRows, vSqueeze]

@[step] theorem frodo.rows.batch_spec (form : fastfrodo.kernels.frodo.Form)  :
    fastfrodo.frodo.rows.batch form ⦃ r =>
      r.val = spec_batch form ⦄ := by
  unfold fastfrodo.frodo.rows.batch
  rcases form with ⟨a, r, s, p, b⟩ | ⟨l, s⟩
  · cases r <;> cases s <;> simp [fastfrodo.kernels.frodo.Runs.get, fastfrodo.frodo.rows.lanes, spec_batch,
      spec_lanes, shake_lanes, vShakeRows, vRowsForm]
  · cases s <;> simp [fastfrodo.kernels.frodo.Runs.get, spec_batch, vSqueeze]

@[step] theorem frodo.rows.blocks_spec (n : Std.Usize)  :
    fastfrodo.frodo.rows.blocks n ⦃ r =>
      r.val = spec_blocks n.val ⦄ := by
  unfold fastfrodo.frodo.rows.blocks spec_blocks
  step*

@[step] theorem frodo.rows.stride_spec (form : fastfrodo.kernels.frodo.Form) (n : Std.Usize)  :
    fastfrodo.frodo.rows.stride form n ⦃ r =>
      r.val = spec_stride form n.val ⦄ := by
  unfold fastfrodo.frodo.rows.stride
  have : fastfrodo.sha3.RATE_128.val = 168 := by simp [global_simps]
  cases form <;> simp only [spec_stride] <;> step*
  all_goals grind [spec_blocks]

@[step] theorem frodo.rows.scratch_len_spec (form : fastfrodo.kernels.frodo.Form) (n : Std.Usize)
    (h1 : valid_n n.val) :
    fastfrodo.frodo.rows.scratch_len form n ⦃ r =>
      r.val = rows_spec_scratch_len form n.val ∧
      r.val ≤ 131072 ⦄ := by
  unfold fastfrodo.frodo.rows.scratch_len rows_spec_scratch_len
  have h := lemma_shape form n.val h1
  have hl : spec_lead form n.val ≤ 43264 := by cases form <;> simp only [spec_lead] <;> grind
  step*
  all_goals (simp only [*] at *; scalar_tac)

@[step] theorem frodo.rows.start_rows_loop0_loop0_spec (s : Aeneas.Std.Slice Std.U64) (l : Std.Usize)
    (h1 : s.length = 25) (h2 : l.val = 3) :
    fastfrodo.frodo.rows.start_rows_loop0_loop0 s l ⦃ w =>
      w.length = 25 ∧ ∀ t : Int, 3 ≤ t ∧ t < 25 → Seq.index (by64 w.val) t = 0#64 ⦄ := by
  unfold fastfrodo.frodo.rows.start_rows_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, l) => 25 - l.val)
    (inv := fun (w, l) => w.length = 25 ∧ 3 ≤ l.val ∧ l.val ≤ 25 ∧
      ∀ t : Int, 3 ≤ t ∧ t < l.val → Seq.index (by64 w.val) t = 0#64) _ _ _ _ ⟨h1, by omega, by omega, by omega⟩
  rintro ⟨w, l⟩ ⟨h1, h2, h3, h4⟩
  unfold fastfrodo.frodo.rows.start_rows_loop0_loop0.body
  step*
  refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, fun t t0 t1 => ?_, by scalar_tac⟩
  rw [s1_post, Slice.set_val_eq, by64_set]
  have hw : Seq.len (by64 w.val) = 25 := by simp [h1]
  by_cases e : t = l.val
  · rw [e]; exact Seq.index_update_same _ _ (by omega) (by scalar_tac)
  · rw [Seq.index_update_ne _ _ e]; exact h4 t (by scalar_tac)

theorem started_row (seed : Seq u8) (x : Seq u64) (i : u64) (h0 : Seq.len seed = 16) (h1 : i.toNat < 65536)
    (h2 : Seq.len x = 25) (h3 : ∀ t : Int, 3 ≤ t → t < 25 → Seq.index x t = 0#64) :
    Seq.update (Seq.update (Seq.update (Seq.update x 0 (le64_at seed 0 <<< 16 ||| i)) 1 (le64_at seed 6)) 2
      (le64_at seed 8 >>> 48 ||| 0x1f#64 <<< 16)) 20 0x8000000000000000#64 = row_state seed i.toNat := by
  generalize e0 : le64_at seed 0 <<< 16 ||| i = a
  generalize e1 : le64_at seed 6 = b
  generalize e2 : le64_at seed 8 >>> 48 ||| 0x1f#64 <<< 16 = c
  refine lemma_row_state seed i _ h0 h1 (by grind) ?_ ?_ ?_ (by grind) ?_
  · rw [e0]; clear e0 e1 e2; grind
  · rw [e1]; clear e0 e1 e2; grind
  · rw [e2]; clear e0 e1 e2; grind
  · intro l hl
    rw [Seq.index_update_ne _ _ (by omega), Seq.index_update_ne _ _ (by omega), Seq.index_update_ne _ _ (by omega),
      Seq.index_update_ne _ _ (by omega), h3 l hl.1 hl.2.1]; rfl

theorem groups_kept (a x w : Seq u64) (r : Nat) (ha : Seq.len a = 100) (hw : Seq.len w = 100) (hx : Seq.len x = 25) (hr : r < 4)
    (w3 : ∀ t : Int, 0 ≤ t ∧ t < (25 * r : Nat) → Seq.index w t = Seq.index a t)
    (w4 : ∀ t : Int, 0 ≤ t ∧ t < (25 : Nat) → Seq.index w ((25 * r : Nat) + t) = Seq.index x t) :
    group w r = x ∧ ∀ q : Int, 0 ≤ q → q < r → group w q = group a q := by
  have hL : LANES.toNat = 25 := rfl
  refine ⟨?_, fun q q0 q1 => ?_⟩ <;> unfold group <;> apply Seq.ext <;> grind

theorem frodo.rows.start_rows_loop0_spec (states : Aeneas.Std.Array Std.U64 100#usize) (first count : Std.Usize)
    (low middle high : Std.U64) (r : Std.Usize) (seed : Seq u8) (h0 : Seq.len seed = 16)
    (h1 : count.val ≤ 4) (h2 : first.val + count.val ≤ 65536) (h3 : low.bv = le64_at seed 0)
    (h4 : middle.bv = le64_at seed 6) (h5 : high.bv = le64_at seed 8 >>> 48 ||| 0x1f#64 <<< 16)
    (h6 : r.val = 0) :
    fastfrodo.frodo.rows.start_rows_loop0 states first count low middle high r ⦃ w =>
      ∀ q : Int, 0 ≤ q ∧ q < count.val → group (by64 w.val) q = row_state seed (first.val + q) ⦄ := by
  unfold fastfrodo.frodo.rows.start_rows_loop0
  apply loop.spec_decr_nat (measure := fun (_, r) => count.val - r.val)
    (inv := fun (w, r) => r.val ≤ count.val ∧
      ∀ q : Int, 0 ≤ q ∧ q < r.val → group (by64 w.val) q = row_state seed (first.val + q)) _ _ _ _ ⟨by omega, by omega⟩
  rintro ⟨w, r⟩ ⟨h6, h7⟩
  unfold fastfrodo.frodo.rows.start_rows_loop0.body
  have hw : w.val.length = 100 := by simp
  step*
  sc
  · have hl : s.length = 100 := by scalar_tac
    have l9 : s9.length = 25 := by scalar_tac
    have hv := window_val (x := s9) (k := 25) (by scalar_tac) s1_post2 s1_post3 s1_post4 s3_post3 s3_post4 l9
    obtain ⟨w1, -, w3, w4, -⟩ := window64 (by scalar_tac) l9 hv
    have e3 : i3.val = first.val + r.val := by rw [i3_post]; scalar_tac
    have e4 : i4.bv = le64_at seed 0 <<< 16 ||| i3.bv := by rw [← h3, ← i1_post1]; exact i4_post1
    have e9 : by64 s9.val = row_state seed i3.val := by
      change _ = row_state seed i3.bv.toNat
      rw [← started_row seed (by64 s5.val) i3.bv h0 (show i3.val < _ by scalar_tac) (by scalar_tac) s5_post1, ← e4, ← h4, ← h5]
      simp only [s9_post, s8_post, s7_post, s6_post, Slice.set_val_eq, by64_set]; rfl
    have ea : (to_slice_mut_back (split_at_mut_back (s1, split_at_mut_back1 (s9, s4)))).val =
        (split_at_mut_back (s1, split_at_mut_back1 (s9, s4))).val := by
      rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by scalar_tac)]
    rw [s_post] at w1 w3
    rw [i_post] at w3 w4
    obtain ⟨g1, g2⟩ := groups_kept _ _ _ r.val (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac) w3 w4
    refine ⟨by scalar_tac, fun q q0 q1 => ?_, by scalar_tac⟩
    rw [ea]
    by_cases hq : q < r.val
    · rw [g2 q q0 hq, h7 q ⟨q0, hq⟩]
    · have : q = r.val := by scalar_tac
      rw [this, g1, e9, e3]; simp

@[step] theorem frodo.rows.start_rows_spec (states : Aeneas.Std.Array Std.U64 100#usize) (seed : Aeneas.Std.Array Std.U8 16#usize) (first : Std.Usize) (count : Std.Usize)
    (h1 : count.val ≤ 4)
    (h2 : (first.val : Int) + (count.val : Int) ≤ 65536) :
    fastfrodo.frodo.rows.start_rows states seed first count ⦃ states' =>
      (∀ (r : Int), 0 ≤ r ∧ r < (count.val : Int) → group (by64 states'.val) r = row_state (by8 seed.val) ((first.val : Int) + r)) ⦄ := by
  unfold fastfrodo.frodo.rows.start_rows
  have e2 : (core.convert.num.FromU64U8.from fastfrodo.sha3.SHAKE_PAD).bv = 0x1f#64 := by
    unfold fastfrodo.sha3.SHAKE_PAD; rfl
  have h0 : Seq.len (by8 seed.val) = 16 := by simp
  step*
  sc
  simp only [lift, bind_tc_ok]
  step
  have a1 : s.val = seed.val := by rw [s_post]; simp
  have a2 : s1.val = seed.val := by rw [s1_post]; simp
  have a3 : s2.val = seed.val := by rw [s2_post]; simp
  rw [a1] at low_post; rw [a2] at middle_post; rw [a3] at i_post
  apply WP.spec_mono (frodo.rows.start_rows_loop0_spec states first count low middle _ _ (by8 seed.val) h0 h1 (by omega)
    low_post middle_post ?_ rfl) fun w hw q q0 q1 => hw q ⟨q0, q1⟩
  have q1 : i1.bv = le64_at (by8 seed.val) 8 >>> 48 := i1_post1.trans (congrArg (fun x : u64 => x >>> 48) i_post)
  have q3 : i3.bv = 0x1f#64 <<< 16 := i3_post1.trans (congrArg (fun x : u64 => x <<< 16) e2)
  exact congrArg₂ (· ||| ·) q1 q3

@[step] theorem frodo.rows.generate_spec (engine : fastfrodo.frodo.hash.Engine) (out : Aeneas.Std.Slice Std.U8) (stride : Std.Usize) (states : Aeneas.Std.Array Std.U64 100#usize) (seed : Aeneas.Std.Array Std.U8 16#usize) (first : Std.Usize) (blocks : Std.Usize)
    (hc1 : Engine.chosen engine)
    (h1 : 1 ≤ blocks.val ∧ blocks.val ≤ 16)
    (h2 : 168 * (blocks.val : Int) ≤ (stride.val : Int) ∧ stride.val ≤ 4096)
    (h3 : isX86 engine.form = true → 168 * (blocks.val : Int) + 8 ≤ (stride.val : Int))
    (h4 : first.val ≤ 1344)
    (h5 : (Seq.len (by8 out.val) : Int) = (spec_lanes engine.form : Int) * (stride.val : Int)) :
    fastfrodo.frodo.rows.generate engine out stride states seed first blocks ⦃ out' states' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      (∀ (q : Int), 0 ≤ q ∧ q < (spec_lanes engine.form : Int) → Seq.subrange (by8 out'.val) (q * (stride.val : Int)) (q * (stride.val : Int) + 168 * (blocks.val : Int)) = shake128 (row_input (by8 seed.val) ((first.val : Int) + q)) (asNat (168 * (blocks.val : Int)))) ⦄ := by
  unfold fastfrodo.frodo.rows.generate
  obtain ⟨form, perm⟩ := engine
  have hseed : Seq.len (by8 seed.val) = 16 := by simp
  rcases form with ⟨a, r, sh, p, b⟩ | ⟨l, sq⟩ <;> simp only [spec_lanes, isX86] at *
  · have c : Chosen.shake sh := ⟨a, r, p, b, hc1.1.symm⟩
    have : shake_lanes (vShakeRows sh) ≤ 8 := by unfold shake_lanes; split <;> omega
    step*
    · simp only [shake_rows.requires, usz_toNat]; grind
    · simp only [shake_rows.ensures, usz_toNat] at out1_post; grind
  · have c : Chosen.squeeze sq := ⟨l, hc1.1.symm⟩
    have : squeeze_lanes (vSqueeze sq) ≤ 4 := by unfold squeeze_lanes; grind
    have hw (x : Aeneas.Std.Array Std.U64 100#usize) : x.val.length = 100 := by simp
    step*
    all_goals simp only [spec_lanes] at lanes_post
    · scalar_tac
    · scalar_tac
    · scalar_tac
    · scalar_tac
    · simp only [squeeze_rows.requires, usz_toNat]; grind
    · simp only [squeeze_rows.ensures, usz_toNat] at out1_post
      refine ⟨out1_post.1, fun q q0 q1 => ?_⟩
      rw [out1_post.2 q ⟨q0, q1⟩, ← lemma_row_output _ _ _ hseed, ← states1_post q q0 (by omega)]
      congr 1
      have hL : LANES.toNat = 25 := rfl
      have e : s.val = states1.val := by simp [s_post]
      have := hw states1
      rw [used_post2, e, by64_take _ (by omega)]
      unfold group; apply Seq.ext <;> grind

theorem lanes_batch (form : fastfrodo.kernels.frodo.Form) :
    spec_lanes form = 2 ∧ spec_batch form = 16 ∨ spec_lanes form = 3 ∧ spec_batch form = 12 ∨
    spec_lanes form = 4 ∧ spec_batch form % 4 = 0 ∧ spec_batch form ≤ 24 ∨ spec_lanes form = 8 ∧ spec_batch form = 8 := by
  rcases form with ⟨a, r, s, p, b⟩ | ⟨l, s⟩
  · cases r <;> cases s <;> simp [spec_batch, spec_lanes, shake_lanes, vShakeRows, vRowsForm]
  · cases s <;> simp [spec_batch, spec_lanes, squeeze_lanes, vSqueeze]

theorem frodo.rows.fill_loop_spec (f : fastfrodo.kernels.frodo.Form) (p : fastfrodo.sha3.Perm)
    (rows : Aeneas.Std.Slice Std.U8) (states : Aeneas.Std.Array Std.U64 100#usize)
    (seed : Aeneas.Std.Array Std.U8 16#usize) (first count stride blocks lanes r : Std.Usize) (all : Nat)
    (hc : Engine.chosen ⟨f, p⟩) (h1 : first.val + count.val ≤ 1344) (h2 : count.val ≤ all ∧ all ≤ 24)
    (h3 : 1 ≤ blocks.val ∧ blocks.val ≤ 16) (h4 : 168 * blocks.val ≤ stride.val ∧ stride.val ≤ 2752)
    (h5 : rows.length = all * stride.val) (h6 : lanes.val = spec_lanes f)
    (h7 : lanes.val = 2 ∧ all = 16 ∨ lanes.val = 3 ∧ all = 12 ∨ lanes.val = 4 ∧ all % 4 = 0 ∨ lanes.val = 8 ∧ all = 8)
    (h8 : isX86 f = true → 168 * blocks.val + 8 ≤ stride.val) (h9 : r.val = 0) :
    fastfrodo.frodo.rows.fill_loop f p rows states seed first count stride blocks lanes r ⦃ w _ =>
      w.length = rows.length ∧ holds_rows (by8 w.val) stride.val (by8 seed.val) first.val count.val blocks.val ⦄ := by
  unfold fastfrodo.frodo.rows.fill_loop
  apply loop.spec_decr_nat (measure := fun (_, _, r) => all - r.val)
    (inv := fun (w, _, r) => w.length = rows.length ∧ r.val ≤ all ∧ r.val % lanes.val = 0 ∧
      holds_rows (by8 w.val) stride.val (by8 seed.val) first.val r.val blocks.val) _ _ _ _
    ⟨rfl, by omega, by simp [h9], by rw [h9]; exact lemma_no_rows _ _ _ _ _⟩
  rintro ⟨w, st, r⟩ ⟨j1, j2, j3, j4⟩
  unfold fastfrodo.frodo.rows.fill_loop.body
  by_cases hr : r < count
  · have hr' : r.val < count.val := hr
    have b1 : r.val + lanes.val ≤ all ∧ (r.val + lanes.val) % lanes.val = 0 ∧ 0 < lanes.val := by
      rcases h7 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at j3 ⊢ <;> omega
    have b2 : r.val * stride.val + lanes.val * stride.val ≤ all * stride.val := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ b1.1
    have b3 : all * stride.val ≤ 24 * 2752 := Nat.mul_le_mul h2.2 h4.2
    simp only [hr, ↓reduceIte]
    step*
    sc
    · have l2 : out2.length = i1.val := by scalar_tac
      have hv := window_val (x := out2) (by scalar_tac) s_post2 s_post3 s_post4 out1_post3 out1_post4 l2
      obtain ⟨w1, -, w3, w4, w5⟩ := window8 (by scalar_tac) l2 hv
      refine ⟨by scalar_tac, by scalar_tac, by rw [r1_post]; exact b1.2.1, ?_, by scalar_tac⟩
      rw [r1_post]
      refine lemma_more_rows (by8 w.val) (by8 out2.val) _ _ _ _ _ _ _ j4 h4.1 (by scalar_tac) (by scalar_tac) (by scalar_tac)
        (by rw [← i_post]; exact w3) (by rw [← i_post]; intro t ht; exact w4 t (by scalar_tac))
        (by intro t ht; exact w5 t (by scalar_tac)) ?_
      intro q hq
      have := out2_post1 q hq.1 (by omega)
      rw [i2_post] at this
      have e : asNat (168 * (blocks.val : Int)) = 168 * blocks.val := by rw [asNat_of_nonneg (by omega)]; omega
      rw [e] at this; push_cast at this ⊢; exact this
  · simp only [hr, ↓reduceIte, WP.spec_ok]
    exact ⟨j1, lemma_fewer_rows _ _ _ _ _ _ _ j4 (by scalar_tac)⟩

@[step] theorem frodo.rows.fill_spec (engine : fastfrodo.frodo.hash.Engine) (rows : Aeneas.Std.Slice Std.U8) (states : Aeneas.Std.Array Std.U64 100#usize) (seed : Aeneas.Std.Array Std.U8 16#usize) (n : Std.Usize) (first : Std.Usize) (count : Std.Usize)
    (hc1 : Engine.chosen engine)
    (h1 : valid_n n.val)
    (h2 : (first.val : Int) + (count.val : Int) ≤ (n.val : Int))
    (h3 : count.val ≤ spec_batch engine.form)
    (h4 : Seq.len (by8 rows.val) = spec_batch engine.form * spec_stride engine.form n.val) :
    fastfrodo.frodo.rows.fill engine rows states seed n first count ⦃ rows' states' =>
      Seq.len (by8 rows'.val) = Seq.len (by8 rows.val) ∧
      holds_rows (by8 rows'.val) (spec_stride engine.form n.val) (by8 seed.val) (first.val : Int) count.val (spec_blocks n.val) ⦄ := by
  unfold fastfrodo.frodo.rows.fill
  have h := lemma_shape engine.form n.val h1
  have hd := lanes_batch engine.form
  step*
  step with frodo.rows.fill_loop_spec (all := spec_batch engine.form)
  sc
  all_goals simp_all

@[step] theorem frodo.rows.part_spec (form : fastfrodo.kernels.frodo.Form) (left_ : Std.Usize)
    (h1 : left_.val > 0)
    (h2 : isX86 form = true → left_.val % 4 = 0 ∧ (spec_batch form = 8 → left_.val % 8 = 0)) :
    fastfrodo.frodo.rows.part form left_ ⦃ r =>
      r.val = (if left_.val < spec_batch form then left_.val else spec_batch form : Nat) ⦄ := by
  unfold fastfrodo.frodo.rows.part
  have hd := lanes_batch form
  rcases form with ⟨a, r, s, p, b⟩ | ⟨l, s⟩
  · have : spec_batch (.X86 a r s p b) = 4 ∨ spec_batch (.X86 a r s p b) = 8 := by simp only [spec_batch]; grind
    simp only [isX86] at h2
    step*
    all_goals grind
  · step*
    all_goals grind

theorem batch_cases (form : fastfrodo.kernels.frodo.Form) :
    (spec_batch form % 4 = 0 ∧ 4 ≤ spec_batch form ∧ spec_batch form ≤ 24) ∧
    (isX86 form = true → spec_batch form = 4 ∨ spec_batch form = 8) := by
  rcases form with ⟨a, r, s, p, b⟩ | ⟨l, s⟩ <;> simp only [spec_batch, isX86] <;> grind

theorem room {r k all stride : Nat} (h : r + k ≤ all) (h1 : all ≤ 24) (h2 : stride ≤ 2752) :
    r * stride + k * stride ≤ all * stride ∧ all * stride ≤ 66048 :=
  ⟨by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h, Nat.mul_le_mul h1 h2⟩

theorem frodo.rows.mul_sa_at_loop0_loop0_spec (form : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.RowsForm)
    (out s : Aeneas.Std.Slice Std.U8) (n stride : Std.Usize) (rows : Aeneas.Std.Slice Std.U8) (first count step r : Std.Usize)
    (seed : Seq u8) (all blocks : Nat) (hc : Chosen.rows form) (h1 : valid_n n.val) (h2 : out.length = 16 * n.val)
    (h3 : s.length = 16 * n.val) (h4 : 2 * n.val ≤ 168 * blocks ∧ 168 * blocks ≤ stride.val ∧ stride.val ≤ 2752)
    (h5 : rows.length = all * stride.val) (h6 : step.val = rows_per_call (vRowsForm form))
    (h7 : count.val ≤ all ∧ all ≤ 24) (h8 : first.val + count.val ≤ n.val) (h9 : count.val % step.val = 0)
    (h10 : holds_rows (by8 rows.val) stride.val seed first.val count.val blocks) (h11 : r.val = 0)
    (h12 : sa_upto false n.val (shake_matrix seed n.val) first.val (by8 s.val) (by8 out.val)) :
    fastfrodo.frodo.rows.mul_sa_at_loop0_loop0 form out s n stride rows first count step r ⦃ o =>
      o.length = 16 * n.val ∧ sa_upto false n.val (shake_matrix seed n.val) (first.val + count.val) (by8 s.val) (by8 o.val) ⦄ := by
  unfold fastfrodo.frodo.rows.mul_sa_at_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, r) => count.val - r.val)
    (inv := fun (o, r) => o.length = 16 * n.val ∧ r.val ≤ count.val ∧ r.val % step.val = 0 ∧
      sa_upto false n.val (shake_matrix seed n.val) (first.val + r.val) (by8 s.val) (by8 o.val)) _ _ _ _
    ⟨h2, by omega, by simp [h11], by rw [h11]; exact h12⟩
  rintro ⟨o, r⟩ ⟨j1, j2, j3, j4⟩
  unfold fastfrodo.frodo.rows.mul_sa_at_loop0_loop0.body
  have hn : n.val ≤ 1344 := by grind
  by_cases hr : r < count
  · have hr' : r.val < count.val := hr
    have b1 : r.val + step.val ≤ count.val ∧ (r.val + step.val) % step.val = 0 ∧ 0 < step.val := by
      have : step.val = 4 ∨ step.val = 8 := by rw [h6]; unfold rows_per_call; split <;> simp
      rcases this with h | h <;> rw [h] at j3 h9 ⊢ <;> omega
    have ⟨b2, b3⟩ := room (r := r.val) (k := step.val) (by omega) h7.2 h4.2.2
    simp only [hr, ↓reduceIte]
    step*
    sc
    · have : part1.val.length = step.val * stride.val := by scalar_tac
      simp only [rows_sa.requires, usz_toNat, len_by8, ← h6, this]
      refine ⟨h1, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by push_cast; rfl⟩
    · simp only [rows_sa.ensures, usz_toNat, len_by8, ← h6, i2_post] at out1_post
      obtain ⟨p1, p2⟩ := part8 (a := rows.val) (i := i.val) (by scalar_tac) (by assumption) part1_post2
      refine ⟨by scalar_tac, by scalar_tac, by rw [r1_post]; exact b1.2.1, ?_, by scalar_tac⟩
      rw [r1_post, ← Nat.add_assoc]
      refine lemma_sa_step _ _ _ _ _ _ _ _ _ j4 out1_post.2 ?_
      have := lemma_part (by8 rows.val) (by8 part1.val) stride.val seed first.val count.val blocks n.val r.val step.val h10
        ⟨h4.1, h4.2.1⟩ b1.1 (by scalar_tac) (by rw [← i_post]; intro t ht; exact p2 t (by scalar_tac))
      push_cast; exact this
  · simp only [hr, ↓reduceIte, WP.spec_ok]
    have : r.val = count.val := by scalar_tac
    exact ⟨j1, this ▸ j4⟩

theorem frodo.rows.mul_sa_at_loop0_spec (f : fastfrodo.kernels.frodo.Form) (p : fastfrodo.sha3.Perm) (out s : Aeneas.Std.Slice Std.U8)
    (seed : Aeneas.Std.Array Std.U8 16#usize) (n stride : Std.Usize) (table rows : Aeneas.Std.Slice Std.U8)
    (states : Aeneas.Std.Array Std.U64 100#usize) (first : Std.Usize)
    (hc : Engine.chosen ⟨f, p⟩) (h1 : valid_n n.val) (h2 : out.length = 16 * n.val) (h3 : s.length = 16 * n.val)
    (h4 : all_small (by8 s.val)) (h5 : stride.val = spec_stride f n.val) (h6 : rows.length = spec_batch f * stride.val)
    (h7 : ∀ l q, f = .Arm l q → table.length = 32 * n.val + 256 ∧ holds_operand (vLayout l) (by8 table.val) (by8 s.val) n.val)
    (h8 : first.val = 0)
    (h9 : sa_upto (decide (tiled f)) n.val (shake_matrix (by8 seed.val) n.val) 0 (by8 s.val) (by8 out.val)) :
    fastfrodo.frodo.rows.mul_sa_at_loop0 f p out s seed n stride table rows states first ⦃ o w =>
      o.length = 16 * n.val ∧ w.length = rows.length ∧
      is_sa (decide (tiled f)) n.val (shake_matrix (by8 seed.val) n.val) (by8 s.val) (by8 o.val) ⦄ := by
  unfold fastfrodo.frodo.rows.mul_sa_at_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, _, first) => n.val - first.val)
    (inv := fun (o, w, _, first) => o.length = 16 * n.val ∧ w.length = rows.length ∧ first.val ≤ n.val ∧ first.val % 4 = 0 ∧
      (isX86 f = true → spec_batch f = 8 → first.val % 8 = 0) ∧ sa_upto (decide (tiled f)) n.val (shake_matrix (by8 seed.val) n.val) first.val (by8 s.val) (by8 o.val)) _ _ _ _
    ⟨h2, rfl, by omega, by omega, by omega, by rw [h8]; exact h9⟩
  rintro ⟨o, w, st, first⟩ ⟨j1, j2, j3, j4, j5, j6⟩
  unfold fastfrodo.frodo.rows.mul_sa_at_loop0.body
  have hs := lemma_shape f n.val h1
  have hn : n.val ≤ 1344 := by grind
  by_cases hr : first < n
  · have hr' : first.val < n.val := hr
    simp only [hr, ↓reduceIte]
    step
    step
    sc
    all_goals try (intro hx; have := j5 hx; scalar_tac)
    have hb := batch_cases f
    have c1 : 0 < count.val ∧ count.val ≤ spec_batch f ∧ first.val + count.val ≤ n.val ∧ count.val % 4 = 0 ∧
        (isX86 f = true → count.val = spec_batch f) := by
      rw [count_post]; split <;> refine ⟨?_, ?_, ?_, ?_, fun hx => ?_⟩ <;> (try have := j5 hx) <;> (try have := hb.2 hx) <;> scalar_tac
    clear count_post
    step
    sc
    all_goals try (rw [len_by8, ← h5]; scalar_tac)
    rw [← h5] at rows1_post1 hs
    have l1 : rows1.length = spec_batch f * stride.val := by scalar_tac
    clear h5
    generalize hall : spec_batch f = all at *
    rcases f with ⟨a, form, sh, sp, b⟩ | ⟨layout, sq⟩
    · have hc' : Chosen.rows form := ⟨a, sh, sp, b, hc.1.symm⟩
      have t : decide (tiled (.X86 a form sh sp b)) = false := by simp [tiled, isArm]
      rw [t] at j6 ⊢
      have c2 := c1.2.2.2.2 rfl
      have c3 := j5 rfl
      have c4 := hb.2 rfl
      have c5 : count.val % rows_per_call (vRowsForm form) = 0 := by
        rw [c2, ← hall]; simp only [spec_batch, rows_per_call]; grind
      simp only [fastfrodo.kernels.frodo.Runs.get, bind_tc_ok]
      cases form <;> simp only [bind_tc_ok] <;>
        step with frodo.rows.mul_sa_at_loop0_loop0_spec (seed := by8 seed.val) (all := _) (blocks := spec_blocks n.val)
          (h5 := l1) (h10 := rows1_post1) (h12 := j6)
      sc
      any_goals rfl
      any_goals exact c5
      all_goals
        step
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [first1_post]; assumption
    · have hc' : Chosen.layout layout := ⟨sq, hc.1.symm⟩
      have t : decide (tiled (.Arm layout sq)) = true := by simp [tiled, isArm]
      rw [t] at j6 ⊢
      obtain ⟨t1, t2⟩ := h7 _ _ rfl
      have ⟨b2, b3⟩ := room (r := 0) (k := count.val) (by omega) hb.1.2.2 hs.2.1.2.2
      simp only
      step
      sc
      step
      sc
      have lp : part.val.length = count.val * stride.val := by scalar_tac
      step with Contracts.table_rows_sa (s := by8 s.val)
      · simp only [table_rows_sa.requires, usz_toNat, len_by8, lp]
        refine ⟨h1, by scalar_tac, by scalar_tac, h4, t2, by scalar_tac, j4, by scalar_tac, by scalar_tac, by scalar_tac,
          by scalar_tac, by push_cast; rfl⟩
      simp only [table_rows_sa.ensures, usz_toNat, len_by8] at out1_post
      step
      obtain ⟨p1, p2⟩ := part8 (a := rows1.val) (i := 0) (by scalar_tac) rfl part_post2
      refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp [isX86], ?_, by scalar_tac⟩
      rw [first1_post]
      refine lemma_sa_step _ _ _ _ _ _ _ _ _ j6 out1_post.2 ?_
      have := lemma_part (by8 rows1.val) (by8 part.val) stride.val (by8 seed.val) first.val count.val _ n.val 0 count.val
        rows1_post1 ⟨hs.2.1.1, hs.2.1.2.1⟩ (by omega) (by scalar_tac) (by rw [Nat.zero_mul]; intro t ht; exact p2 t (by scalar_tac))
      simpa using this
  · simp only [hr, ↓reduceIte, WP.spec_ok]
    have : first.val = n.val := by scalar_tac
    exact ⟨j1, j2, lemma_sa_end _ _ _ _ _ (this ▸ j6)⟩

theorem ready_table {f : fastfrodo.kernels.frodo.Form} {a t : List U8} {s : Seq u8} {n k : Nat} (hk : k = spec_lead f n)
    (h : ready f (by8 a) s n) (ht : t = a.take k) :
    ∀ l q, f = .Arm l q → t.length = 32 * n + 256 ∧ holds_operand (vLayout l) (by8 t) s n := by
  rintro l q rfl
  simp only [ready, spec_lead, len_by8] at *
  rw [ht, hk, by8_take _ h.1]
  exact ⟨by simp; omega, h.2⟩

theorem table_ready {f : fastfrodo.kernels.frodo.Form} {t w : List U8} {s : Seq u8} {n : Nat}
    (h : ∀ l q, f = .Arm l q → t.length = 32 * n + 256 ∧ holds_operand (vLayout l) (by8 t) s n) :
    ready f (by8 (t ++ w)) s n := by
  rcases f with _ | ⟨l, q⟩
  · rfl
  · obtain ⟨h1, h2⟩ := h l q rfl
    simp only [ready, len_by8]
    rw [← by8_take _ (by simp; omega), List.take_left' h1]
    exact ⟨by simp; omega, h2⟩

@[step] theorem frodo.rows.mul_sa_at_spec (engine : fastfrodo.frodo.hash.Engine) (out : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8) (seed : Aeneas.Std.Array Std.U8 16#usize) (n : Std.Usize) (scratch : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : valid_n n.val)
    (h2 : (Seq.len (by8 out.val) : Int) = 16 * (n.val : Int))
    (h3 : (Seq.len (by8 s.val) : Int) = 16 * (n.val : Int))
    (h4 : all_small (by8 s.val))
    (h5 : Seq.len (by8 scratch.val) = rows_spec_scratch_len engine.form n.val)
    (h6 : ready engine.form (by8 scratch.val) (by8 s.val) n.val) :
    fastfrodo.frodo.rows.mul_sa_at engine out s seed n scratch ⦃ out' scratch' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      Seq.len (by8 scratch'.val) = Seq.len (by8 scratch.val) ∧
      is_sa (decide (tiled engine.form)) n.val (shake_matrix (by8 seed.val) n.val) (by8 s.val) (by8 out'.val) ∧
      ready engine.form (by8 scratch'.val) (by8 s.val) n.val ⦄ := by
  unfold fastfrodo.frodo.rows.mul_sa_at
  have hn : n.val ≤ 1344 := by grind
  have hs := lemma_shape engine.form n.val h1
  simp only [rows_spec_scratch_len, len_by8] at h2 h3 h5
  step*
  sc
  any_goals (simp only [rows_spec_scratch_len] at *; scalar_tac)
  have ht := ready_table i5_post h6 table_post2
  step with frodo.rows.mul_sa_at_loop0_spec
  sc
  all_goals try assumption
  · exact lemma_sa_start _ _ _ _ _ hs.2.2.2.2 (by scalar_tac) (fun t ht => out1_post1 t ht.1 (by scalar_tac))
  obtain ⟨e, l⟩ := table_post4 table rows1 table_post (by scalar_tac)
  exact ⟨by scalar_tac, by scalar_tac, by assumption, by rw [e]; exact table_ready ht⟩

@[step] theorem frodo.rows.mul_sa_spec (engine : fastfrodo.frodo.hash.Engine) (out : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8) (seed : Aeneas.Std.Array Std.U8 16#usize) (n : Std.Usize) (scratch : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : valid_n n.val)
    (h2 : (Seq.len (by8 out.val) : Int) = 16 * (n.val : Int))
    (h3 : (Seq.len (by8 s.val) : Int) = 16 * (n.val : Int))
    (h4 : all_small (by8 s.val))
    (h5 : Seq.len (by8 scratch.val) = rows_spec_scratch_len engine.form n.val)
    (h6 : ready engine.form (by8 scratch.val) (by8 s.val) n.val) :
    fastfrodo.frodo.rows.mul_sa engine out s seed n scratch ⦃ out' scratch' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      Seq.len (by8 scratch'.val) = Seq.len (by8 scratch.val) ∧
      is_sa (decide (tiled engine.form)) n.val (shake_matrix (by8 seed.val) n.val) (by8 s.val) (by8 out'.val) ∧
      ready engine.form (by8 scratch'.val) (by8 s.val) n.val ⦄ := by
  have e : fastfrodo.frodo.rows.mul_sa engine out s seed n scratch = fastfrodo.frodo.rows.mul_sa_at engine out s seed n scratch := by
    unfold fastfrodo.frodo.rows.mul_sa
    obtain ⟨form, perm⟩ := engine
    have hn : n = 640#usize ∨ n = 976#usize ∨ n = 1344#usize := by
      rcases h1 with h | h | h <;> scalar_tac
    rcases form with ⟨a, r, sh, p, b⟩ | ⟨l, q⟩
    · cases r <;> cases sh <;> rcases hn with rfl | rfl | rfl <;>
        simp [fastfrodo.kernels.frodo.Runs.get, fastfrodo.kernels.frodo.Runs.named]
    · rfl
  rw [e]
  exact frodo.rows.mul_sa_at_spec engine out s seed n scratch hc1 h1 h2 h3 h4 h5 h6

theorem frodo.rows.mul_as_at_loop0_loop0_spec (layout : fastfrodo.kernels.frodo.Runs fastfrodo.kernels.frodo.Layout)
    (out : Aeneas.Std.Slice Std.U8) (n stride : Std.Usize) (table rows : Aeneas.Std.Slice Std.U8) (first count r : Std.Usize)
    (seed st : Seq u8) (all blocks : Nat) (hc : Chosen.layout layout) (h1 : valid_n n.val) (h2 : out.length = 16 * n.val)
    (h3 : Seq.len st = 16 * n.val) (h4 : 2 * n.val ≤ 168 * blocks ∧ 168 * blocks ≤ stride.val ∧ stride.val ≤ 2752)
    (h5 : rows.length = all * stride.val) (h6 : all_small st)
    (h7 : count.val ≤ all ∧ all ≤ 24) (h8 : first.val + count.val ≤ n.val) (h9 : count.val % 4 = 0)
    (h10 : holds_rows (by8 rows.val) stride.val seed first.val count.val blocks) (h11 : r.val = 0)
    (h12 : is_as n.val (shake_matrix seed n.val) 0 first.val st (by8 out.val))
    (h13 : table.length = 32 * n.val + 256) (h14 : holds_operand (vLayout layout) (by8 table.val) st n.val) :
    fastfrodo.frodo.rows.mul_as_at_loop0_loop0 layout out n stride table rows first count r ⦃ o =>
      o.length = 16 * n.val ∧ is_as n.val (shake_matrix seed n.val) 0 (first.val + count.val) st (by8 o.val) ⦄ := by
  unfold fastfrodo.frodo.rows.mul_as_at_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, r) => count.val - r.val)
    (inv := fun (o, r) => o.length = 16 * n.val ∧ r.val ≤ count.val ∧ r.val % 4 = 0 ∧
      is_as n.val (shake_matrix seed n.val) 0 (first.val + r.val) st (by8 o.val)) _ _ _ _
    ⟨h2, by omega, by simp [h11], by rw [h11]; exact h12⟩
  rintro ⟨o, r⟩ ⟨j1, j2, j3, j4⟩
  unfold fastfrodo.frodo.rows.mul_as_at_loop0_loop0.body
  have hn : n.val ≤ 1344 := by grind
  by_cases hr : r < count
  · have hr' : r.val < count.val := hr
    have ⟨b2, b3⟩ := room (r := r.val) (k := 4) (by omega) h7.2 h4.2.2
    simp only [hr, ↓reduceIte]
    step* 8
    sc
    have lp : four1.val.length = 4 * stride.val := by scalar_tac
    step with Contracts.table_rows_as (s := st)
    · simp only [table_rows_as.requires, usz_toNat, len_by8, lp]
      refine ⟨h1, by scalar_tac, by scalar_tac, h6, h14, by scalar_tac, by scalar_tac, by push_cast; rfl⟩
    simp only [table_rows_as.ensures, usz_toNat, len_by8] at part2_post
    step
    sc
    obtain ⟨p1, p2⟩ := part8 (a := rows.val) (i := i2.val) (by scalar_tac) (by assumption) four1_post2
    have hv := window_val (x := part2) (k := 64) (by scalar_tac) s_post2 s_post3 s_post4 part1_post3 part1_post4 part2_post.1
    obtain ⟨w1, -, w3, w4, -⟩ := window8 (by scalar_tac) part2_post.1 hv
    refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    rw [r1_post, ← Nat.add_assoc]
    rw [i1_post, i_post] at w3 w4
    refine lemma_as_step _ _ _ _ _ _ _ _ _ j4 part2_post.2 ?_ w3 w4
    have := lemma_part (by8 rows.val) (by8 four1.val) stride.val seed first.val count.val blocks n.val r.val 4 h10
      ⟨h4.1, h4.2.1⟩ (by omega) (by scalar_tac) (by rw [← i2_post]; intro t ht; exact p2 t (by scalar_tac))
    push_cast; exact this
  · simp only [hr, ↓reduceIte, WP.spec_ok]
    have : r.val = count.val := by scalar_tac
    exact ⟨j1, this ▸ j4⟩

theorem frodo.rows.mul_as_at_loop0_spec (f : fastfrodo.kernels.frodo.Form) (p : fastfrodo.sha3.Perm) (out s : Aeneas.Std.Slice Std.U8)
    (seed : Aeneas.Std.Array Std.U8 16#usize) (n stride : Std.Usize) (table rows : Aeneas.Std.Slice Std.U8)
    (states : Aeneas.Std.Array Std.U64 100#usize) (first : Std.Usize)
    (hc : Engine.chosen ⟨f, p⟩) (h1 : valid_n n.val) (h2 : out.length = 16 * n.val) (h3 : s.length = 16 * n.val)
    (h4 : all_small (by8 s.val)) (h5 : stride.val = spec_stride f n.val) (h6 : rows.length = spec_batch f * stride.val)
    (h7 : ∀ l q, f = .Arm l q → table.length = 32 * n.val + 256 ∧ holds_operand (vLayout l) (by8 table.val) (by8 s.val) n.val)
    (h8 : first.val = 0) :
    fastfrodo.frodo.rows.mul_as_at_loop0 f p out s seed n stride table rows states first ⦃ o w =>
      o.length = 16 * n.val ∧ w.length = rows.length ∧
      is_as n.val (shake_matrix (by8 seed.val) n.val) 0 n.val (by8 s.val) (by8 o.val) ⦄ := by
  unfold fastfrodo.frodo.rows.mul_as_at_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, _, first) => n.val - first.val)
    (inv := fun (o, w, _, first) => o.length = 16 * n.val ∧ w.length = rows.length ∧ first.val ≤ n.val ∧ first.val % 4 = 0 ∧
      (isX86 f = true → spec_batch f = 8 → first.val % 8 = 0) ∧ is_as n.val (shake_matrix (by8 seed.val) n.val) 0 first.val (by8 s.val) (by8 o.val)) _ _ _ _
    ⟨h2, rfl, by omega, by omega, by omega, by rw [h8]; exact lemma_as_start _ _ _ _⟩
  rintro ⟨o, w, st, first⟩ ⟨j1, j2, j3, j4, j5, j6⟩
  unfold fastfrodo.frodo.rows.mul_as_at_loop0.body
  have hs := lemma_shape f n.val h1
  have hn : n.val ≤ 1344 := by grind
  by_cases hr : first < n
  · have hr' : first.val < n.val := hr
    simp only [hr, ↓reduceIte]
    step
    step
    sc
    all_goals try (intro hx; have := j5 hx; scalar_tac)
    have hb := batch_cases f
    have c1 : 0 < count.val ∧ count.val ≤ spec_batch f ∧ first.val + count.val ≤ n.val ∧ count.val % 4 = 0 ∧
        (isX86 f = true → count.val = spec_batch f) := by
      rw [count_post]; split <;> refine ⟨?_, ?_, ?_, ?_, fun hx => ?_⟩ <;> (try have := j5 hx) <;> (try have := hb.2 hx) <;> scalar_tac
    clear count_post
    step
    sc
    all_goals try (rw [len_by8, ← h5]; scalar_tac)
    rw [← h5] at rows1_post1 hs
    have l1 : rows1.length = spec_batch f * stride.val := by scalar_tac
    clear h5
    generalize hall : spec_batch f = all at *
    rcases f with ⟨a, form, sh, sp, b⟩ | ⟨layout, sq⟩
    · have hc' : Chosen.rows form := ⟨a, sh, sp, b, hc.1.symm⟩
      have c2 := c1.2.2.2.2 rfl
      have c3 := j5 rfl
      have c4 := hb.2 rfl
      have lp : rows1.val.length = count.val * stride.val := by rw [c2]; exact l1
      subst c2
      simp only
      step*
      sc
      · simp only [rows_as.requires, usz_toNat, len_by8, lp]
        refine ⟨h1, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by push_cast; rfl⟩
      simp only [rows_as.ensures, usz_toNat, len_by8] at part2_post
      have l2 : part2.length = i2.val := by scalar_tac
      have hv := window_val (x := part2) (by scalar_tac) s1_post2 s1_post3 s1_post4 part1_post3 part1_post4 l2
      obtain ⟨w1, -, w3, w4, -⟩ := window8 (by scalar_tac) l2 hv
      refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [first1_post]
      rw [i1_post] at w3 w4
      rw [i2_post] at w4
      refine lemma_as_step _ _ _ _ _ _ _ _ _ j6 part2_post.2 ?_ w3 w4
      have := lemma_part (by8 rows1.val) (by8 rows1.val) stride.val (by8 seed.val) first.val count.val _ n.val 0 count.val
        rows1_post1 ⟨hs.2.1.1, hs.2.1.2.1⟩ (by omega) (by scalar_tac) (by simp)
      simpa using this
    · have hc' : Chosen.layout layout := ⟨sq, hc.1.symm⟩
      obtain ⟨t1, t2⟩ := h7 _ _ rfl
      simp only
      step with frodo.rows.mul_as_at_loop0_loop0_spec (seed := by8 seed.val) (st := by8 s.val) (all := _)
        (blocks := spec_blocks n.val) (h5 := l1) (h10 := rows1_post1) (h12 := j6)
      sc
      step
      refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp [isX86], ?_, by scalar_tac⟩
      rw [first1_post]; assumption
  · simp only [hr, ↓reduceIte, WP.spec_ok]
    have : first.val = n.val := by scalar_tac
    exact ⟨j1, j2, this ▸ j6⟩

@[step] theorem frodo.rows.mul_as_at_spec (engine : fastfrodo.frodo.hash.Engine) (out : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8) (seed : Aeneas.Std.Array Std.U8 16#usize) (n : Std.Usize) (scratch : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : valid_n n.val)
    (h2 : (Seq.len (by8 out.val) : Int) = 16 * (n.val : Int))
    (h3 : (Seq.len (by8 s.val) : Int) = 16 * (n.val : Int))
    (h4 : all_small (by8 s.val))
    (h5 : Seq.len (by8 scratch.val) = rows_spec_scratch_len engine.form n.val)
    (h6 : ready engine.form (by8 scratch.val) (by8 s.val) n.val) :
    fastfrodo.frodo.rows.mul_as_at engine out s seed n scratch ⦃ out' scratch' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      Seq.len (by8 scratch'.val) = Seq.len (by8 scratch.val) ∧
      is_as n.val (shake_matrix (by8 seed.val) n.val) 0 n.val (by8 s.val) (by8 out'.val) ⦄ := by
  unfold fastfrodo.frodo.rows.mul_as_at
  have hn : n.val ≤ 1344 := by grind
  have hs := lemma_shape engine.form n.val h1
  simp only [rows_spec_scratch_len, len_by8] at h2 h3 h5
  step*
  sc
  any_goals (simp only [rows_spec_scratch_len] at *; scalar_tac)
  have ht := ready_table i5_post h6 table_post2
  step with frodo.rows.mul_as_at_loop0_spec
  sc
  all_goals try assumption
  obtain ⟨e, l⟩ := table_post4 table rows1 table_post (by scalar_tac)
  exact ⟨by scalar_tac, by scalar_tac, by assumption⟩

@[step] theorem frodo.rows.mul_as_spec (engine : fastfrodo.frodo.hash.Engine) (out : Aeneas.Std.Slice Std.U8) (s : Aeneas.Std.Slice Std.U8) (seed : Aeneas.Std.Array Std.U8 16#usize) (n : Std.Usize) (scratch : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : valid_n n.val)
    (h2 : (Seq.len (by8 out.val) : Int) = 16 * (n.val : Int))
    (h3 : (Seq.len (by8 s.val) : Int) = 16 * (n.val : Int))
    (h4 : all_small (by8 s.val))
    (h5 : Seq.len (by8 scratch.val) = rows_spec_scratch_len engine.form n.val)
    (h6 : ready engine.form (by8 scratch.val) (by8 s.val) n.val) :
    fastfrodo.frodo.rows.mul_as engine out s seed n scratch ⦃ out' scratch' =>
      Seq.len (by8 out'.val) = Seq.len (by8 out.val) ∧
      Seq.len (by8 scratch'.val) = Seq.len (by8 scratch.val) ∧
      is_as n.val (shake_matrix (by8 seed.val) n.val) 0 n.val (by8 s.val) (by8 out'.val) ⦄ := by
  have e : fastfrodo.frodo.rows.mul_as engine out s seed n scratch = fastfrodo.frodo.rows.mul_as_at engine out s seed n scratch := by
    unfold fastfrodo.frodo.rows.mul_as
    obtain ⟨form, perm⟩ := engine
    have hn : n = 640#usize ∨ n = 976#usize ∨ n = 1344#usize := by
      rcases h1 with h | h | h <;> scalar_tac
    rcases form with ⟨a, r, sh, p, b⟩ | ⟨l, q⟩
    · cases r <;> cases sh <;> rcases hn with rfl | rfl | rfl <;>
        simp [fastfrodo.kernels.frodo.Runs.get, fastfrodo.kernels.frodo.Runs.named]
    · rfl
  rw [e]
  exact frodo.rows.mul_as_at_spec engine out s seed n scratch hc1 h1 h2 h3 h4 h5 h6

end FrodoAsm.Verus.Kem
