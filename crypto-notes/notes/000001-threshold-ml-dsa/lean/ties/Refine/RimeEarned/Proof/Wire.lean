import Refine.RimeEarned.Proof.Pack
import Refine.RimeEarned.Proof.Signed
import Refine.RimeEarned.Proof.Frame
import Refine.RimeEarned.Proof.Rows
import Refine.Mldsa.Proof.Scalar
/-! # Heads, requests and echoes -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics ControlFlow
theorem named_val : wire.NAMED.val = 65 := by unfold wire.NAMED; rfl
theorem head_val : wire.HEAD = ok 73#usize := by
  unfold wire.HEAD wire.NAMED
  obtain ⟨r, e, h⟩ := spec_imp_exists (Usize.add_spec (x := 65#usize) (y := 8#usize) (by scalar_tac))
  rw [e]; congr 1; scalar_tac
theorem echo_val : wire.ECHO.val = 16 := by unfold wire.ECHO; rfl
theorem step_vals : wire.COMMIT.val = 1 ∧ wire.OPEN.val = 2 ∧ wire.REFINE.val = 3 ∧ wire.REVEAL.val = 4 ∧ wire.SIGN.val = 5 ∧ wire.RESPOND.val = 6 := by
  unfold wire.COMMIT wire.OPEN wire.REFINE wire.REVEAL wire.SIGN wire.RESPOND
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem num_head (l : List U8) (h : 0 < l.length) : num (bytes l) 0 1 = (l[0]!).val := by
  obtain _ | ⟨a, l⟩ := l
  · simp at h
  · simp [num, part, number_one]
/-- A copy of 64 bytes from place i on. -/
theorem Wires.copy_spec (b : Slice U8) (i j : Usize) (hj : j.val = i.val + 64) (h : j.val ≤ b.val.length) {β} (k : Slice U8 → Result β) (P)
    (hk : ∀ s : Slice U8, s.val = part b.val i.val 64 → s.val.length = 64 → k s ⦃ P ⦄) :
    (do let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨i, j⟩
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.repeat 64#usize 0#u8).to_slice s1
        k s2) ⦃ P ⦄ := by
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  refine hk s2 ?_ (by simp only [Slice.length] at *; rw [h2]; omega)
  rw [h2, h1, hj, List.slice, part]; simp
theorem centre_byte {c : Poly} {z : R} (hc : IsBall c z) {i : ℕ} (hi : i < 256) : modpm (c.val[i]!).val q = co z i := by
  have e : (((c.val[i]!).val : ℤ) : Fq) = (co z i : ℤ) := by
    have := congrArg (·[i]) hc.2.1
    simp only [rq, toRq, Vector.getElem_ofFn, Vector.getElem_map] at this
    rw [co, getElem!_pos z i hi, ← this, Int.cast_natCast]
  have e := (ZMod.intCast_eq_intCast_iff' _ _ q).1 e
  have := hc.2.2.1 i hi
  have b := hc.1 i hi
  simp only [modpm, Common.q] at e b ⊢
  split_ifs <;> omega
open Wires
theorem wire_head_spec (b : Slice U8) : wire.head b ⦃ r => r.map (fun x => (x.1.val, bytes x.2.val)) = head (bytes b.val) ⦄ := by
  obtain ⟨c1, -, -, -, -, c6⟩ := step_vals
  have cn := named_val
  unfold wire.head head
  simp only [head_val, bind_tc_ok, lift, Array.to_slice_mut, mem_Icc, Rust.bytes_length]
  split
  · next c =>
    have c : b.val.length < 73 := by scalar_tac
    rw [if_neg (by omega)]; exact (spec_ok _).2 rfl
  next c =>
  have c : 73 ≤ b.val.length := by scalar_tac
  rw [num_head _ (by omega)]
  refine spec_bind (slice_index b 0#usize (by simp; omega)) fun a (ea : a = b.val[0]!) => ?_
  rw [← ea]
  split
  · next d =>
    have d : a.val < wire.COMMIT.val := d
    rw [if_neg (by omega)]; exact (spec_ok _).2 rfl
  next d =>
  have d : ¬ a.val < wire.COMMIT.val := d
  refine spec_bind (slice_index b 0#usize (by simp; omega)) fun a' (ea' : a' = b.val[0]!) => ?_
  obtain rfl : a' = a := ea'.trans ea.symm
  split
  · next d' =>
    have d' : wire.RESPOND.val < a'.val := d'
    rw [if_neg (by omega)]; exact (spec_ok _).2 rfl
  next d' =>
  have d' : ¬ wire.RESPOND.val < a'.val := d'
  rw [if_pos (by omega)]
  refine copy_spec b _ _ (by rw [cn]; rfl) (by omega) _ _ fun s es ls => ?_
  refine spec_bind (slice_index b 0#usize (by simp; omega)) fun a (ea : a = b.val[0]!) => (spec_ok _).2 ?_
  rw [Option.map_some, Array.from_slice_val _ _ ls, es, bytes_part, ea, ea']; rfl
theorem handle_named_spec (b : Slice U8) : wire.handle_named b ⦃ r => r.map (bytes ·.val) = handleNamed (bytes b.val) ⦄ := by
  have ce := echo_val
  unfold wire.handle_named handleNamed
  simp only [Rust.bytes_length]
  step as ⟨i1, e1⟩
  split
  · next c => rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  next c =>
  have c : 80 ≤ b.val.length := by scalar_tac
  rw [if_pos c]
  refine spec_bind (digest_at_spec b _ (by rw [ce]; exact c)) fun a ea => (spec_ok _).2 ?_
  rw [Option.map_some, ea, ce, bytes_part]
theorem file_named_spec (b : Slice U8) : wire.file_named b ⦃ r => r.map (bytes ·.val) = fileNamed (bytes b.val) ⦄ := by
  obtain ⟨-, c2, -⟩ := step_vals
  unfold wire.file_named fileNamed
  simp only [head_val, bind_tc_ok, lift, Array.to_slice_mut, Rust.bytes_length]
  step as ⟨i2, e2⟩
  split
  · next c =>
    have c : b.val.length < 137 := by scalar_tac
    rw [if_neg (by omega)]; exact (spec_ok _).2 rfl
  next c =>
  have c : 137 ≤ b.val.length := by scalar_tac
  rw [num_head _ (by omega)]
  refine spec_bind (slice_index b 0#usize (by simp; omega)) fun a (ea : a = b.val[0]!) => ?_
  rw [← ea]
  split
  · next d =>
    have d : a.val ≠ 2 := by rw [← c2]; simpa [UScalar.eq_equiv] using d
    rw [if_neg (by omega)]; exact (spec_ok _).2 rfl
  next d =>
  have d : a.val = 2 := by rw [← c2]; simpa [UScalar.eq_equiv] using d
  rw [if_pos ⟨c, d⟩]
  step as ⟨i5, e5⟩
  refine copy_spec b _ _ e5 (by omega) _ _ fun s es ls => (spec_ok _).2 ?_
  rw [Option.map_some, Array.from_slice_val _ _ ls, es, bytes_part]; rfl
theorem set_named_spec (h : IsRow x ρ) (b : Slice U8) : wire.set_named x b ⦃ r => r.map (·.val) = setNamed ρ (bytes b.val) ⦄ := by
  obtain ⟨-, c2, -⟩ := step_vals
  have l8 : ρ.setLen = if ρ.kind = .fixed then 0 else 8 := rfl
  have l9 : ρ.setLen ≤ 8 := by rw [l8]; split <;> omega
  unfold wire.set_named setNamed
  simp only [head_val, bind_tc_ok, Rust.bytes_length]
  step as ⟨i2, e2⟩
  refine spec_bind (set_len_spec h) fun i3 e3 => ?_
  step as ⟨i4, e4⟩
  split
  · next c => rw [if_neg (fun d => by have := d.1; scalar_tac)]; exact (spec_ok _).2 rfl
  next c =>
  have c : 137 + ρ.setLen ≤ b.val.length := by scalar_tac
  rw [num_head _ (by omega)]
  refine spec_bind (slice_index b 0#usize (by simp; omega)) fun a (ea : a = b.val[0]!) => ?_
  rw [← ea]
  split
  · next d =>
    have d : a.val ≠ 2 := by rw [← c2]; simpa [UScalar.eq_equiv] using d
    rw [if_neg (by omega)]; exact (spec_ok _).2 rfl
  next d =>
  have d : a.val = 2 := by rw [← c2]; simpa [UScalar.eq_equiv] using d
  rw [if_pos ⟨c, d⟩]
  refine spec_bind (set_len_spec h) fun i6 e6 => ?_
  by_cases k : ρ.kind = .fixed
  · rw [if_pos k] at l8
    rw [if_pos k, if_pos (UScalar.eq_of_val_eq (by rw [e6, l8]; rfl))]
    exact spec_bind (everyone_spec h) fun r hr => (spec_ok _).2 (congrArg some hr)
  · rw [if_neg k] at l8
    rw [if_neg k, if_neg fun (z : i6 = 0#usize) => by rw [z, l8] at e6; cases e6]
    step as ⟨i8, e8⟩
    refine spec_bind (number_spec b i8 (by simp only [Slice.length]; omega)) fun r hr => (spec_ok _).2 (congrArg some ?_)
    exact hr.trans (by rw [e8])
theorem fresh_spec (C : Laws φ) (seed) (round : U16) (a : Usize) (h : a.val < 2 ^ 16) :
    wire.fresh seed round a ⦃ r => bytes r.val = φ.H "fresh" [bytes seed.val, le 2 round.val, le 2 a.val] 8 ⦄ := by
  unfold wire.fresh
  simp only [lift, bind_tc_ok, ct.open]
  have := @usize_big
  refine spec_bind (h_spec _ "fresh" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (word_spec h2 _ (by simp [l2, l1, l0]; omega)) fun f3 ⟨h3, l3⟩ => ?_
  have e : (UScalar.cast .U16 a).val = a.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  refine spec_bind (public_spec C h3 _) fun r hr => (spec_ok _).2 ?_
  rw [hr, e]
  simp [Head.hash]
theorem request_spec (step : U8) (id : Slice U8) (fresh) (body : Slice U8) (h : id.length = 64 ∧ body.length ≤ 2 ^ 31 + 2 ^ 20) :
    wire.request step id fresh body ⦃ r => bytes r.val = le 1 step.val ++ bytes id.val ++ bytes fresh.val ++ bytes body.val ⦄ := by
  have := @usize_big
  obtain ⟨h1, h2⟩ : id.val.length = 64 ∧ body.val.length ≤ 2 ^ 31 + 2 ^ 20 := h
  unfold wire.request
  simp only [head_val, lift, bind_tc_ok]
  step as ⟨i2, e2⟩
  step as ⟨o1, e1⟩
  · simp; omega
  step as ⟨o2, e2⟩
  · simp [e1]; omega
  step as ⟨o3, e3⟩
  · simp [e2, e1]; omega
  step as ⟨o4, e4⟩
  · simp [e3, e2, e1]; omega
  simp [e4, e3, e2, e1, le_one]
theorem echo_spec (C : Laws φ) (b y : Slice U8) (h : b.length + y.length ≤ 2 ^ 31 + 2 ^ 21) :
    wire.echo b y ⦃ r => bytes r.val = echo φ (bytes b.val) (bytes y.val) ⦄ := by
  unfold wire.echo
  simp only [lift, bind_tc_ok]
  have := @usize_big
  refine spec_bind (h_spec _ "echo" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by omega)) fun f2 ⟨h2, l2⟩ => ?_
  exact spec_mono (public_spec C h2 _) fun r hr => by rw [hr]; rfl
theorem wait_spec (C : Laws φ) (b : Slice U8) (h : b.length ≤ 2 ^ 31) : wire.wait b ⦃ r => bytes r.val = wait φ (bytes b.val) ⦄ := by
  unfold wire.wait
  simp only [lift, bind_tc_ok]
  have := @usize_big
  refine spec_bind (h_spec _ "wait" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f1 ⟨h1, l1⟩ => ?_
  exact spec_mono (public_spec C h1 _) fun r hr => by rw [hr]; rfl
theorem echo_length (b y) : (echo φ b y).length = 16 := by simp [echo, Fns.H]
theorem wait_length (b) : (wait φ b).length = 16 := by simp [wait, Fns.H]
theorem reply_spec (C : Laws φ) (b y : Slice U8) (room : Usize) (h : b.length + y.length ≤ 2 ^ 31 + 2 ^ 21) (hr : room.val ≤ 2 ^ 30) :
    wire.reply b y room ⦃ r => bytes r.val = echo φ (bytes b.val) (bytes y.val) ∧ r.length = 16 ⦄ := by
  have := @usize_big
  have := echo_val
  unfold wire.reply
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  refine spec_bind (echo_spec C b y h) fun a ha => ?_
  step as ⟨o, eo⟩
  · simp; omega
  exact ⟨by simp [eo, ha], by show o.val.length = 16; simp [eo]⟩
theorem put_pick_spec (ct : Slice U8) (hl : ct.length ≤ 64) {c z} (hc : IsBall c z) (out : alloc.vec.Vec U8) (ho : out.length ≤ 2 ^ 20) :
    wire.put_pick ct c out ⦃ r => bytes r.val = bytes out.val ++ picked (bytes ct.val) z ∧ r.length = out.length + ct.length + 256 ⦄ := by
  have := @usize_big
  have ho : out.val.length ≤ 2 ^ 20 := ho
  have hl : ct.val.length ≤ 64 := hl
  unfold wire.put_pick wire.put_pick_loop
  step as ⟨o, eo⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = bytes out.val ++ (bytes ct.val ++
    (List.range k).flatMap fun i => le 1 (co z i % 256).toNat) ∧ v.val.length = out.val.length + ct.val.length + k) _ _ _ _ (by simp)
    ⟨by simp [eo], by simp [eo]⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < 256 := hi
    simp only [wire.put_pick_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (array_index c i hi) fun a ea => spec_bind (Mldsa.centre_spec a (ea ▸ hc.1 _ hi)) fun w ew => ?_
    rw [ea, centre_byte hc hi] at ew
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_, by rw [ev, List.length_append, h2]; rfl⟩
    have eb : (IScalar.hcast .U8 w).val = (co z i.val % 256).toNat := by rw [IScalar.hcast_val_eq, ew]; rfl
    rw [ev, bytes_append, h1, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← eb, le_one]
    simp only [List.append_assoc]; rfl
  · rintro it it' v e ⟨h1, h2⟩
    simp only [wire.put_pick_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem message_named_spec (h : IsRow x ρ) (b : Slice U8) :
    wire.message_named x b ⦃ r => r.map (fun y => (bytes y.1.val, bytes y.2.val)) = messageNamed ρ (bytes b.val) ⦄ := by
  obtain ⟨-, -, -, c4, -⟩ := step_vals
  have := @usize_big
  have zK := h.sizes.K
  have zB := h.sizes.len.2
  have eK := h.k
  have bl : bitsLen ρ.K ≤ 17 := by unfold bitsLen; omega
  unfold wire.message_named messageNamed
  simp only [head_val, bind_tc_ok, lift, Rust.bytes_length]
  step as ⟨i, ei⟩
  rw [eK] at ei
  step as ⟨s, es⟩
  rw [← ei, ← es]
  split
  · next c => rw [if_pos (.inl (by scalar_tac))]; exact (spec_ok _).2 rfl
  next c =>
  have c : s.val ≤ b.val.length := by scalar_tac
  rw [num_head _ (by omega)]
  refine spec_bind (slice_index b 0#usize (by simp; omega)) fun a (ea : a = b.val[0]!) => ?_
  rw [← ea]
  split
  · next d => rw [if_pos (.inr (by rw [← c4]; simpa [UScalar.eq_equiv] using d))]; exact (spec_ok _).2 rfl
  next d =>
  have d : a.val = 4 := by rw [← c4]; simpa [UScalar.eq_equiv] using d
  rw [if_neg (by omega)]
  step as ⟨s1, e1, _⟩
  have e1 : bytes s1.val = part (bytes b.val) 73 i.val := by rw [e1, ← bytes_part, es, List.slice, part]; simp
  refine spec_bind (take_bits_spec s1 x.k) fun r hr => ?_
  rw [e1, eK] at hr
  cases ht : takeBits ρ.K (part (bytes b.val) 73 i.val) with
  | none =>
    rw [ht] at hr
    match r, hr with
    | .Err _, _ => simp [core.result.Result.ok]
  | some live =>
    rw [ht] at hr
    match r, hr with
    | .Ok v, hr =>
      have hr : v.val = live := hr
      have : live.count true ≤ ρ.K := (takeBits_length ht).1 ▸ List.count_le_length
      simp only [core.result.Result.ok, bind_tc_ok, branch_some, Option.bind_eq_bind, Option.bind_some]
      refine spec_bind (fine_len_spec h) fun i5 e5 => spec_bind (ones_spec _) fun i6 e6 => ?_
      rw [deref_val, hr] at e6
      have m : i5.val * i6.val ≤ 256 * 129 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨i7, e7⟩
      step as ⟨t, et⟩
      rw [← e5, ← e6, ← e7, ← et]
      split
      · next c1 => rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
      next c1 =>
      have c1 : t.val < b.val.length := by scalar_tac
      have lb : b.len.val = b.val.length := by simp
      step as ⟨i10, e10⟩
      step as ⟨i11, e11⟩
      refine spec_bind (slice_index b t c1) fun n en => ?_
      have vn : num (bytes b.val) t.val 1 = n.val := by
        have := num_head (b.val.drop t.val) (by simp; omega)
        rw [en, num, part, ← bytes_drop, show b.val[t.val]! = (b.val.drop t.val)[0]! by simp, ← this, num, part, List.drop_zero]
      have fn : (core.convert.num.FromUsizeU8.from n).val = n.val := by simp
      rw [vn]
      split
      · next c2 => rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
      next c2 =>
      have c2 : n.val ≤ i11.val := by scalar_tac
      rw [if_pos (by omega)]
      step as ⟨i14, e14⟩
      refine spec_bind (slice_index b t c1) fun n' en' => ?_
      obtain rfl : n' = n := en'.trans en.symm
      step as ⟨z, ez⟩
      step as ⟨i17, e17⟩
      step as ⟨s2, e2, _⟩
      step as ⟨v1, ev1⟩
      step as ⟨s3, e3, _⟩
      step as ⟨v2, ev2⟩
      rw [Option.map_some, ev1, ev2, e2, e3, ← bytes_part, ← bytes_drop, ez, fn, e17, e14, List.slice, part]
      simp
end Refine.RimeEarned
