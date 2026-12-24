import Refine.Serac.Proof.Deposits.Both
/-! # The view after Open, wraps and locks -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem open_spec : answer.OPEN ⦃ r => r.val = 69 ⦄ := by
  have := bytesSix_val
  unfold answer.OPEN
  step*
theorem answer_bytes_spec (W : Words64) (t : Usize) (h : t.val ≤ 32) : answer.answer_bytes t ⦃ r => r.val = answerBytes t.val ⦄ := by
  unfold answer.answer_bytes
  step as ⟨i, hi⟩
  refine spec_bind (bytes49_spec W i (by omega)) fun a ha => ?_
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  refine spec_bind (bytes_spec W _ _ (by simp [nonce_val]) (by simp)) fun b hb => ?_
  rw [nonce_val] at hb
  step as ⟨r, hr⟩
  simp only [answerBytes, bothBytes]
  simp at hb
  omega
theorem second_spec (vw : Array U8 64#usize) (reply : Slice U8) :
    answer.second vw reply ⦃ r => bytes r.val = second (bytes vw.val) (bytes reply.val) ⦄ := by
  unfold answer.second
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, second]
  simp [joined, Rust.parts]
/-- The low byte of a word. -/
theorem lowByte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  simp only [le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one, List.cons.injEq, and_true]
  exact Fin.ext (by simp [byte, UScalar.cast_val_eq, Fin.ofNat, UScalarTy.numBits])
theorem answerWrap_spec (W : Words64) (L : view.Limits) (vw : Array U8 64#usize) (l : Usize) (ξ : seed_engine.prime.Six) (b : Slice U8)
    (hξ : RedP ξ.val) : answer.wrap L vw l ξ b ⦃ r => bytes r.val = wrapped (bytes vw.val) l.val (elSix ξ) (bytes b.val) ⦄ := by
  unfold answer.wrap rule.WRAP view.Limits.holds
  refine spec_bind open_spec fun _ _ => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 b.len rfl as ⟨pad, _, lp⟩
  refine spec_bind (encodeSix_spec W ξ _ (by simp [alloc.vec.Vec.with_capacity]) hξ) fun v hv => ?_
  refine spec_bind (oracle_spec _ _ (by constructor <;> decide +kernel)) fun s hs => ?_
  have ev : bytes v.val = sixBytes (elSix ξ) := by simpa [alloc.vec.Vec.with_capacity] using hv
  rw [NunatakCores.Proof.Sign.joined_three, to_slice_val, to_slice_val, deref_val, ev,
    show bytes (Array.make 1#usize [UScalar.cast .U8 l]).val = le 1 l.val by simp [← lowByte]] at hs
  refine spec_bind (Mldsa.squeeze_spec s pad.slice hs) ?_
  rintro ⟨_, y⟩ ⟨ly, hy, -⟩
  have lp : pad.slice.val.length = b.val.length := lp
  rw [lp] at ly hy
  refine spec_bind (NunatakCores.Proof.Sign.shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [if_true, bind_tc_ok, uncurry_apply_pair]
  unfold answer.wrap_loop
  refine spec_mono (Gaps.slice_loop _ (fun j x => x = b.val[j]! ^^^ y.val[j]!) b ?_ ?_) ?_
  · intro i it it' x hi e hx hs
    simp only [answer.wrap_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec (⟨y⟩ : alloc.vec.Vec U8) i (show i.val < y.val.length by omega)) fun c hc => ?_
    refine spec_bind (Residue.slice_at_spec x i (by omega)) fun a ea => ?_
    step as ⟨z, hz⟩
    rw [hz, ea, hs, hc, getElem!_pos y.val i.val (by omega)]
    rfl
  · intro it it' x e
    simp [answer.wrap_loop.body, e]
  rintro r ⟨lr, hr⟩
  rw [wrapped, bytes_length, ← hy]
  refine List.ext_getElem (by simp [xorBytes, lr, ly]) fun i h1 h2 => ?_
  have hi : i < b.val.length := by simpa [lr] using h1
  have := hr i hi
  rw [getElem!_pos r.val i (by omega), getElem!_pos b.val i hi, getElem!_pos y.val i (by omega)] at this
  simp only [xorBytes, bytes, List.getElem_map, List.getElem_zipWith, this]
  exact Fin.ext (by simp [byte, Fin.ofNat, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (b.val[i]).hBounds (y.val[i]).hBounds)])
/-- A pad from the start of a stream. -/
theorem padQ_run {t σ x z} (e : (padQ t σ x).run' 0 = some z) :
    ∃ π j, manyBelowQ t x.length 0 = some (π, j) ∧ z = List.zipWith (fun (v : Fq) (p : ℕ) => v + σ * p) x π := by
  simp only [StateT.run', padQ, Option.map_eq_map, Option.map_map, Option.map_eq_some_iff] at e
  obtain ⟨⟨π, j⟩, e, rfl⟩ := e
  exact ⟨π, j, e, rfl⟩
theorem answerLock_spec (W : Words64) {z} (vw : Array U8 64#usize) (l : Usize) (ξ : seed_engine.prime.Six × seed_engine.k.K) (hξ : RedP ξ.1.val)
    (e : lockOf (bytes vw.val) l.val (twin ξ) = some z) :
    answer.lock vw l ξ ⦃ r => r.val.val.length = 1280 ∧ nats r.val.val = z.map ZMod.val ⦄ := by
  obtain ⟨a, k⟩ := ξ
  unfold answer.lock
  refine spec_bind open_spec fun _ _ => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 profile.NONCE rfl as ⟨out, _, lo⟩
  refine spec_bind (encodeSix_spec W a _ (by simp [alloc.vec.Vec.with_capacity]) hξ) fun v hv => ?_
  have ev : bytes v.val = sixBytes (elSix a) := by simpa [alloc.vec.Vec.with_capacity] using hv
  have lv : v.val.length = 37 := by rw [← bytes_length, ev, sixBytes_length]
  refine spec_bind (encodeK_spec k v (by have := Take.usize_max W; omega)) fun u hu => ?_
  refine spec_bind (oracle_spec _ _ (by constructor <;> decide +kernel)) fun s hs => ?_
  rw [NunatakCores.Proof.Sign.joined_three, to_slice_val, to_slice_val, deref_val, hu, ev,
    show bytes (Array.make 1#usize [UScalar.cast .U8 l]).val = le 1 l.val by simp [← lowByte], ← List.append_assoc] at hs
  obtain ⟨π, j, eπ, rfl⟩ := padQ_run e
  rw [List.length_replicate] at eπ
  obtain ⟨f1, f2, -⟩ := manyBelowQ_facts eπ
  have lo : out.slice.val.length = 1280 := lo.trans nonce_val
  refine spec_bind (residues_spec s out.slice hs (lo ▸ eπ)) ?_
  rintro ⟨_, y⟩ ⟨hy, -⟩
  refine (spec_ok _).2 ⟨by simpa [f1] using congrArg List.length hy, hy.trans ?_⟩
  rw [← f1]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [ZMod.val_cast_of_lt (f2 _ (List.getElem_mem h1))]

end Refine.Serac.Proof
