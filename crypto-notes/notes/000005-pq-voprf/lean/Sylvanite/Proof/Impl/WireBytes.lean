import Meta.Num
import Sylvanite.Proof.Impl.ProtoDefs
import Sylvanite.Proof.Impl.Pack
import Sylvanite.Proof.Impl.Transcript
import Sylvanite.Spec.Math.Protocol.Bytes.EncodeInj
/-! Bytes, words, digests and field elements in wire.rs. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem wordsV_nats (l : List U64) : wordsV l = (nats l).map (BitVec.ofNat 64) := by
  simp only [wordsV, nats, List.map_map]
  exact List.map_congr_left fun x _ => (BitVec.ofNat_toNat _ x.bv).trans (BitVec.setWidth_eq _) |>.symm

theorem bytesV_nats (l : List U8) : bytesV l = (nats l).map (BitVec.ofNat 8) := by
  simp only [bytesV, nats, List.map_map]
  exact List.map_congr_left fun x _ => (BitVec.ofNat_toNat _ x.bv).trans (BitVec.setWidth_eq _) |>.symm

theorem nats8_lt (l : List U8) : ∀ y ∈ nats l, y < 2 ^ 8 := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  exact x.hBounds

theorem wordsV_append (a b : List U64) : wordsV (a ++ b) = wordsV a ++ wordsV b := List.map_append
theorem bytesV_append (a b : List U8) : bytesV (a ++ b) = bytesV a ++ bytesV b := List.map_append
@[simp] theorem length_wordsV (a : List U64) : (wordsV a).length = a.length := List.length_map _
@[simp] theorem length_bytesV (a : List U8) : (bytesV a).length = a.length := List.length_map _

theorem bytes_ofNat (w : List ℕ) :
    bytes (w.map (BitVec.ofNat 64)) = (wordsToBytes w).map (BitVec.ofNat 8) := by
  simp only [bytes, wordsToBytes, List.flatMap_map, List.map_flatMap]
  congr 1; funext y
  simp only [Fips202.bytesOfLane, digitsN, List.map_map]
  refine List.map_congr_left fun k hk => BitVec.eq_of_toNat_eq ?_
  have := List.mem_range.1 hk
  simp only [Function.comp, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  interval_cases k <;> omega

theorem bytes_inj {a b : List Word} (e : bytes a = bytes b) : a = b := bytes_injective e

theorem words_to_bytes_spec' (w : Slice U64) (out : alloc.vec.Vec U8)
    (hl : out.length + 8 * w.length ≤ Usize.max) :
    pack.words_to_bytes w out ⦃ o => bytesV o.val = bytesV out.val ++ bytes (wordsV w.val) ⦄ := by
  apply WP.spec_mono (Pack.words_to_bytes_spec w out hl)
  rintro o ⟨e, h1, h2⟩
  rw [h1, bytesV_append, bytesV_nats e, h2, wordsV_nats, bytes_ofNat]

theorem bytes_to_words_spec' (b : Slice U8) :
    pack.bytes_to_words b ⦃ r => (∀ w ∈ r, bytes (wordsV w.val) = bytesV b.val) ∧
      ∀ ws, bytesV b.val = bytes ws → ∃ w, r = some w ∧ wordsV w.val = ws ⦄ := by
  apply WP.spec_mono (Pack.bytes_to_words_spec b)
  intro r hr
  have A : ∀ w ∈ r, bytes (wordsV w.val) = bytesV b.val := by
    intro w hw
    obtain rfl : r = some w := hw
    rw [wordsV_nats, bytes_ofNat, wordsToBytes_of_bytesToWords (nats8_lt _) hr.symm, bytesV_nats]
  refine ⟨A, fun ws h => ?_⟩
  cases r with
  | some w => exact ⟨w, rfl, bytes_inj ((A w rfl).trans h)⟩
  | none =>
    have := congrArg List.length h
    simp only [length_bytesV, length_bytes] at this
    simp [bytesToWords, this] at hr

theorem wordsV_digest (d : Array U64 num(digestWords)#usize) : wordsV d.val = List.ofFn (digestV d) :=
  (Transcript.ofFn_digestV d).symm
theorem length_encF (x : P.F) : (encF x).length = num(fpBytes) := Params.length_encF x
theorem length_encFs {n : ℕ} (x : Fin n → P.F) : (encFs x).length = num(fpBytes) * n := by
  rw [Params.length_encFs, mul_comm]
theorem length_encD (d : Digest) : (encD d).length = num(digestBytes) := Sylvanite.length_encD d

theorem extend8_spec (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (fun _ _ => rfl))
  rw [dif_pos h]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all

/-- `fpBytes` bytes encode the element that they spell. -/
theorem bytesV_eq_encF {l : List U8} (hl : l.length = num(fpBytes)) {x : P.F} (h : bytesVal l = x.val) :
    bytesV l = encF x := by
  have := digitsN_ofDigits (b := 256) (l := nats l) (nats8_lt l)
  rw [List.length_map, hl] at this
  rw [encF, ← h, bytesV_nats, bytesVal, this]

theorem bytesVal_of_encF {l : List U8} (hp : P.p ≤ 256 ^ num(fpBytes)) {x : P.F} (h : bytesV l = encF x) :
    bytesVal l = x.val := by
  rw [bytesV_nats, encF] at h
  have e := map_ofNat_inj (w := 8) (nats8_lt l) (fun _ => digitsN_lt (b := 256) (by norm_num)) h
  rw [bytesVal, show l.map (·.val) = _ from e, ofDigits_digitsN, Nat.mod_eq_of_lt (x.val_lt.trans_le hp)]

theorem Ctx.WF.p_le (h : Ctx.WF cx C) : P.p ≤ 256 ^ num(fpBytes) := h.nbytes ▸ h.fc.nbytes_lo

theorem put_fp_spec (h : Ctx.WF cx C) {a} {x : P.F} (ha : Fp.Rep P.p a x) (out : alloc.vec.Vec U8)
    (hl : out.length + num(fpBytes) ≤ Usize.max) :
    wire.put_fp cx a out ⦃ o => bytesV o.val = bytesV out.val ++ encF x ⦄ := by
  unfold wire.put_fp
  step with to_bytes_spec h.fc ha as ⟨v, h1, h2⟩
  rw [h.nbytes] at h1
  apply WP.spec_mono (extend8_spec out v.deref (by rw [deref_val, h1]; exact hl))
  intro o ho
  rw [ho, deref_val, bytesV_append, bytesV_eq_encF h1 h2]

theorem encFs_snoc {n : ℕ} (x : Fin n → P.F) (y : P.F) :
    encFs (Fin.snoc (α := fun _ => P.F) x y) = encFs x ++ encF y := by
  rw [encFs, List.ofFn_succ_last]; simp [encFs]

/-- Element `i` of an encoded list. -/
theorem encFs_chunk {n : ℕ} (x : Fin n → P.F) (i : Fin n) :
    ((encFs x).drop (num(fpBytes) * i)).take num(fpBytes) = encF (x i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have e : encFs x = encF (x 0) ++ encFs fun j => x j.succ := by simp [encFs, List.ofFn_succ]
    rw [e]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [List.take_left' (length_encF _)]
    · rw [Fin.val_succ, show num(fpBytes) * (j.val + 1) = num(fpBytes) + num(fpBytes) * j.val by ring, ← List.drop_drop,
        List.drop_left' (length_encF _), ih]

theorem Fps.snoc {L : Usize} {p n : ℕ} {v : List (fp.Fp L)} {f : Fin n → ZMod p} (h : Fps p v f)
    {a y} (ha : Fp.Rep p a y) : Fps p (v ++ [a]) (Fin.snoc (α := fun _ => ZMod p) f y) := by
  refine ⟨by simp [h.len], fun i => ?_⟩
  refine Fin.lastCases (fun hi => ?_) (fun j hi => ?_) i
  · simpa [← h.len] using ha
  · have : j.val < v.length := h.len ▸ j.2
    simpa [List.getElem_append_left this] using h.rep j this

theorem get_fps_spec (h : Ctx.WF cx C) (b : Slice U8) (n : Usize) {k : ℕ} (hn : n.val = k)
    (hl : num(fpBytes) * k ≤ b.length) :
    wire.get_fps cx b n ⦃ r =>
      (∀ v ∈ r, ∃ x : Fin k → P.F, Fps P.p v.val x ∧ (bytesV b.val).take (num(fpBytes) * k) = encFs x) ∧
      ∀ x : Fin k → P.F, (bytesV b.val).take (num(fpBytes) * k) = encFs x → ∃ v, r = some v ∧ Fps P.p v.val x ⦄ := by
  subst hn
  have L : wire.get_fps_loop cx b n (alloc.vec.Vec.new _) true 0#usize ⦃ out ok =>
      if ok then ∃ x : Fin n.val → P.F, Fps P.p out.val x ∧ (bytesV b.val).take (num(fpBytes) * n.val) = encFs x
      else ∀ x : Fin n.val → P.F, (bytesV b.val).take (num(fpBytes) * n.val) ≠ encFs x ⦄ := by
    unfold wire.get_fps_loop
    apply loop.spec_decr_nat (fun p : _ × Bool × Usize => n.val - p.2.2.val)
      (fun p => p.2.2.val ≤ n.val ∧ if p.2.1 then ∃ x : Fin p.2.2.val → P.F, Fps P.p p.1.val x ∧
        (bytesV b.val).take (num(fpBytes) * p.2.2.val) = encFs x
      else p.2.2 = n ∧ ∀ x : Fin n.val → P.F, (bytesV b.val).take (num(fpBytes) * n.val) ≠ encFs x)
    · rintro ⟨out, ok, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold wire.get_fps_loop.body params.FP_BYTES
      split
      · have hi : i.val < n.val := by scalar_tac
        have hb := b.property
        cases ok
        · simp only [Bool.false_eq_true, if_false] at h2; rw [h2.1] at hi; omega
        obtain ⟨x, hx, hx'⟩ := h2
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        step as ⟨s, hs, hs'⟩
        have es : bytesV s.val = ((bytesV b.val).drop (num(fpBytes) * i.val)).take num(fpBytes) := by
          rw [hs, bytesV, bytesV, List.slice, e3, e2, e1, List.map_take, List.map_drop]
          congr 1 <;> [omega; (congr 1; omega)]
        have ls : s.val.length = num(fpBytes) := by
          have := congrArg List.length es
          simp only [length_bytesV, List.length_take, List.length_drop] at this
          scalar_tac
        step with from_bytes_spec h.fc as ⟨o, ho⟩
        split_ifs at ho with c
        · obtain ⟨a, rfl, ha⟩ := ho
          have := hx.len
          step as ⟨out1, ho1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [if_pos trivial, e2, ho1]
          refine ⟨_, hx.snoc ha, ?_⟩
          rw [encFs_snoc, ← hx', ← bytesV_eq_encF ls (ZMod.val_natCast_of_lt c.2).symm, es,
            show num(fpBytes) * (i.val + 1) = num(fpBytes) * i.val + num(fpBytes) by ring, List.take_add]
        · subst ho
          simp only [WP.spec_ok, Bool.false_eq_true, if_false, true_and, le_refl]
          refine ⟨?_, by omega⟩
          intro y hy
          apply c
          have := encFs_chunk y ⟨i.val, hi⟩
          rw [← hy, List.drop_take, List.take_take, min_eq_left (by dsimp only; omega), ← es] at this
          exact ⟨by rw [h.nbytes, ls], bytesVal_of_encF h.p_le this ▸ ZMod.val_lt _⟩
      · have : i = n := by scalar_tac
        subst this
        simp only [WP.spec_ok]
        cases ok
        · exact h2.2
        · exact h2
    · exact ⟨by simp, Fin.elim0, ⟨rfl, fun i => i.elim0⟩, rfl⟩
  unfold wire.get_fps
  step with L as ⟨out, ok, ho⟩
  cases ok
  · simp only [Bool.false_eq_true, if_false, WP.spec_ok] at ho ⊢
    exact ⟨by simp, fun x hx => absurd hx (ho x)⟩
  · simp only [if_true, WP.spec_ok] at ho ⊢
    obtain ⟨x, hx, e⟩ := ho
    refine ⟨fun v hv => by cases hv; exact ⟨x, hx, e⟩, fun y hy => ⟨out, rfl, ?_⟩⟩
    rwa [← encFs_injective h.p_le (e.symm.trans hy)]

theorem digest_at_spec (w : Slice U64) (hl : num(digestWords) ≤ w.length) :
    wire.digest_at w ⦃ d => List.ofFn (digestV d) = (wordsV w.val).take num(digestWords) ⦄ :=
  WP.spec_mono (digest_at_get w hl) fun d hd => by rw [← wordsV_digest, hd, wordsV, wordsV, List.map_take]

theorem digest_eq_spec (a b : Array U64 num(digestWords)#usize) :
    wire.digest_eq a b ⦃ r => r = true ↔ digestV a = digestV b ⦄ := by
  unfold wire.digest_eq
  step with differ_spec as ⟨x, _, hx⟩
  step as ⟨y, hy⟩
  rw [decide_eq_true_eq, hy, hx]

theorem header_eq (h : Ctx.WF cx C) : C.header = [(1#u8).bv, cx.s.id.bv] := by
  rw [Consts.header, ← h.num.id]
  congr 2
  exact (BitVec.ofNat_toNat _ cx.s.id.bv).trans (BitVec.setWidth_eq _)

theorem header_spec (h : Ctx.WF cx C) : wire.header cx ⦃ o => bytesV o.val = C.header ⦄ := by
  unfold wire.header wire.VERSION
  step*
  rw [header_eq h]; simp [*, bytesV]

theorem header_ok_spec (h : Ctx.WF cx C) (b : Slice U8) :
    wire.header_ok cx b ⦃ r => r = true ↔ (bytesV b.val).take 2 = C.header ⦄ := by
  rw [header_eq h]
  unfold wire.header_ok wire.VERSION
  have key : ∀ l : List U8, (bytesV l).take 2 = [(1#u8).bv, cx.s.id.bv] ↔
      ∃ h : 2 ≤ l.length, l[0] = 1#u8 ∧ l[1] = cx.s.id := by
    intro l
    match l with
    | [] => simp [bytesV]
    | [_] => simp [bytesV]
    | x :: y :: r => simp [bytesV, UScalar.eq_equiv_bv_eq]
  have bits : ∀ x y z w : U8, ((x ^^^ y) ||| (z ^^^ w) = 0#u8) ↔ x = y ∧ z = w := by
    intro x y z w
    simp only [UScalar.eq_equiv_bv_eq, UScalar.bv_or, UScalar.bv_xor]
    exact BitVec.or_eq_zero_iff.trans (and_congr BitVec.xor_eq_zero_iff BitVec.xor_eq_zero_iff)
  rw [key]
  dsimp only
  split
  · step*
  · step as ⟨x, hx⟩
    step as ⟨i1, h1⟩
    step as ⟨y, hy⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨r, hr⟩
    have e : i3 = (x ^^^ 1#u8) ||| (y ^^^ cx.s.id) := by
      simp only [UScalar.eq_equiv_bv_eq, UScalar.bv_or, UScalar.bv_xor, *]
    rw [hr, decide_eq_true_iff, e, bits, hx, hy]
    exact ⟨fun h => ⟨by scalar_tac, h⟩, fun h => h.2⟩

end Sylvanite.Impl
