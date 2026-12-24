import Sylvanite.Spec.Lemmas.Code.Pw.Strings
import Sylvanite.Proof.Impl.Pw.Defs
import Sylvanite.Gen.Pw.Fail
import Sylvanite.Gen.Pw.Strings
/-! fail.rs and strings.rs of code/pw. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
variable {α : Type}

theorem bytesV_inj {a b : List U8} : bytesV a = bytesV b ↔ a = b :=
  List.map_inj_right fun _ _ h => U8.bv_eq_imp_eq _ _ h
@[simp] theorem bytesV_len (a : List U8) : (bytesV a).length = a.length := List.length_map _
@[simp] theorem bytesV_app (a b : List U8) : bytesV (a ++ b) = bytesV a ++ bytesV b := List.map_append
@[simp] theorem bytesV_eq_nil {a : List U8} : bytesV a = [] ↔ a = [] := List.map_eq_nil_iff
theorem bytesV_take (n : ℕ) (a : List U8) : bytesV (a.take n) = (bytesV a).take n := List.map_take
theorem bytesV_drop (n : ℕ) (a : List U8) : bytesV (a.drop n) = (bytesV a).drop n := List.map_drop
theorem bytesV_slice (i j : ℕ) (a : List U8) : bytesV (a.slice i j) = ((bytesV a).drop i).take (j - i) := by
  rw [List.slice, bytesV_take, bytesV_drop]
theorem bytesV_mk (l : List (BitVec 8)) : bytesV (l.map (@UScalar.mk .U8)) = l := by
  simp [bytesV, Function.comp_def]
theorem bv_of_val {x : U8} {n : ℕ} (h : x.val = n % 256) : x.bv = BitVec.ofNat 8 n :=
  BitVec.eq_of_toNat_eq (by simpa using h)
@[simp] theorem deref_val {T} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]
theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

@[simp] theorem residual_err {T E} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
      (core.convert.FromSame E) (.Err e) = .ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- An error passes through a change of view. -/
theorem resV_err_eq {ρ} {v : ρ → α} {e} {x : Except Err α} (h : resV v (.Err e) = some x) :
    ∃ e', errV e = some e' ∧ x = .error e' := by
  simp only [resV_err, Option.map_eq_some_iff] at h
  obtain ⟨e', h, rfl⟩ := h; exact ⟨e', h, rfl⟩

@[step] theorem extend_spec (v : Buf) (s : Str) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (fun _ _ => rfl))
  rw [dif_pos h]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all

theorem to_vec_spec (s : Str) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl)
  rintro r rfl; rfl

@[step] theorem check_spec (e : fail.Error) (b : Bool) :
    fail.check e b ⦃ r => r = if b then .Ok () else .Err e ⦄ := by
  cases b <;> simp [fail.check]
private theorem take_succ_eq {a b : List U8} {i : ℕ} (ha : i < a.length) (hb : i < b.length) :
    a.take (i + 1) = b.take (i + 1) ↔ a.take i = b.take i ∧ a[i] = b[i] := by
  rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem hb]
  constructor
  · intro h
    have := List.append_inj' h rfl
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨h, g⟩; rw [h, g]

private theorem or_xor_zero (x a b : BitVec 8) : x ||| (a ^^^ b) = 0#8 ↔ x = 0#8 ∧ a = b := by
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

private theorem neg_top : ∀ x : BitVec 8, ((0#64 - x.setWidth 64) >>> 63 = 0#64) = (x = 0#8) := by
  decide +kernel

@[step] theorem same_spec (a b : Str) : strings.same a b ⦃ r => r = decide (sV a = sV b) ⦄ := by
  unfold strings.same
  simp only [bytesV_inj]
  split
  · rename_i h
    simp only [WP.spec_ok]
    symm; rw [decide_eq_false_iff_not]
    intro e
    have : a.val.length = b.val.length := by rw [e]
    scalar_tac
  · rename_i h
    have hl : a.val.length = b.val.length := by scalar_tac
    have : strings.same_loop a b 0#u8 0#usize ⦃ x => (x.bv = 0#8 ↔ a.val = b.val) ⦄ := by
      unfold strings.same_loop
      apply loop.spec_decr_nat (fun (p : U8 × Usize) => a.length - p.2.val)
        (fun p => p.2.val ≤ a.length ∧ (p.1.bv = 0#8 ↔ a.val.take p.2.val = b.val.take p.2.val))
      · rintro ⟨s, i⟩ ⟨h1, h2⟩
        dsimp only at h1 h2 ⊢
        unfold strings.same_loop.body
        dsimp only
        split
        · have hi : i.val < a.val.length := by scalar_tac
          have hi' : i.val < b.val.length := by scalar_tac
          step as ⟨x, hx⟩
          step as ⟨y, hy⟩
          step as ⟨z, _, hz⟩
          step as ⟨w, _, hw⟩
          step as ⟨j, hj⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hj, take_succ_eq hi hi', ← hx, ← hy, ← h2]
          refine (hw ▸ hz ▸ or_xor_zero s.bv x.bv y.bv).trans ?_
          exact and_congr_right fun _ => ⟨U8.bv_eq_imp_eq _ _, fun e => e ▸ rfl⟩
        · have e : i.val = a.val.length := by scalar_tac
          simp only [WP.spec_ok]
          rw [e, List.take_length, hl, List.take_length] at h2
          exact h2
      · exact ⟨by simp, by simp⟩
    step with this as ⟨x, hx⟩
    step*
    rw [decide_eq_decide, ← hx, ← neg_top x.bv]
    have : i4.bv = (0#64 - x.bv.setWidth 64) >>> 63 := by
      refine i4_post1.trans ?_
      rw [i3_post, i2_post]; simp [core.num.U64.wrapping_sub]
    rw [← this, i5_post]
    exact ⟨fun e => e ▸ rfl, U64.bv_eq_imp_eq _ _⟩

@[step] theorem eq_spec (a b : Str) : strings.eq a b ⦃ r => r = decide (sV a = sV b) ⦄ := by
  unfold strings.eq strings.eq_loop
  simp only [bytesV_inj]
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => a.length - p.2.val + if p.1 then 1 else 0)
    (fun p => p.2.val ≤ a.length ∧
      (p.1 = true ↔ a.length = b.length ∧ a.val.take p.2.val = b.val.take p.2.val))
  · rintro ⟨s, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold strings.eq_loop.body
    split
    · rename_i hs
      obtain ⟨h3, h4⟩ := h2.1 hs
      dsimp only
      split
      · have hi : i.val < a.val.length := by scalar_tac
        have hi' : i.val < b.val.length := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by split <;> scalar_tac⟩
        rw [hj, take_succ_eq hi hi', hx, hy]; simp [h3, h4]
      · have e : i.val = a.val.length := by scalar_tac
        simp only [WP.spec_ok]
        rw [e, List.take_length, show a.val.length = b.val.length from h3, List.take_length] at h4
        simp [h4]
    · rename_i hs
      simp only [WP.spec_ok]
      symm; rw [decide_eq_false_iff_not]
      intro e; exact hs (h2.2 ⟨by simp [Slice.length, e], by rw [e]⟩)
  · refine ⟨by simp, ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro h; exact ⟨by scalar_tac, by simp⟩
    · intro h; have := h.1; scalar_tac

@[step] theorem xor_spec (a b : Str) (h : a.length ≤ b.length) :
    strings.xor a b ⦃ r => bV r = Pw.xor (sV a) (sV b) ∧ r.length = a.length ⦄ := by
  unfold strings.xor
  step with to_vec_spec as ⟨o, ho⟩
  unfold strings.xor_loop
  apply loop.spec_decr_nat (fun (p : Buf × Usize) => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ p.1.length = a.length ∧ ∀ j < a.length,
      (p.1.val[j]!).bv = if j < p.2.val then (a.val[j]!).bv ^^^ (b.val[j]!).bv else (a.val[j]!).bv)
  · rintro ⟨o, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold strings.xor_loop.body
    dsimp only
    split
    · have hi : i.val < a.val.length := by scalar_tac
      step as ⟨y, hy⟩
      step as ⟨x, back, hx, hb⟩
      step as ⟨z, _, hz⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, by simp [hb]; scalar_tac, fun k hk => ?_, by scalar_tac⟩
      have hi' : i.val < o.val.length := by scalar_tac
      have hi'' : i.val < b.val.length := by scalar_tac
      by_cases e : k = i.val
      · have := h3 k hk
        subst e
        simp_all
      · have := h3 k hk
        have e' : (k < j.val) = (k < i.val) := by rw [hj]; apply propext; omega
        simp only [e', ← this, hb]
        simp [List.getElem!_eq_getElem?_getD, Ne.symm e]
    · have e : i.val = a.val.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, h2⟩
      have h2' : o.val.length = a.val.length := h2
      have h' : a.val.length ≤ b.val.length := h
      apply List.ext_getElem (by simp [Pw.xor]; omega)
      intro k k1 k2
      have hk : k < a.val.length := by simpa [h2'] using k1
      have := h3 k hk
      simp only [e, hk, if_true] at this
      simpa [Pw.xor, bytesV, hk, h2', lt_of_lt_of_le hk h'] using this
  · simp [ho]

@[step] theorem join_spec (a b : Str) (h : a.length + b.length < 2 ^ 31) :
    strings.join a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold strings.join
  step with to_vec_spec as ⟨o, ho⟩
  step as ⟨r, hr⟩
  rw [hr, ho]

@[step] theorem put8_spec (o : Buf) (f : Str) (h : o.length < 2 ^ 31) :
    strings.put8 o f ⦃ r o' => if f.length < 256 then r = .Ok () ∧ Pw.put8 (sV f) = .ok (BitVec.ofNat 8 f.length :: sV f) ∧
      bV o' = bV o ++ BitVec.ofNat 8 f.length :: sV f ∧ o'.length = o.length + 1 + f.length
      else r = .Err .Malformed ∧ Pw.put8 (sV f) = .error .malformed ∧ o' = o ⦄ := by
  unfold strings.put8
  dsimp only
  split
  · have hf : f.val.length < 256 := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨o1, h1⟩
    have : o1.val.length + f.val.length ≤ Usize.max := by rw [h1]; simp; scalar_tac
    step as ⟨o2, h2⟩
    have : x.bv = BitVec.ofNat 8 f.val.length := bv_of_val (by scalar_tac)
    simp [hf, Pw.put8, h2, h1, this, bV, pure, Except.pure]; omega
  · have hf : ¬ f.val.length < 256 := by scalar_tac
    simp [hf, Pw.put8]; rfl

private theorem toLE (n : ℕ) (x : BitVec (8 * n)) :
    x.toLEBytes = (List.range n).map fun i => BitVec.ofNat 8 (x.toNat / 256 ^ i) := by
  induction n with
  | zero => rw [BitVec.toLEBytes]; simp
  | succ n ih =>
    rw [BitVec.toLEBytes, if_pos (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    have := ih ((x >>> 8).setWidth (8 * n))
    congr 1
    · apply BitVec.eq_of_toNat_eq; simp
    · refine this.trans (List.map_congr_left fun i _ => ?_)
      have h : x.toNat / 256 < 2 ^ (8 * n) :=
        Nat.div_lt_of_lt_mul (x.isLt.trans_eq (by ring))
      simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h, Nat.div_div_eq_div_mul, pow_succ']

theorem be_u32 (x : BitVec 32) : x.toBEBytes = be32 x.toNat := by
  rw [BitVec.toBEBytes, toLE 4 x]; simp [be32, List.range_succ]

theorem le_u64 (x : BitVec 64) : x.toLEBytes = le64 x.toNat := by
  rw [toLE 8 x, le64, Fips202.bytesOfLane]
  refine List.map_congr_left fun i _ => BitVec.eq_of_toNat_eq ?_
  simp [Nat.shiftRight_eq_div_pow, pow_mul]

private theorem fromLE (l : Bytes) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b r => 256 * r + b.toNat) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    have h1 := b.isLt
    have h2 := (BitVec.fromLEBytes l).isLt
    have p : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 256 := by rw [Nat.mul_succ, pow_add]; rfl
    rw [List.foldr_cons, ← ih, BitVec.fromLEBytes]
    simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, List.length_cons, p]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := (BitVec.fromLEBytes l).toNat) (by omega),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]
    ring

theorem fromBE (l : Bytes) : (BitVec.fromBEBytes l).toNat = ofBe l := by
  rw [BitVec.fromBEBytes, BitVec.toNat_cast, fromLE, List.foldr_reverse, ofBe]

@[simp] theorem length_le64 (n : ℕ) : (le64 n).length = 8 := by simp [le64, Fips202.bytesOfLane]

@[step] theorem put_u32_spec (o : Buf) (x : U32) (h : o.length < 2 ^ 31) :
    strings.put_u32 o x ⦃ o' => bV o' = bV o ++ be32 x.val ∧ o'.length = o.length + 4 ⦄ := by
  unfold strings.put_u32
  step*
  have : bytesV s.val = be32 x.val := by
    rw [s_post]; simp only [Array.val_to_slice, a_post]; exact (bytesV_mk _).trans (be_u32 _)
  have hl := congrArg List.length this
  rw [bytesV_len] at hl
  simp only [bV, o'_post, bytesV_app, this, alloc.vec.Vec.length, List.length_append, hl, length_be32, and_self]

@[step] theorem put32_spec (o : Buf) (f : Str) (h : o.length + f.length < 2 ^ 31) :
    strings.put32 o f ⦃ o' => bV o' = bV o ++ Pw.put32 (sV f) ∧ o'.length = o.length + 4 + f.length ⦄ := by
  unfold strings.put32
  step*
  have : i1.val = f.val.length := by scalar_tac
  simp only [bV, alloc.vec.Vec.length] at *
  simp [o'_post, out1_post, out1_post1, this, Pw.put32]

/-- A reader computes the parser `p`; the rest is a suffix. -/
def Reads {ρ} (x : Result (Res (ρ × Str))) (b : Str) (p : Parser α) (v : ρ → α) (ok : ρ → Prop := fun _ => True) : Prop :=
  x ⦃ r => resV (Prod.map v sV) r = some (p (sV b)) ∧ ∀ o, r = .Ok o → o.2.val <:+ b.val ∧ ok o.1 ⦄

theorem take_spec (b : Str) (n : Usize) :
    Reads (strings.take b n) b (Pw.take n.val) sV fun a => a.length = n.val ∧ a.val = b.val.take n.val := by
  unfold Reads strings.take
  dsimp only
  split
  · have hn : n.val ≤ b.val.length := by scalar_tac
    step as ⟨s, t, h1, h2, h3, h4⟩
    simp [Pw.take, hn, sV, h3, h4, bytesV_take, bytesV_drop, List.drop_suffix]; rfl
  · have hn : ¬ n.val ≤ b.val.length := by scalar_tac
    simp [Pw.take, hn, errV]; rfl

theorem num_eq (n : ℕ) (b : Bytes) :
    num n b = if n ≤ b.length then .ok (ofBe (b.take n), b.drop n) else .error .malformed := by
  unfold num Pw.take
  simp only [Functor.map, StateT.map]
  split <;> rfl

theorem get8_spec (b : Str) : Reads (strings.get8 b) b (num 1) (·.val) := by
  unfold Reads strings.get8
  dsimp only
  split
  · have hn : ¬ 1 ≤ b.val.length := by scalar_tac
    simp [num_eq, hn, errV]
  · have hn : 1 ≤ b.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨s, hs⟩
    have e : (bytesV b.val).take 1 = [x.bv] :=
      List.ext_getElem (by simp; omega) fun i h1 h2 => by
        obtain rfl : i = 0 := by simpa using h2
        simp [bytesV, hx]
    simp only [num_eq, sV, resV_ok, Prod.map, hs, bytesV_len, hn, if_true, bytesV_drop, e]
    simp [ofBe, hs, List.tail_suffix]

theorem get32_spec (b : Str) : Reads (strings.get32 b) b (num 4) (·.val) := by
  unfold Reads strings.get32
  dsimp only
  split
  · have hn : ¬ 4 ≤ b.val.length := by scalar_tac
    simp [num_eq, hn, errV]
  · have hn : 4 ≤ b.val.length := by scalar_tac
    step*
    have : i5.val = ofBe [i1.bv, i2.bv, i3.bv, i4.bv] := by
      rw [← fromBE]; exact congrArg BitVec.toNat i5_post
    have e : (bytesV b.val).take 4 = [i1.bv, i2.bv, i3.bv, i4.bv] :=
      List.ext_getElem (by simp; omega) fun i h1 h2 => by
        have : i < 4 := by simpa using h2
        interval_cases i <;> simp [bytesV, i1_post, i2_post, i3_post, i4_post]
    simp only [num_eq, sV, resV_ok, Prod.map, s_post, bytesV_len, hn, if_true, bytesV_drop, this, e]
    simp [s_post, List.drop_suffix]

theorem parser_bind {β} (p : Parser α) (f : α → Parser β) (b : Bytes) :
    (p >>= f) b = (p b).bind fun o => f o.1 o.2 := rfl
theorem parser_pure (a : α) (b : Bytes) : (pure a : Parser α) b = .ok (a, b) := rfl
theorem parser_pure' (a : α) (b : Bytes) : (StateT.pure a : Parser α) b = .ok (a, b) := rfl
theorem parser_throw (e : Err) (b : Bytes) : (throw e : Parser α) b = .error e := rfl
theorem parser_get (b : Bytes) : (get : Parser Bytes) b = .ok (b, b) := rfl

private theorem field_tail {T} (b rest : Str) (n : ℕ) (m : UScalar T) (hT : T.numBits ≤ 32)
    (h1 : .ok (m.val, sV rest) = num n (sV b)) (h2 : rest.val <:+ b.val) :
    Reads (do let i ← lift (UScalar.cast .Usize m); strings.take rest i) b (num n >>= Pw.take) sV
      fun a => a.length < 2 ^ T.numBits ∧ a.length ≤ b.length := by
  unfold Reads
  step as ⟨i, hi⟩
  have hi' : i.val = m.val := by
    rw [hi, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (m.hBounds.trans_le (Nat.pow_le_pow_right (by omega) (hT.trans (by
      cases System.Platform.numBits_eq <;> simp_all))))
  apply WP.spec_mono (take_spec rest i)
  rintro r ⟨g1, g2⟩
  refine ⟨by rw [g1, parser_bind, ← h1, hi']; rfl, fun o ho => ?_⟩
  obtain ⟨k1, k2, k3⟩ := g2 o ho
  refine ⟨k1.trans h2, by rw [k2, hi']; exact m.hBounds, ?_⟩
  have := h2.length_le
  have : o.1.val.length ≤ rest.val.length := by rw [k3]; simp
  simp only [Slice.length] at *; omega

theorem field8_spec (b : Str) : Reads (strings.field8 b) b Pw.field8 sV fun a => a.length < 256 := by
  unfold Reads strings.field8
  have := get8_spec b; unfold Reads at this
  step with this as ⟨r, h1, h2⟩
  rcases r with ⟨m, rest⟩ | e
  · simp only [branch_ok, bind_tc_ok]
    exact WP.spec_mono (field_tail b rest 1 m (by decide) (Option.some.inj h1) (h2 _ rfl))
      fun _ h => ⟨h.1, fun o ho => ⟨(h.2 o ho).1, (h.2 o ho).2.1⟩⟩
  · obtain ⟨e', k1, k2⟩ := resV_err_eq h1
    simp [Pw.field8, parser_bind, k1, k2, Except.bind]
theorem field32_spec (b : Str) : Reads (strings.field32 b) b Pw.field32 sV fun a => a.length ≤ b.length := by
  unfold Reads strings.field32
  have := get32_spec b; unfold Reads at this
  step with this as ⟨r, h1, h2⟩
  rcases r with ⟨m, rest⟩ | e
  · simp only [branch_ok, bind_tc_ok]
    exact WP.spec_mono (field_tail b rest 4 m (by decide) (Option.some.inj h1) (h2 _ rfl))
      fun _ h => ⟨h.1, fun o ho => ⟨(h.2 o ho).1, (h.2 o ho).2.2⟩⟩
  · obtain ⟨e', k1, k2⟩ := resV_err_eq h1
    simp [Pw.field32, parser_bind, k1, k2, Except.bind]

@[step] theorem end_spec (b : Str) : strings.end b ⦃ r => r = if b.val = [] then .Ok () else .Err .Malformed ⦄ := by
  unfold strings.end
  dsimp only
  split
  · have : b.val = [] := List.length_eq_zero_iff.1 (by scalar_tac)
    simp [this]
  · have : b.val ≠ [] := fun e => by have := congrArg List.length e; scalar_tac
    simp [this]

end Sylvanite.Impl.Pw
