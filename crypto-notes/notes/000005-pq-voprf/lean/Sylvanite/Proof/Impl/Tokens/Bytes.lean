import Sylvanite.Spec.Lemmas.Code.Tokens.Bytes
import Sylvanite.Gen.Tokens.Bytes
import Sylvanite.Proof.Impl.HashView
import Sylvanite.Proof.Math.Tokens.Bytes
/-! bytes.rs of code/tokens. -/
open Aeneas Aeneas.Std sylvanite_tokens

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

theorem bytesV_inj {a b : List U8} : bytesV a = bytesV b ↔ a = b :=
  List.map_inj_right fun _ _ h => U8.bv_eq_imp_eq _ _ h
@[simp] theorem bytesV_len (a : List U8) : (bytesV a).length = a.length := List.length_map _
@[simp] theorem bytesV_app (a b : List U8) : bytesV (a ++ b) = bytesV a ++ bytesV b := List.map_append
theorem bytesV_take (n : ℕ) (a : List U8) : bytesV (a.take n) = (bytesV a).take n := List.map_take
theorem bytesV_drop (n : ℕ) (a : List U8) : bytesV (a.drop n) = (bytesV a).drop n := List.map_drop
theorem bytesV_get (a : List U8) (i : ℕ) : (bytesV a)[i]! = (a[i]!).bv := by
  by_cases h : i < a.length
  · simp [bytesV, h]
  · simp [bytesV, h]; rfl
theorem bv_of_val {x : U8} {n : ℕ} (h : x.val = n % 256) : x.bv = BitVec.ofNat 8 n :=
  BitVec.eq_of_toNat_eq (by simpa using h)

@[step] theorem extend_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (fun _ _ => rfl))
  rw [dif_pos h]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all

theorem to_vec_spec (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl)
  rintro r rfl; rfl

theorem take_succ_eq {a b : List U8} {i : ℕ} (ha : i < a.length) (hb : i < b.length) :
    a.take (i + 1) = b.take (i + 1) ↔ a.take i = b.take i ∧ a[i] = b[i] := by
  rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem hb]
  constructor
  · intro h
    have := List.append_inj' h rfl
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨h, g⟩; rw [h, g]

@[step] theorem eq_spec (a b : Slice U8) : bytes.eq a b ⦃ r => r = decide (bytesV a.val = bytesV b.val) ⦄ := by
  unfold bytes.eq bytes.eq_loop
  simp only [bytesV_inj]
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => a.length - p.2.val + if p.1 then 1 else 0)
    (fun p => p.2.val ≤ a.length ∧
      (p.1 = true ↔ a.length = b.length ∧ a.val.take p.2.val = b.val.take p.2.val))
  · rintro ⟨s, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold bytes.eq_loop.body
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

theorem or_xor_zero (x a b : BitVec 8) : x ||| (a ^^^ b) = 0#8 ↔ x = 0#8 ∧ a = b := by
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

theorem neg_top : ∀ x : BitVec 8, ((0#64 - x.setWidth 64) >>> 63 = 0#64) = (x = 0#8) := by
  decide +kernel

@[step] theorem ct_eq_spec (a b : Slice U8) :
    bytes.ct_eq a b ⦃ r => r = decide (bytesV a.val = bytesV b.val) ⦄ := by
  unfold bytes.ct_eq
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
    have : bytes.ct_eq_loop a b 0#u8 0#usize ⦃ x => (x.bv = 0#8 ↔ a.val = b.val) ⦄ := by
      unfold bytes.ct_eq_loop
      apply loop.spec_decr_nat (fun (p : U8 × Usize) => a.length - p.2.val)
        (fun p => p.2.val ≤ a.length ∧ (p.1.bv = 0#8 ↔ a.val.take p.2.val = b.val.take p.2.val))
      · rintro ⟨s, i⟩ ⟨h1, h2⟩
        dsimp only at h1 h2 ⊢
        unfold bytes.ct_eq_loop.body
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

@[step] theorem listed_spec (l : Slice (alloc.vec.Vec U8)) (x : Slice U8) :
    bytes.listed l x ⦃ r => r = decide (bytesV x.val ∈ l.val.map fun v => bytesV v.val) ⦄ := by
  unfold bytes.listed bytes.listed_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => l.length - p.2.val + if p.1 then 0 else 1)
    (fun p => p.2.val ≤ l.length ∧
      (p.1 = true ↔ bytesV x.val ∈ (l.val.take p.2.val).map fun v => bytesV v.val))
  · rintro ⟨s, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold bytes.listed_loop.body
    split
    · rename_i hs
      simp only [WP.spec_ok]
      symm; rw [decide_eq_true_iff]
      exact List.map_subset _ (List.take_subset _ _) (h2.1 hs)
    · rename_i hs
      dsimp only
      split
      · have hi : i.val < l.val.length := by scalar_tac
        step as ⟨v, hv⟩
        step as ⟨f, hf⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by split <;> scalar_tac⟩
        rw [hj, List.take_succ_eq_append_getElem hi, List.map_append, List.mem_append, ← h2, hf, ← hv]
        simp [hs, eq_comm, alloc.vec.Vec.deref]
      · have e : i.val = l.val.length := by scalar_tac
        simp only [WP.spec_ok]
        rw [e, List.take_length] at h2
        symm; rw [decide_eq_false_iff_not, ← h2]; exact hs
  · simp

@[step] theorem starts_with_spec (a head : Slice U8) :
    bytes.starts_with a head ⦃ r => r = decide (bytesV head.val <+: bytesV a.val) ⦄ := by
  unfold bytes.starts_with
  dsimp only
  split
  · step as ⟨s, hs⟩
    step as ⟨r, hr⟩
    rw [hr, hs]
    congr 1
    rw [List.prefix_iff_eq_take, bytesV_len, ← bytesV_take]
    simp [eq_comm]
  · simp only [WP.spec_ok]
    symm; rw [decide_eq_false_iff_not]
    intro h; have := h.length_le; simp only [bytesV_len] at this; scalar_tac

@[step] theorem lower_spec (a : Slice U8) : bytes.lower a ⦃ r => bytesV r.val = lower (bytesV a.val) ⦄ := by
  unfold bytes.lower bytes.lower_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U8 × Usize) => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ bytesV p.1.val = lower (bytesV (a.val.take p.2.val)))
  · rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    have hl : o.val.length = i.val := by
      have := congrArg List.length h2; simp at this; scalar_tac
    unfold bytes.lower_loop.body
    dsimp only
    split
    · have hi : i.val < a.val.length := by scalar_tac
      step as ⟨c, hc⟩
      have key : ∀ (y : U8) (o' : List U8), o' = o.val ++ [y] →
          y.bv = (if 65 ≤ c.val ∧ c.val ≤ 90 then c.bv + 32 else c.bv) →
          bytesV o' = lower (bytesV (a.val.take (i.val + 1))) := by
        rintro y _ rfl hy
        rw [List.take_succ_eq_append_getElem hi, ← hc, bytesV_app, bytesV_app, h2]
        simp [lower, hy]
      split
      · split
        · step as ⟨d, hd⟩
          step*
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [i2_post]
          refine key d _ out1_post ?_
          rw [if_pos (by scalar_tac)]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add]; scalar_tac
        · step*
      · step*
    · have e : i.val = a.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rwa [e, List.take_length] at h2
  · simp [lower]

@[step] theorem join_spec (a b : Slice U8) (h : a.length + b.length ≤ Usize.max) :
    bytes.join a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold bytes.join
  step with to_vec_spec as ⟨o, ho⟩
  step as ⟨r, hr⟩
  rw [hr, ho]

theorem hex_digit : ∀ d < 16, (ascii "0123456789abcdef")[d]! =
    BitVec.ofNat 8 (if d < 10 then d + 48 else d + 87) := by decide +kernel

@[step] theorem hex_spec (a : Slice U8) (h : 2 * a.length ≤ Usize.max) :
    bytes.hex a ⦃ r => bytesV r.val = hex (bytesV a.val) ⦄ := by
  unfold bytes.hex bytes.hex_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U8 × Usize) => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ bytesV p.1.val = hex (bytesV (a.val.take p.2.val)))
  · rintro ⟨o, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    have hl : o.val.length = 2 * i.val := by
      have := congrArg List.length h2; simp at this; scalar_tac
    unfold bytes.hex_loop.body
    dsimp only
    split
    · have hi : i.val < a.val.length := by scalar_tac
      step as ⟨c, hc⟩
      step as ⟨u, hu⟩
      step as ⟨l, hl'⟩
      have hu : u.val = c.val / 16 := by rw [hu, Nat.shiftRight_eq_div_pow]
      have hl' : l.val = c.val % 16 := by rw [hl']; exact Nat.and_two_pow_sub_one_eq_mod _ 4
      have hc' : c.val < 256 := by scalar_tac
      have key : ∀ (x y : U8) (o' : List U8), o' = o.val ++ [x] ++ [y] →
          x.val = (if u.val < 10 then u.val + 48 else u.val + 87) →
          y.val = (if l.val < 10 then l.val + 48 else l.val + 87) →
          bytesV o' = hex (bytesV (a.val.take (i.val + 1))) := by
        rintro x y _ rfl hx hy
        rw [List.take_succ_eq_append_getElem hi, ← hc, bytesV_app, bytesV_app, bytesV_app, h2]
        simp only [hex, List.flatMap_append, bytesV_cons, bytesV_nil, List.flatMap_cons, List.flatMap_nil,
          UScalar.bv_toNat, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
        rw [hex_digit _ (by omega), hex_digit _ (by omega), ← hu, ← hl', ← hx, ← hy]
        simp
      split <;> step as ⟨x, hx⟩ <;> step as ⟨o1, ho1⟩ <;>
        (have : o1.val.length = 2 * i.val + 1 := by rw [ho1]; simp [hl]) <;>
        split <;> step as ⟨y, hy⟩ <;> step as ⟨o2, ho2⟩ <;> step as ⟨j, hj⟩ <;>
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩ <;> rw [hj] <;>
        refine key x y _ (by rw [ho2, ho1]) ?_ ?_ <;> split <;> scalar_tac
    · have e : i.val = a.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rwa [e, List.take_length] at h2
  · simp [hex]

@[step] theorem decimal_spec (x : U64) : bytes.decimal x ⦃ r => bytesV r.val = decimal x.val ⦄ := by
  unfold bytes.decimal
  have : bytes.decimal_loop (alloc.vec.Vec.new U8) x ⦃ o y => y.val < 10 ∧
      decimal y.val ++ (bytesV o.val).reverse = decimal x.val ⦄ := by
    unfold bytes.decimal_loop
    apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U8 × U64) => p.2.val)
      (fun p => decimal p.2.val ++ (bytesV p.1.val).reverse = decimal x.val)
    · rintro ⟨o, y⟩ h2
      dsimp only at h2 ⊢
      have hl : o.val.length ≤ 20 := by
        have := congrArg List.length h2
        have := length_decimal (x := x.val) (by scalar_tac)
        simp at *; omega
      unfold bytes.decimal_loop.body
      split
      · step*
        refine ⟨?_, by scalar_tac⟩
        rw [← h2, decimal_step y.val, if_neg (by scalar_tac), y1_post, out1_post,
          ← bv_of_val (x := i2) (by scalar_tac)]
        simp
      · simp only [WP.spec_ok]; exact ⟨by scalar_tac, h2⟩
    · simp
  step with this as ⟨o, y, hy, ho⟩
  have hl : o.val.length ≤ 20 := by
    have := congrArg List.length ho
    have := length_decimal (x := x.val) (by scalar_tac)
    simp at *; omega
  step*
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, core.slice.Slice.reverse]
  rw [← ho, decimal_step, if_pos hy, ← bv_of_val (x := i1) (by scalar_tac)]
  refine (WP.spec_ok _).2 ?_
  have : out1.slice.val = o.val ++ [i1] := out1_post
  simp [alloc.vec.Vec.val, this, bytesV]

/-- The value of a string of digits. -/
private abbrev dv (s : Bytes) : ℕ := s.foldl (fun x c => 10 * x + (c.toNat - 48)) 0

private theorem dv_le (s t : Bytes) : dv s ≤ dv (s ++ t) := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t c ih =>
    rw [← List.append_assoc, dv, dv, List.foldl_append]; simp only [dv] at ih; simp only [List.foldl]; omega

@[step] theorem add_digit_spec (x : U64) (c : U8) : bytes.add_digit x c ⦃ r => match r with
    | none => ¬ (48 ≤ c.val ∧ c.val ≤ 57 ∧ 10 * x.val + (c.val - 48) < 2 ^ 64)
    | some y => 48 ≤ c.val ∧ c.val ≤ 57 ∧ y.val = 10 * x.val + (c.val - 48) ⦄ := by
  unfold bytes.add_digit
  have : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  step*

@[step] theorem parse_decimal_spec (a : Slice U8) :
    bytes.parse_decimal a ⦃ r => r.map (·.val) = parseDecimal (bytesV a.val) ⦄ := by
  unfold bytes.parse_decimal
  have : bytes.parse_decimal_loop a (a.len > 0#usize) 0#u64 0#usize ⦃ ok x =>
      (if ok then some x.val else none) = parseDecimal (bytesV a.val) ⦄ := by
    unfold bytes.parse_decimal_loop
    apply loop.spec_decr_nat (fun (p : Bool × U64 × Usize) => a.length - p.2.2.val + if p.1 then 1 else 0)
      (fun p => p.2.2.val ≤ a.length ∧ (p.1 = false → parseDecimal (bytesV a.val) = none) ∧
        (p.1 = true → a.val ≠ [] ∧ (∀ c ∈ bytesV (a.val.take p.2.2.val), 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧
          p.2.1.val = dv (bytesV (a.val.take p.2.2.val))))
    · rintro ⟨s, x, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold bytes.parse_decimal_loop.body
      split
      · rename_i hs
        obtain ⟨g1, g2, g3⟩ := h3 hs
        dsimp only
        split
        · have hi : i.val < a.val.length := by scalar_tac
          step as ⟨c, hc⟩
          have ht : bytesV (a.val.take (i.val + 1)) = bytesV (a.val.take i.val) ++ [c.bv] := by
            rw [List.take_succ_eq_append_getElem hi, ← hc]; simp
          have hm : c.bv ∈ bytesV a.val := List.mem_map_of_mem (hc ▸ List.getElem_mem hi)
          have hd : dv (bytesV (a.val.take (i.val + 1))) = 10 * x.val + (c.val - 48) := by
            rw [ht, dv, List.foldl_append, g3]; simp
          have bad : ¬ (48 ≤ c.val ∧ c.val ≤ 57 ∧ 10 * x.val + (c.val - 48) < 2 ^ 64) →
              parseDecimal (bytesV a.val) = none := fun hb => if_neg fun ⟨_, k1, k2⟩ => hb (by
            have := k1 _ hm
            have e := dv_le (bytesV (a.val.take (i.val + 1))) (bytesV (a.val.drop (i.val + 1)))
            rw [← bytesV_app, List.take_append_drop, hd] at e
            simp only [UScalar.bv_toNat] at this
            exact ⟨this.1, this.2, lt_of_le_of_lt e k2⟩)
          step as ⟨o, ho⟩
          split
          · step as ⟨j, hj⟩
            exact ⟨by scalar_tac, fun _ => bad ho, by simp, by simp; scalar_tac⟩
          · step as ⟨j, hj⟩
            refine ⟨by scalar_tac, by simp, fun _ => ⟨g1, ?_, ?_⟩, by simp; scalar_tac⟩
            · rw [hj, ht]
              intro d hd
              rcases List.mem_append.1 hd with k | k
              · exact g2 d k
              · rw [List.mem_singleton.1 k]; exact ⟨ho.1, ho.2.1⟩
            · rw [hj, hd]; exact ho.2.2
        · have e : i.val = a.val.length := by scalar_tac
          simp only [WP.spec_ok]
          rw [e, List.take_length] at g2 g3
          refine (if_pos ⟨by simpa [bytesV] using g1, g2, ?_⟩).trans (congrArg some g3.symm) |>.symm
          rw [← dv, ← g3]; scalar_tac
      · rename_i hs
        simp only [WP.spec_ok]
        exact (h2 (by simpa using hs)).symm
    · refine ⟨by simp, fun h => if_neg fun k => k.1 (?_ : bytesV a.val = []), fun h => ⟨(?_ : a.val ≠ []), by simp, by simp⟩⟩
      · have : 0 < a.val.length := by scalar_tac
        exact List.ne_nil_of_length_pos this
      · have : a.val.length = 0 := by scalar_tac
        simp [List.length_eq_zero_iff.1 this]
  step with this as ⟨ok, x, hx⟩
  split <;> simp_all

theorem toBE (n : ℕ) (x : BitVec (8 * n)) : x.toBEBytes = be n x.toNat := by
  rw [BitVec.toBEBytes, be, List.map_reverse, List.reverse_inj]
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

theorem be_u16 (x : BitVec 16) : x.toBEBytes = be 2 x.toNat := toBE 2 x
theorem be_u64 (x : BitVec 64) : x.toBEBytes = be 8 x.toNat := toBE 8 x

theorem bytesV_mk (l : List (BitVec 8)) : bytesV (l.map (@UScalar.mk .U8)) = l := by
  simp [bytesV, Function.comp_def]

@[step] theorem put16_spec (out : alloc.vec.Vec U8) (x : U16) (h : out.length + 2 ≤ Usize.max) :
    bytes.put16 out x ⦃ r => bytesV r.val = bytesV out.val ++ be 2 x.val ∧ r.length = out.length + 2 ⦄ := by
  unfold bytes.put16
  step*
  have : bytesV s.val = be 2 x.val := by rw [s_post]; simp only [Array.val_to_slice, a_post]; exact (bytesV_mk _).trans (be_u16 _)
  have hl := congrArg List.length this
  simp_all

@[step] theorem put64_spec (out : alloc.vec.Vec U8) (x : U64) (h : out.length + 8 ≤ Usize.max) :
    bytes.put64 out x ⦃ r => bytesV r.val = bytesV out.val ++ be 8 x.val ∧ r.length = out.length + 8 ⦄ := by
  unfold bytes.put64
  step*
  have : bytesV s.val = be 8 x.val := by rw [s_post]; simp only [Array.val_to_slice, a_post]; exact (bytesV_mk _).trans (be_u64 _)
  have hl := congrArg List.length this
  simp_all

@[step] theorem put_vec16_spec (out : alloc.vec.Vec U8) (x : Slice U8) (hx : x.length < 2 ^ 16)
    (h : out.length + 2 + x.length ≤ Usize.max) :
    bytes.put_vec16 out x ⦃ r => bytesV r.val = bytesV out.val ++ vec16 (bytesV x.val) ∧
      r.length = out.length + 2 + x.length ⦄ := by
  unfold bytes.put_vec16
  step*
  have : i1.val = x.val.length := by scalar_tac
  simp_all [vec16]

@[step] theorem take_spec (b : Slice U8) (n : Usize) :
    bytes.take b n ⦃ r => match r with
      | none => b.length < n.val
      | some (x, rest) => n.val ≤ b.length ∧ x.val = b.val.take n.val ∧ rest.val = b.val.drop n.val ⦄ := by
  unfold bytes.take
  step*
  exact ⟨by scalar_tac, by simp [s_post, List.slice], s1_post⟩

set_option maxHeartbeats 2000000 in
@[step] theorem get64_spec (b : Slice U8) :
    bytes.get64 b ⦃ r => match r with
      | none => b.length < 8
      | some (x, rest) => 8 ≤ b.length ∧ rest.val = b.val.drop 8 ∧
          bytesV b.val = be 8 x.val ++ bytesV rest.val ⦄ := by
  unfold bytes.get64
  have c : ∀ x : U8, (UScalar.cast .U64 x).val = x.val ∧ x.val < 256 := fun x => by scalar_tac
  step*
  refine ⟨by scalar_tac, s_post, ?_⟩
  have e : ∀ i (h : i < b.val.length), b.val.drop i = b.val[i] :: b.val.drop (i + 1) :=
    fun i h => List.drop_eq_getElem_cons h
  rw [s_post]
  conv_lhs => rw [← List.drop_zero (l := b.val), e 0 (by scalar_tac), e 1 (by scalar_tac), e 2 (by scalar_tac),
    e 3 (by scalar_tac), e 4 (by scalar_tac), e 5 (by scalar_tac), e 6 (by scalar_tac), e 7 (by scalar_tac)]
  simp only [bytesV_cons, be_succ, List.cons_append, List.cons.injEq]
  refine ⟨bv_of_val ?_, bv_of_val ?_, bv_of_val ?_, bv_of_val ?_, bv_of_val ?_, bv_of_val ?_, bv_of_val ?_,
    bv_of_val ?_, rfl⟩ <;> scalar_tac

end Sylvanite.Impl.Tok
