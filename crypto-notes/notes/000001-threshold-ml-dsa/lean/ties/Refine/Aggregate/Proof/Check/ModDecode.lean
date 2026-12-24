import Refine.Aggregate.Proof.Check.Decode
import Refine.Aggregate.Proof.Check.MathClass
import Refine.Aggregate.Proof.Check.ModHeader
import Refine.Aggregate.Proof.Check.ModMathClass
import Refine.Aggregate.Proof.Check.ModMathEntry
open Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Reader.Mod aggregate_verify.forms.two_layer

namespace Refine.Aggregate.Check.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

variable {c : header.Header} {com : Words Nw}

theorem decode_H_le (n : ℕ) : (classOf n).H ≤ 4032 ∧ 8 ≤ (classOf n).ln ∧ (classOf n).ln ≤ 12 := by
  rcases class_cases n with ⟨_, a, b⟩ | ⟨_, _, a, b⟩ | ⟨_, a, b⟩ <;> rw [b, a] <;>
    exact ⟨by norm_num, by norm_num, by norm_num⟩

theorem bitmap_bytes_spec (h : HeaderOk c com) :
    bitmap_bytes c ⦃ r => 1 + r.val = Mod.entryLen (listSize com) ⦄ := by
  unfold bitmap_bytes
  step with indices_a_shard_spec h as ⟨i, hi⟩
  simp only [header.Header.impl.n, bind_tc_ok]
  step as ⟨m, hm⟩
  step as ⟨d, hd⟩
  rw [U32.cast_Usize_val_eq, hd, hm, core.cmp.impls.OrdU32.min_val, hi, h.n, Mod.entryLen]
  rfl

theorem leaves_of_spec (h : HeaderOk c com) (cls : U8) :
    proofs_of c cls ⦃ r => r.map (·.val) = leavesOf (classOf (listSize com)).lc cls.val ⦄ := by
  have key : ∀ one four : U8, one.val ≤ 200 → four.val ≤ 200 →
      (if cls = one then ok (some 1#usize) else do
        let i1 ← one + 2#u8
        if cls = i1 then ok (some 1#usize) else
          if cls = four then ok (some MOST) else do
            let i2 ← four + 2#u8
            if cls = i2 then ok (some MOST) else ok none : Result (Option Usize)) ⦃ r => r.map (·.val) =
      if cls.val = one.val ∨ cls.val = one.val + 2 then some 1
      else if cls.val = four.val ∨ cls.val = four.val + 2 then some 4 else none ⦄ := by
    intro one four h1 h4
    split
    · rename_i e; simp [e]
    · rename_i e
      have e' : cls.val ≠ one.val := by scalar_tac
      step as ⟨i1, hi1⟩
      split
      · rename_i f; simp [f, hi1]
      · rename_i f
        have f' : cls.val ≠ one.val + 2 := by scalar_tac
        split
        · rename_i k; simp [e', f', ← k, MOST]
        · rename_i k
          have k' : cls.val ≠ four.val := by scalar_tac
          step as ⟨i2, hi2⟩
          split
          · rename_i l
            have l' : cls.val = four.val + 2 := by scalar_tac
            simp only [WP.spec_ok]
            rw [if_neg (by omega), if_pos (.inr l')]
            simp [MOST]
          · rename_i l
            have l' : cls.val ≠ four.val + 2 := by scalar_tac
            simp [e', f', k', l']
  unfold proofs_of
  simp only [get_version, h.version, get_version_eq, bind_tc_ok, decide_eq_true_eq, ↓reduceIte,
    header.Header.impl.lc]
  rw [← h.lc]
  split
  · rename_i e
    have : c.lc.val = 8 := by rw [e]; rfl
    rw [leavesOf, this]
    rw [bind_tc_ok]
    exact key 16#u8 20#u8 (by decide) (by decide)
  · rename_i e
    have : c.lc.val = 10 := by rw [e]; rfl
    rw [leavesOf, this]
    rw [bind_tc_ok]
    exact key 24#u8 28#u8 (by decide) (by decide)
  · rename_i e8 e10
    have a : c.lc.val ≠ 8 := fun x => e8 (UScalar.eq_of_val_eq x)
    have b : c.lc.val ≠ 10 := fun x => e10 (UScalar.eq_of_val_eq x)
    rw [leavesOf, if_neg a, if_neg b]
    rw [bind_tc_ok]
    exact key 48#u8 52#u8 (by decide) (by decide)

theorem head_spec (h : HeaderOk c com) (cls : U8) :
    head c cls ⦃ r => r.val = headOf (listSize com) cls.val ⦄ := by
  unfold head
  step with leaves_of_spec h as ⟨o, ho⟩
  simp only [lift, bind_tc_ok]
  have e : (core.option.Option.unwrap_or o MOST).val =
      (leavesOf (classOf (listSize com)).lc cls.val).getD 4 := by
    rw [← ho]; cases o <;> simp [core.option.Option.unwrap_or, MOST]
  have e4 : (leavesOf (classOf (listSize com)).lc cls.val).getD 4 ≤ 4 := by
    rcases x : leavesOf (classOf (listSize com)).lc cls.val with _ | k
    · simp
    · rcases leavesOf_cases x with rfl | rfl <;> simp
  generalize core.option.Option.unwrap_or o MOST = k at e
  have hl := entryLen_le (n := listSize com)
  step with bitmap_bytes_spec h as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hm : k.val * i2.val ≤ 4 * 511 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  rw [hi4, hi3, hi2, hi1, e, headOf]

theorem read_spec (h : HeaderOk c com) (b : Slice U8) (hb : b.length = Mod.entryLen (listSize com)) :
    Entry.read c b ⦃ r => ExactK r ((classOf (listSize com)).Step4 (listSize com) (entryOf (bytes b.val)))
      (· = .Bitmap) fun x => EntOk (listSize com) x ∧ entOf x = entryOf (bytes b.val) ⦄ := by
  have hle := entryLen_le (n := listSize com)
  have hp := entryLen_pos (listSize com)
  obtain ⟨hH, h8, h12⟩ := decode_H_le (listSize com)
  have hh := holds h.opens.2.2.2.1
  unfold Entry.read
  step as ⟨o, ho⟩
  rcases o with _ | ⟨first, map⟩
  · simp only at ho
    simp [Slice.length, ho] at hb
    omega
  simp only at ho
  have hml : map.length ≤ 2 ^ 20 := by
    have := congrArg List.length ho
    simp only [List.length_cons] at this
    scalar_tac
  have ee : entryOf (bytes b.val) = entryFrom first.val (u8s map.val) := by
    rw [entryOf_eq, ho]
    simp [bytes, u8s, Function.comp_def]
  rw [ee]
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift]
  step with indices_a_shard_spec h as ⟨i, hi⟩
  simp only [header.Header.impl.ln, header.Header.impl.n, bind_tc_ok]
  have hln := h.ln
  have hpow : 2 ^ (classOf (listSize com)).ln ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) h12
  have hlow : 2 ^ 8 ≤ 2 ^ (classOf (listSize com)).ln := Nat.pow_le_pow_right (by norm_num) h8
  have hb64 : c.ln.val < System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> omega
  step as ⟨places, hpl⟩
  have epl : places.val = 2 ^ (classOf (listSize com)).ln := by
    rw [hpl, hln, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have esh : (first &&& 15#u8).val = first.val % 16 := by rw [UScalar.val_and]; exact and_fifteen _
  have e4 := core.convert.num.FromUsizeU8.from_val_eq (first &&& 15#u8)
  have ef := U32.cast_Usize_val_eq i
  have en := U32.cast_Usize_val_eq c.n
  generalize core.convert.num.FromUsizeU8.from (first &&& 15#u8) = sh at e4 ⊢
  generalize UScalar.cast .Usize i = full at ef ⊢
  generalize UScalar.cast .Usize c.n = nn at en ⊢
  have hm : sh.val * full.val ≤ 15 * 4032 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i5, hi5⟩
  step as ⟨indices, hindices⟩
  have es : indices.val = (classOf (listSize com)).keysIn (listSize com) (first.val % 16) := by
    rw [hindices, core.cmp.impls.OrdUsize.min_val, bits_sat_sub_val, hi5, e4, esh, ef, en, hi, h.n, indices_eq]
  step as ⟨i7, hi7⟩
  refine WP.spec_bind (bits_spec map indices i7 hml (by omega) (by rw [es, hi7, epl]; exact indices_le hh _)) fun r hr => ?_
  have s4 := step4_iff (classOf (listSize com)) (listSize com) first.val (u8s map.val)
  rw [kept_iff, card_ne_zero, ← es] at s4
  cases r with
  | Err x =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (WP.spec_ok _).2 ⟨fun a => hr.1 ⟨(s4.1 a).1, (s4.1 a).2.1⟩, hr.2⟩
  | Ok x =>
    obtain ⟨bits, count⟩ := x
    obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := hr
    simp only at a3 a4 a5
    simp only [bind_tc_ok, get_version, h.version, Address.spare_module]
    step as ⟨i8, hi8⟩
    rw [base.demand_eq]
    by_cases k : count ≤ i8
    · simp only [k, decide_true, if_true, bind_tc_ok]
      step as ⟨i9, hi9⟩
      have st := s4.2 ⟨a1, a2, by scalar_tac⟩
      have eo : entOf ⟨first &&& 15#u8, core.convert.num.FromUsizeU8.from i9, bits, count⟩ =
          entryFrom first.val (u8s map.val) := by
        simp only [entOf, entryFrom, esh, a4, core.convert.num.FromUsizeU8.from_val_eq, hi9]
        exact congrArg (fun r => Entries.Entry.mk _ r _) (shift_four _)
      have res : ExactK (ε := api.refusal.Refusal) (.Ok (⟨first &&& 15#u8, core.convert.num.FromUsizeU8.from i9, bits, count⟩ :
          forms.two_layer.Entry)) _ (· = .Bitmap) fun x => EntOk (listSize com) x ∧ entOf x = entryFrom first.val (u8s map.val) :=
        ⟨st, ⟨by rw [a3, hi7, epl], by rw [eo]; exact a5, by rw [eo]; exact st⟩, eo⟩
      exact res
    · simp only [k, decide_false, Bool.false_eq_true, if_false, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (WP.spec_ok _).2 ⟨fun a => k (by have := (s4.1 a).2.2; scalar_tac), rfl⟩

theorem read_entries_spec (h : HeaderOk c com) (b : Slice U8) (count len : Usize) (hc : count.val ≤ 4)
    (hl : len.val = Mod.entryLen (listSize com)) (hb : b.length = count.val * len.val) :
    let es := fun i => entryOf (((bytes b.val).drop (i * len.val)).take len.val)
    read_entries c b count len ⦃ r =>
      ExactK r (∀ i < count.val, (classOf (listSize com)).Step4 (listSize com) (es i)) (· = .Bitmap)
        fun v => v.length = count.val ∧ Reads (listSize com) v.val es ⦄ := by
  intro es
  have hle := entryLen_le (n := listSize com)
  unfold read_entries read_entries_loop
  refine Messages.range_loop _ _ (fun k (v : alloc.vec.Vec forms.two_layer.Entry) => k ≤ count.val ∧ v.length = k ∧
    Reads (listSize com) v.val es) _ ?_ ?_ _ _ ⟨by simp, by simp [alloc.vec.Vec.with_capacity], fun i hi => by
      simp [alloc.vec.Vec.with_capacity] at hi⟩
  · rintro i it it' v hi ⟨_, hv, hr⟩ e
    simp only [read_entries_loop.body, e, bind_tc_ok]
    have h1 : (i.val + 1) * len.val ≤ count.val * len.val := Nat.mul_le_mul_right _ hi
    have h2 : count.val * len.val ≤ 4 * 511 := Nat.mul_le_mul hc (by omega)
    have h3 : (i.val + 1) * len.val = i.val * len.val + len.val := Nat.succ_mul _ _
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have h4 : i2.val * len.val ≤ 4 * 511 := by rw [hi2]; omega
    step as ⟨i3, hi3⟩
    rw [hi2] at hi3
    step as ⟨s, hs, hsl⟩
    have es' : entryOf (bytes s.val) = es i.val := by
      show _ = entryOf _
      rw [hs, List.slice, hi1, hi3, h3, Nat.add_sub_cancel_left, bytes, bytes, List.map_take, List.map_drop]
    refine WP.spec_bind (read_spec h s (by rw [hsl, hi1, hi3, h3, ← hl]; omega)) fun r hx => ?_
    rw [es'] at hx
    cases r with
    | Err x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (WP.spec_ok _).2 (.inr ⟨_, rfl, fun a => hx.1 (a _ hi), hx.2⟩)
    | Ok x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step as ⟨v1, hv1⟩
      have hv' : v.val.length = i.val := hv
      refine .inl ⟨_, rfl, hi, by simp [hv1, hv'], fun j hj => ?_⟩
      simp only [hv1] at hj ⊢
      by_cases a : j < v.val.length
      · rw [List.getElem_append_left a]; exact hr j a
      · have : j = i.val := by simp at hj; omega
        rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton]
        exact ⟨hx.2.1, by rw [this]; exact hx.2.2⟩
  · rintro it it' v k hk ⟨h0, hv, hr⟩ e
    simp only [read_entries_loop.body, e, bind_tc_ok]
    have hv' : v.val.length = k := hv
    refine (WP.spec_ok _).2 ⟨_, rfl, fun j hj => ?_, by omega, hr⟩
    obtain ⟨a, b⟩ := hr j (by omega)
    exact b ▸ a.step4

end Refine.Aggregate.Check.Mod
