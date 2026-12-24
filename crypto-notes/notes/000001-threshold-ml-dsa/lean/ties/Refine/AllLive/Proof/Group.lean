import Refine.AllLive.Proof.Links
import Refine.AllLive.Proof.Params
import Refine.AllLive.Proof.Accept
import Refine.Mldsa.Proof.Verify
import Common.Tools.Encoding
/-! # group.rs: reading a record, and μ -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)

/-! ## Records as bytes -/
/-- The low part of a head, at 13 bits a value. -/
def lowBytes (h : AllLive.Head) : Bytes := bitPack 13 fun i => (4096 - h.t0 i).toNat
theorem lowBytes_length (h : AllLive.Head) : (lowBytes h).length = 2496 := by rw [lowBytes, bitPack_length]
theorem pkBytes_eq {r : Row} (a : Record r) : pkBytes a = bs a.rho ++ bitPack 10 fun i => (a.t1 i).val :=
  PK.encode_form ⟨a.rho, 0, a.t1⟩
theorem pkBytes_len {r : Row} (a : Record r) : (pkBytes a).length = 1952 := by
  simp only [pkBytes_eq, List.length_append, List.length_ofFn, bitPack_length]
theorem recordBytes_eq (r : Row) (a : Record r) :
    recordBytes r a = rowName r ++ (pkBytes a ++ (lowBytes a.toHead ++ each a.digests)) := by
  simp only [recordBytes, headBytes_form, pkBytes_eq, lowBytes, List.append_assoc]
theorem headBytes_length (r : Row) (h : AllLive.Head) : (headBytes r h).length = 4451 := by
  simp only [headBytes_form, List.length_append, rowName_length, List.length_ofFn, bitPack_length]
theorem recordBytes_length (r : Row) (a : Record r) : (recordBytes r a).length = 4451 + 32 * r.N := by
  rw [recordBytes, List.length_append, headBytes_length, each_length]
theorem each_injective {n m : ℕ} {f g : Fin n → B m} (h : each f = each g) : f = g :=
  funext fun j => by rw [← part_each f [] j, h, part_each]
/-- A string encodes one record of one row at most. -/
theorem recordBytes_inj {r : Row} {a b : Record r} (ha : Fits a.toHead) (hb : Fits b.toHead)
    (h : recordBytes r a = recordBytes r b) : a = b := by
  rw [recordBytes_eq, recordBytes_eq, List.append_cancel_left_eq] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by rw [pkBytes_len, pkBytes_len])
  obtain ⟨h2, h3⟩ := List.append_inj h (by rw [lowBytes_length, lowBytes_length])
  obtain ⟨e1, e2⟩ := PK.encode_inj (k := ⟨a.rho, 0, a.t1⟩) (k' := ⟨b.rho, 0, b.t1⟩) h1
  have e3 : a.t0 = b.t0 := funext fun i => by
    have := congrFun (bitPack_inj (by norm_num) (fun i => by have := ha i; omega) (fun i => by have := hb i; omega) h2) i
    have := ha i; have := hb i
    dsimp only at *; omega
  obtain ⟨⟨_, _, _⟩, _⟩ := a
  obtain ⟨⟨_, _, _⟩, _⟩ := b
  cases e1; cases e2; cases e3; cases each_injective h3; rfl
/-- The record that a string of the row's length encodes. -/
def recOf (r : Row) (b : Bytes) : Record r :=
  ⟨⟨part b 3 32, fun i => .ofNat 1024 (unpackAt b 35 10 i.val), fun i => 4096 - unpackAt b 1955 13 i.val⟩,
    fun j => part b (4451 + 32 * j.val) 32⟩
theorem fits_recOf (r : Row) (b : Bytes) : Fits (recOf r b).toHead := fun i => by
  have := unpackAt_lt b 1955 13 i.val
  simp only [recOf]; omega
theorem pkBytes_recOf (r : Row) {b : Bytes} (h : 1955 ≤ b.length) : pkBytes (recOf r b) = (b.drop 3).take 1952 := by
  have e : (bitPack 10 fun i => ((recOf r b).t1 i).val) = packed 10 6 (unpackAt b 35 10) :=
    congrArg (bitPack 10) (funext fun i => Nat.mod_eq_of_lt (unpackAt_lt b 35 10 i.val))
  rw [pkBytes_eq, e, packed_unpackAt b 35 10 6 (by omega)]
  show bs (part b 3 32) ++ _ = _
  rw [bs_part b 3 32 (by omega), show 1952 = 32 + 32 * 10 * 6 from rfl, List.take_add, List.drop_drop]
theorem lowBytes_recOf (r : Row) {b : Bytes} (h : 4451 ≤ b.length) : lowBytes (recOf r b).toHead = (b.drop 1955).take 2496 := by
  have e : lowBytes (recOf r b).toHead = packed 13 6 (unpackAt b 1955 13) :=
    congrArg (bitPack 13) (funext fun i => by simp only [recOf]; omega)
  rw [e, packed_unpackAt b 1955 13 6 (by omega)]
theorem digests_recOf (r : Row) {b : Bytes} (h : b.length = 4451 + 32 * r.N) :
    each (recOf r b).digests = (b.drop 4451).take (32 * r.N) := each_part b 4451 h.ge
theorem recordBytes_recOf {r : Row} {b : Bytes} (hn : b.take 3 = rowName r) (h : b.length = 4451 + 32 * r.N) :
    recordBytes r (recOf r b) = b := by
  rw [recordBytes_eq, pkBytes_recOf r (by omega), lowBytes_recOf r (by omega), digests_recOf r h, ← hn,
    List.take_of_length_le (l := b.drop 4451) (by rw [List.length_drop]; omega),
    show b.drop 4451 = (b.drop 1955).drop 2496 by rw [List.drop_drop], List.take_append_drop,
    show b.drop 1955 = (b.drop 3).drop 1952 by rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
theorem take_recordBytes (r : Row) (a : Record r) : (recordBytes r a).take 3 = rowName r := by
  rw [recordBytes_eq, List.take_left' (rowName_length r)]
theorem pk_recordBytes (r : Row) (a : Record r) : ((recordBytes r a).drop 3).take 1952 = pkBytes a := by
  rw [recordBytes_eq, List.drop_left' (rowName_length r), List.take_left' (pkBytes_len a)]
theorem hat_toMat (A : Vector (Vector Fips204.Rq 5) 6) : hat (Fips204.toMat A) = A := by
  refine Vector.ext fun l hl => Vector.ext fun s hs => ?_
  simp only [hat, Vector.getElem_ofFn]
  rw [← Fips204.ntt_intt A[l][s]]
  exact congrArg _ (Vector.ext fun k hk => by simp only [Vector.getElem_ofFn]; rfl)
theorem fixed_of_first {n : ℕ} {l : List U8} {o : Stream} (h : bytes l = first o n) : fixed n l = o.cut 0 n := by
  rw [Rust.fixed, h, first, fix_ofFn]

/-! ## The low part of t -/
/-- Value j at w bits a value of a part of b, as the standard reads it. -/
theorem unpackAt_part (b : Bytes) (a w j : ℕ) (hj : j < 256) :
    Rust.number (Fips204.part b a (32 * w)) / 2 ^ (w * j) % 2 ^ w = unpackAt b a w j := by
  have : w * (j + 1) ≤ w * 256 := Nat.mul_le_mul_left _ hj
  rw [← add_zero a, ← unpackAt_drop, ← unpackAt_take _ (32 * w) _ _ _ (by omega), unpackAt_eq, List.drop_zero, add_zero]
  rfl
theorem low_inner (high low : Poly) (hh : Refine.Mldsa.Under (2 ^ 10) high) (hl : Red low) (t : Poly) :
    group.low_part_loop0_loop0 ⟨0#usize, 256#usize⟩ high low t ⦃ y => Red y ∧
      ∀ j < 256, ((y.val[j]!).val : Fq) = ((high.val[j]!).val * 2 ^ 13 : ℕ) + ((low.val[j]!).val : Fq) ⦄ := by
  unfold group.low_part_loop0_loop0
  refine spec_mono (fill_loop _ (fun j (u : U32) => u.val < q ∧
    (u.val : Fq) = ((high.val[j]!).val * 2 ^ 13 : ℕ) + ((low.val[j]!).val : Fq)) _ _ t (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi' : i.val < 256 := by simpa using hi
    unfold group.low_part_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step with Refine.Mldsa.read_spec as ⟨a, ha⟩
    have ha' : a.val < 1024 := ha ▸ hh _ hi'
    step as ⟨b, hb⟩
    have hb' : b.val = a.val * 2 ^ 13 := by rw [hb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
    step with Refine.Mldsa.read_spec as ⟨c, hc⟩
    have hc' : c.val < q := hc ▸ hl _ hi'
    refine spec_bind (Refine.Mldsa.add_spec b c (by rw [hb']; show _ < 8380417; omega) hc') fun d hd => ?_
    step as ⟨y, hy⟩
    exact ⟨d, hd.1, by rw [hd.2, hb', ha, hc], by rw [hy]⟩
  · intro it it' x e
    simp [group.low_part_loop0_loop0.body, e]
  · rintro y ⟨h, -⟩
    exact ⟨fun j hj => (h j (by simp) (by simpa using hj)).1, fun j hj => (h j (by simp) (by simpa using hj)).2⟩
theorem low_part_spec (pk b : Slice U8) (hp : 1952 ≤ pk.val.length) (hb : 2496 ≤ b.val.length) (t : Vec 6 Fq)
    (ht : ∀ i : Fin (6 * 256), t i = (unpackAt (bytes pk.val) 32 10 i.val * 2 ^ 13 : ℕ) +
      (((4096 : ℤ) - unpackAt (bytes b.val) 0 13 i.val : ℤ) : Fq)) :
    group.low_part pk b ⦃ v => v.val.length = 6 ∧ Refine.Gauss.flat 6 v.val = low t ⦄ := by
  unfold group.low_part group.low_part_loop0
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun o ho => ?_
  have lo : o.val.length = 6 := by rw [ho, List.length_replicate, K_val]; rfl
  rw [K_val]
  refine spec_mono (fill_list (·.val) _ (fun l (a : SignedPoly) => ∀ (hl : l < 6) j (hj : j < 256),
    (a.val[j]!).val = low t ⟨256 * l + j, by omega⟩) _ _ o (by simp) (by simp [lo]) ?_ ?_) ?_
  · intro l it it' s _ hl e hs _ _
    have hl' : l.val < 6 := by simpa using hl
    unfold group.low_part_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨high, h1, h2⟩
    step as ⟨i2, hi2⟩
    step as ⟨lw, h3, h4⟩
    refine spec_bind (low_inner high lw h1 h3 _) fun y ⟨y1, y2⟩ => ?_
    step as ⟨u, a, _, _, _, ha⟩
    step as ⟨u', back, hu, hback⟩
    refine ⟨_, a, fun _ j hj => ?_, by rw [hback]; simp, rfl⟩
    have k1 := Fips204.simpleBitUnpack_get (Fips204.part (bytes pk.val) i1.val (32 * 10)) (2 ^ 10 - 1) ⟨j, hj⟩
    have k2 := Fips204.bitUnpack_get (Fips204.part (bytes b.val) i2.val (32 * 13)) (2 ^ 13 - 1 - 4096) 4096 ⟨j, hj⟩
    rw [Refine.Mldsa.bitlen_mask] at k1
    replace k1 := k1.trans (congrArg Nat.cast (unpackAt_part (bytes pk.val) i1.val 10 j hj))
    rw [show 2 ^ 13 - 1 - 4096 + 4096 = 2 ^ 13 - 1 from rfl, Refine.Mldsa.bitlen_mask] at k2
    replace k2 := k2.trans (congrArg (fun n : ℕ => ((4096 : ℕ) : ℤ) - n) (unpackAt_part (bytes b.val) i2.val 13 j hj))
    have e1 : (high.val[j]!).val = unpackAt (bytes pk.val) 32 10 (256 * l.val + j) := by
      rw [show 256 * l.val = 8 * (32 * l.val) by ring, unpackAt_add, show 32 + 10 * (32 * l.val) = i1.val by omega]
      have := Refine.Mldsa.ri_getElem high j hj
      rw [h2] at this
      exact_mod_cast this.symm.trans k1
    have e2 : ((lw.val[j]!).val : Fq) = (((4096 : ℤ) - unpackAt (bytes b.val) 0 13 (256 * l.val + j) : ℤ) : Fq) := by
      rw [show 256 * l.val = 8 * (32 * l.val) by ring, unpackAt_add, show 0 + 13 * (32 * l.val) = i2.val by omega]
      have := Refine.Mldsa.rq_getElem lw j hj
      rw [h4, Fips204.toRq, Vector.getElem_map] at this
      exact this.symm.trans (congrArg _ k2)
    rw [← Refine.Mldsa.si_getElem a j hj, ha, Vector.getElem_map, Refine.Mldsa.rq_getElem y j hj, low_form, ht, ← e1, ← e2, ← y2 j hj,
      Fips204.power2Round_form]
    rfl
  · intro it it' s e
    simp [group.low_part_loop0.body, e]
  · rintro r ⟨hl, h, -⟩
    refine ⟨hl.trans lo, funext fun i => ?_⟩
    have := i.isLt
    rw [flat_apply, int, h _ (by simp) (by simp; omega) (by omega) _ (by omega)]
    exact congrArg _ (Fin.ext (Nat.div_add_mod ..))

/-! ## Reading a record -/
theorem key_val : group.KEY = 1952#usize := by unfold group.KEY; rfl
@[step] theorem low_len_spec : group.LOW ⦃ n => n.val = 2496 ⦄ := by
  unfold group.LOW; rw [K_val]; step*
@[step] theorem head_len_spec : group.HEAD ⦃ n => n.val = 4451 ⦄ := by
  unfold group.HEAD; rw [key_val]; step*
theorem take_fips {a : Array U8 256#usize} {o : Out} (h : fixed 256 a.val = o) (n : ℕ) : bytes (a.val.take n) = take n o := by
  rw [← h, take, ofFn_fixed _ _ (by simp), bytes_take]
variable [X : all_live.Ext] {φ : Fns} {O : Oracles} (hX : Computes φ O)
include hX
theorem read_spec (b : Slice U8) : group.Group.read b ⦃ res =>
    (∃ r ∈ rows, (bytes b.val).take 3 = rowName r ∧ b.val.length = 4451 + 32 * r.N ∧
      ∃ g, res = .Ok g ∧ IsGroup φ O g (recOf r (bytes b.val))) ∨
    (res = .Err .Malformed ∧ ∀ r ∈ rows, ¬ ((bytes b.val).take 3 = rowName r ∧ b.val.length = 4451 + 32 * r.N)) ⦄ := by
  unfold group.Group.read
  rw [key_val, K_val, L_val]
  step as ⟨r0, h0⟩
  step as ⟨res, r1, h1⟩
  split_ifs at h1 with c1
  swap
  · obtain ⟨rfl, -⟩ := h1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 (Or.inr ⟨rfl, fun r _ k => by simp at c1; omega⟩)
  obtain ⟨⟨v1, rfl, e1⟩, a1⟩ := h1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have l1 : v1.val.length = 3 := by rw [e1]; simp at c1 ⊢; omega
  refine spec_bind (named_spec v1 l1.ge) fun o ho => ?_
  have n1 : (bytes v1.val).take 3 = (bytes b.val).take 3 := by rw [e1, h0, List.drop_zero, bytes_take]; simp [List.take_take]
  rw [n1] at ho
  cases o with
  | none => exact (spec_ok _).2 (.inr ⟨rfl, fun r hr k => ho r hr k.1⟩)
  | some row =>
  obtain ⟨r, hr, hn, hrow⟩ := ho
  have bad (k : b.val.length ≠ 4451 + 32 * r.N) : ∀ r' ∈ rows, ¬ ((bytes b.val).take 3 = rowName r' ∧ b.val.length = 4451 + 32 * r'.N) :=
    fun r' hr' e => k (rowName_inj hr hr' (hn.symm.trans e.1) ▸ e.2)
  have := (tame hr).sizes
  have := (tame hr).V
  simp only [h0, zero_add] at a1 c1
  have a1 : r1.at.val = 3 := a1
  have c1 : 3 ≤ b.val.length := c1
  dsimp only
  step as ⟨res, r2, h2⟩
  split_ifs at h2 with c2
  swap
  · obtain ⟨rfl, -⟩ := h2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 (Or.inr ⟨rfl, bad (by simp at c2; omega)⟩)
  obtain ⟨⟨v2, rfl, e2⟩, a2⟩ := h2
  have a2 : r2.at.val = 1955 := by rw [a2, a1]
  have c2 : 1955 ≤ b.val.length := by rw [a1] at c2; exact c2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨pk, hpk⟩
  step as ⟨i, hi⟩
  step as ⟨res, r3, h3⟩
  split_ifs at h3 with c3
  swap
  · obtain ⟨rfl, -⟩ := h3
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 (Or.inr ⟨rfl, bad (by omega)⟩)
  obtain ⟨⟨v3, rfl, e3⟩, a3⟩ := h3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (parties_row hrow) fun n hn' => ?_
  step as ⟨i2, hi2⟩
  step as ⟨res, r4, h4⟩
  split_ifs at h4 with c4
  swap
  · obtain ⟨rfl, -⟩ := h4
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 (Or.inr ⟨rfl, bad (by omega)⟩)
  obtain ⟨⟨v4, rfl, e4⟩, a4⟩ := h4
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨digests, hd⟩
  step as ⟨res, h5⟩
  split_ifs at h5 with c5
  swap
  · subst h5
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (spec_ok _).2 (Or.inr ⟨rfl, bad (by omega)⟩)
  subst h5
  have len : b.val.length = 4451 + 32 * r.N := by omega
  have lb : (bytes b.val).length = 4451 + 32 * r.N := by rw [bytes_length, len]
  have epk : bytes pk.val = pkBytes (recOf r (bytes b.val)) := by
    rw [pkBytes_recOf r (by omega), hpk, e2, a1, bytes_take, bytes_drop]
  have lpk : pk.val.length = 1952 := by rw [← bytes_length, epk, pkBytes_len]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift]
  refine spec_bind (cut_spec _ _ _ (by simp [lpk])) fun w ⟨_, hw⟩ => ?_
  have rho : key w = (recOf r (bytes b.val)).rho := by
    refine hw.trans ?_
    rw [deref_val, epk, pkBytes_eq]
    exact (part_each (n := 1) (fun _ => (recOf r (bytes b.val)).rho) _ 0)
  refine spec_bind (hX.matrix w) fun a ha => ?_
  rw [rho] at ha
  refine spec_bind (hX.h _ _) fun hh ha1 => ?_
  refine spec_bind (cut_spec _ _ _ (by simp)) fun tr ⟨htr, _⟩ => ?_
  have etr : bytes tr.val = take 64 (O.fips (pkBytes (recOf r (bytes b.val)))) := by
    rw [htr, ← epk]
    exact Eq.trans (by simp) ((take_fips ha1 64).trans (congrArg (fun y => take 64 (O.fips y)) (by
      rw [show (Std.Array.empty U8).to_slice.val = [] from List.eq_nil_of_length_eq_zero (by simp)]; simp)))
  obtain ⟨A, hA, eA⟩ := ha
  refine spec_bind (Refine.Mldsa.with_matrix_spec _ _ _ _) fun o ⟨s1, s2⟩ => ?_
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 (s1.2 ⟨by rw [deref_val, lpk]; rfl, hA.1, hA.2.1⟩)
  obtain ⟨k1, k2, k3⟩ := s2 k rfl
  have k4 := k3 A hA
  rw [deref_val, epk, etr, ← hat_toMat A, eA] at k4
  have mat : IsMat k.a (O.mat (recOf r (bytes b.val)).rho) := ⟨A, k2 ▸ hA, eA⟩
  dsimp only
  refine spec_bind (low_part_spec _ v3 (by simp [lpk]) (by rw [e3]; simp; omega) (tOf (recOf r (bytes b.val))) fun p => ?_)
    fun v ⟨v1, v2⟩ => ?_
  · have := p.isLt
    rw [deref_val, hpk, e2, e3, a1, a2, hi, bytes_take, bytes_drop, bytes_take, bytes_drop, unpackAt_take _ _ _ _ _ (by simp; omega),
      unpackAt_take _ _ _ _ _ (by omega), unpackAt_drop, unpackAt_drop]
    simp only [tOf, Pi.add_apply, scaleUp, modq, recOf, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (b := 1024) (unpackAt_lt _ 35 10 _), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine spec_bind (steer_table_spec _ _ mat (by simpa using v1) (by simpa using v2)) fun T hT => ?_
  have hV := hrow.variance
  step as ⟨i3, hi3⟩
  refine spec_bind (Refine.Gauss.new_spec _ _ _ _ (by rw [hi3, hV]; exact nonce_fits hr)) fun nonce hnonce => ?_
  step as ⟨i4, hi4⟩
  refine spec_bind (Refine.Gauss.new_spec _ _ _ _ (by rw [hi4]; exact pad_fits)) fun pad hpad => ?_
  refine spec_bind (hX.group b (by simp [Slice.length]; omega)) fun gid hgid => (spec_ok _).2 (.inl ⟨r, hr, hn, len, _, rfl, ?_⟩)
  dsimp only at hnonce hpad
  rw [hi3, hV] at hnonce
  rw [hi4] at hpad
  refine ⟨hrow, fits_recOf _ _, ?_, epk, k1, k4, mat, ?_, hT, hnonce, hpad⟩
  · rw [← recordBytes_recOf hn lb] at hgid
    exact fixed_of_first hgid
  · show bytes digests.val = _
    rw [digests_recOf r lb, hd, e4, a3, a2, hi, hi2, hn', bytes_take, bytes_drop]
theorem read_claim : ∀ b : Slice U8, group.Group.read b ⦃ res =>
    ((∀ r ∈ rows, ∀ rec : Record r, Fits rec.toHead → bytes b.val ≠ recordBytes r rec) → Refuses res .malformed) ∧
    ∀ r ∈ rows, ∀ rec : Record r, Fits rec.toHead → bytes b.val = recordBytes r rec → Gives res fun g =>
      (links φ O r).group g rec ∧ IsRow g.row r ∧ bytes g.pk.val = List.take 1952 ((recordBytes r rec).drop 3) ⦄ := by
  intro b
  refine spec_mono (read_spec hX b) ?_
  rintro res (⟨r, hr, hn, len, g, rfl, hg⟩ | ⟨rfl, h⟩)
  · have e := recordBytes_recOf hn (by rw [bytes_length, len])
    refine ⟨fun k => (k r hr _ (fits_recOf _ _) e.symm).elim, fun r' hr' rec hf k => ?_⟩
    obtain rfl : r = r' := rowName_inj hr hr' (by rw [← hn, k, take_recordBytes])
    obtain rfl : recOf r (bytes b.val) = rec := recordBytes_inj (fits_recOf _ _) hf (e.trans k)
    exact ⟨g, rfl, hg, hg.row, by rw [pk_recordBytes]; exact hg.pk⟩
  · exact ⟨fun _ => ⟨_, rfl, rfl⟩, fun r hr rec _ k =>
      (h r hr ⟨by rw [k, take_recordBytes], by rw [← bytes_length, k, recordBytes_length]⟩).elim⟩
theorem mu_spec {r : Row} {g : group.Group} {rec : Record r} (hg : IsGroup φ O g rec) (ctx msg : Slice U8) :
    group.Group.mu g ctx msg ⦃ res => if 256 ≤ ctx.length then res = .Err .Refused else
      ∃ mu, res = .Ok mu ∧ bytes mu.val = muOf φ O rec (bytes ctx.val) (bytes msg.val) ⦄ := by
  have big := usize_big
  unfold group.Group.mu
  by_cases c : ctx.len > 255#usize
  · simp only [if_pos c]; exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  have hc : ctx.val.length < 256 := by scalar_tac
  simp only [if_neg c, if_neg (show ¬ 256 ≤ ctx.length by scalar_tac)]
  simp only [lift, bind_tc_ok]
  step as ⟨h0, e0⟩
  have l0 : h0.val.length = 64 := by rw [e0]; simp
  step as ⟨h1, e1⟩
  have l1 : h1.val.length = 65 := by rw [e1]; simp [l0]
  step as ⟨h2, e2⟩
  have l2 : h2.val.length = 66 := by rw [e2]; simp [l1]
  step as ⟨h3, e3⟩
  refine spec_bind (hX.h _ _) fun a ha => spec_bind (cut_spec _ _ _ (by simp)) fun w ⟨hw, _⟩ => (spec_ok _).2 ⟨w, rfl, ?_⟩
  have n : byte (UScalar.cast .U8 ctx.len) = Fin.ofNat 256 (bytes ctx.val).length :=
    Fin.ext (by rw [byte_val, UScalar.cast_val_eq, bytes_length]; simp)
  have mu : muOf φ O rec (bytes ctx.val) (bytes msg.val) = take 64 (O.fips (take 64 (O.fips (pkBytes rec)) ++
      AllLive.format (bytes ctx.val) (bytes msg.val))) := rfl
  rw [mu, hw, ← hg.key.2.2.2.2]
  refine Eq.trans (by simp) ((take_fips ha 64).trans (congrArg (fun y => take 64 (O.fips y)) ?_))
  rw [deref_val, e3, e2, e1, e0]
  simp only [bytes_append, bytes_cons, bytes_nil, n, AllLive.format, List.append_assoc, Array.val_to_slice]
  rfl
end AllLive.Tie
