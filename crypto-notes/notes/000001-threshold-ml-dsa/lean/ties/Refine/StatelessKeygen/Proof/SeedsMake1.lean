import Refine.StatelessKeygen.Proof.Copies
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Listed
/-! # The hashes of part A, signatures and certificates -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)

attribute [local step] view_spec view_at_spec prf_spec
namespace Seeds
@[simp] theorem n4_mod (x : ℕ) : n4 (x % 4294967296) = n4 x := by
  simp only [le, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.cons_append, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true]
  omega
@[simp] theorem n1_mod (x : ℕ) : n1 (x % 256) = n1 x := by simp [le, Fin.ext_iff]
@[simp] theorem owned_getElem (l : List (alloc.vec.Vec U8)) (i : ℕ) (h : i < (owned l).length) :
    (owned l)[i] = bytes (l[i]'(by simpa using h)).val := by simp [owned]
@[simp] theorem strings_getElem {N : Usize} (l : List (Std.Array U8 N)) (i : ℕ) (h : i < (strings l).length) :
    (strings l)[i] = bytes (l[i]'(by simpa using h)).val := by simp [strings]
theorem from_slice_val {T : Type} {N : Usize} (a : Std.Array T N) (s : Slice T) (h : s.val.length = N.val) :
    (a.from_slice s).val = s.val := by simp [Std.Array.from_slice, h]
theorem len_of {a : List U8} {B : Bytes} (e : bytes a = B) : a.length = B.length := by rw [← e, bytes_length]
theorem vec_at {T : Type} (v : alloc.vec.Vec T) (k : Usize) (h : k.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v k = ok v.val[k.val] :=
  eq_ok_of_spec (by step as ⟨y, ey⟩; exact ey.symm)
theorem slice_at {T : Type} (v : Slice T) (k : Usize) (h : k.val < v.val.length) : Slice.index_usize v k = ok v.val[k.val] :=
  eq_ok_of_spec (by step as ⟨y, ey⟩; exact ey.symm)
theorem array_at {T : Type} [Inhabited T] {N : Usize} (v : Std.Array T N) (k : Usize) (h : k.val < N.val) :
    Array.index_usize v k = ok v.val[k.val]! := eq_ok_of_spec (by step as ⟨y, ey⟩; simp [ey, h])
theorem from_val {T : Type} (l : List T) (h) : (Slice.from l h).val = l := by simp
end Seeds
open Seeds
variable [Outside]
section
variable {C : Calls} (law : Laws C)
include law
@[step] theorem purpose_digest_spec (w : Words64) (u : keygen.seeds.Purpose) (ht : u.task.val.length < 2 ^ 48)
    (hi : ∀ x ∈ u.identities.val, x.val.length < 2 ^ 48) :
    keygen.seeds.Purpose.digest u ⦃ r => bytes r.val = C.digest (toPurpose u) ⦄ := by
  unfold keygen.seeds.Purpose.digest keygen.seeds.Purpose.digest_loop
  try unfold alloc.vec.Vec.deref
  have := big64 w
  step as ⟨c, ec⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨i, ei⟩
  step as ⟨c2, e2, l2⟩
  step as ⟨i1, ei1⟩
  step as ⟨c3, e3, l3⟩
  have lp : loop (fun (x : Span × bytes.Code) => keygen.seeds.Purpose.digest_loop.body u.identities x.1 x.2)
      (⟨0#usize, params.PARTIES⟩, c3) ⦃ r => bytes r.bytes.val = bytes c3.bytes.val ++ (owned u.identities.val).flatMap str8 ∧
        r.bytes.val.length < 2 ^ 52 ⦄ := by
    refine index_loop _ (fun k (x : bytes.Code) => bytes x.bytes.val = bytes c3.bytes.val ++
      ((owned u.identities.val).take k).flatMap str8 ∧ x.bytes.val.length ≤ c3.bytes.val.length + k * (2 ^ 48 + 8)) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro k it it' x hk e ⟨h1, h2⟩
      rw [parties] at hk
      simp only [keygen.seeds.Purpose.digest_loop.body, e, bind_tc_ok]
      step as ⟨v, ev⟩
      have lv := hi v (by rw [ev]; exact List.getElem_mem _)
      have dv : v.deref.val.length = v.val.length := by rw [deref_val]
      have : k.val * (2 ^ 48 + 8) ≤ 3 * (2 ^ 48 + 8) := Nat.mul_le_mul_right _ (by omega)
      step as ⟨y, ey, ly⟩
      refine ⟨_, rfl, ?_, by simp only [ly, deref_val, Nat.succ_mul]; omega⟩
      rw [ey, h1, List.take_succ_eq_append_getElem (by simpa using hk)]
      simp [ev]
    · rintro it it' x e ⟨h1, h2⟩
      simp only [keygen.seeds.Purpose.digest_loop.body, e, bind_tc_ok, spec_ok]
      rw [parties] at h1 h2
      refine ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp)], by simp_all; omega⟩
  step with lp as ⟨c4, e4, l4⟩
  step*
  rw [r_post "purpose" (by rw [s1_post]; rfl)]
  simp_all [Calls.digest, toPurpose, parties]
@[step] theorem well_formed_spec (u : keygen.seeds.Purpose) :
    keygen.seeds.Purpose.well_formed u ⦃ r => r = true ↔ C.Serves (toPurpose u) ⦄ := by
  unfold keygen.seeds.Purpose.well_formed keygen.seeds.Purpose.well_formed_loop0
  try unfold alloc.vec.Vec.deref
  obtain ⟨i, e0, ei⟩ := spec_imp_exists law.rules
  rw [e0, bind_tc_ok]
  have first : (if u.rules = i then (do
      let i1 := alloc.vec.Vec.len u.task
      let i2 ← keygen.seeds.TASK_CAP
      ok (decide (i1 <= i2))) else ok false : Result Bool) ⦃ b => b = true ↔ u.rules.val = C.rules ∧ u.task.val.length ≤ 4096 ⦄ := by
    split
    · simp_all [UScalar.le_equiv]
    · rename_i c; simp only [spec_ok, Bool.false_eq_true, false_iff]; exact fun h => c (UScalar.eq_of_val_eq (h.1.trans ei.symm))
  step with first as ⟨b, eb⟩
  refine spec_mono (all_loop _ (fun k => Mldsa.Filled Fips204.ml65 (bytes (u.identities.val[k]!).val) ∧
    ∀ j < k, u.identities.val[k]! ≠ u.identities.val[j]!) 0#usize params.PARTIES b (by simp) ?_ ?_) ?_
  · intro k it it' x _ hk e
    rw [parties] at hk
    simp only [keygen.seeds.Purpose.well_formed_loop0.body, e, bind_tc_ok, keygen.seeds.Purpose.well_formed_loop0_loop0]
    have two : (if x = true then (do
        let v ← Array.index_usize u.identities k
        let s := alloc.vec.Vec.deref v
        mldsa.listed.filled .MlDsa65 s) else ok false : Result Bool) ⦃ c =>
        c = true ↔ x = true ∧ Mldsa.Filled Fips204.ml65 (bytes (u.identities.val[k.val]!).val) ⦄ := by
      split
      · rename_i t
        rw [array_at _ _ (by simpa using hk), bind_tc_ok]
        refine spec_mono (Mldsa.filled_spec _ _) fun r er => ?_
        rw [er, deref_val, and_iff_right t, decide_eq_true_eq]; rfl
      · simp_all
    step with two as ⟨c, ec⟩
    have inner := all_loop (fun (y : Span × Bool) => keygen.seeds.Purpose.well_formed_loop0_loop0.body u.identities k y.1 y.2)
      (fun j => u.identities.val[k.val]! ≠ u.identities.val[j]!) 0#usize k c (by simp) (by
        intro j it it' y _ hj e
        simp only [keygen.seeds.Purpose.well_formed_loop0_loop0.body, e, bind_tc_ok]
        split
        · step as ⟨v, ev⟩
          step as ⟨v1, ev1⟩
          have : j.val < 4 := by omega
          simp_all [_root_.em]
        · simp_all) (by
        intro it it' y e
        simp [keygen.seeds.Purpose.well_formed_loop0_loop0.body, e])
    step with inner as ⟨d, ed⟩
    simp [ed, ec, and_assoc]
  · intro it it' x e
    simp [keygen.seeds.Purpose.well_formed_loop0.body, e]
  · intro r er
    obtain ⟨a, b, c, d, h⟩ : ∃ a b c d, u.identities.val = [a, b, c, d] := ⟨_, _, _, _, Stateless.four_list _ (by simp)⟩
    rw [er, eb, parties]
    simp only [Calls.Serves, toPurpose, h, owned, bytes_length, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, bytes_vec_inj, forall_eq_or_imp, or_false, not_or, List.nodup_nil, forall_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have g0 := h3 0 (by simp) (by simp); have g1 := h3 1 (by simp) (by simp)
      have g2 := h3 2 (by simp) (by simp); have g3 := h3 3 (by simp) (by simp)
      exact ⟨h1, h2, ⟨g0.1, g1.1, g2.1, g3.1⟩, ⟨(g1.2 0 (by simp)).symm, (g2.2 0 (by simp)).symm, (g3.2 0 (by simp)).symm⟩,
        ⟨(g2.2 1 (by simp)).symm, (g3.2 1 (by simp)).symm⟩, (g3.2 2 (by simp)).symm⟩
    · rintro ⟨h1, h2, ⟨l0, l1, l2, l3⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩
      refine ⟨⟨h1, h2⟩, fun j _ hj => ?_⟩
      interval_cases j
      · exact ⟨l0, fun i hi => by omega⟩
      · exact ⟨l1, fun i hi => by interval_cases i; exact Ne.symm ab⟩
      · exact ⟨l2, fun i hi => by interval_cases i; exacts [Ne.symm ac, Ne.symm bc]⟩
      · exact ⟨l3, fun i hi => by interval_cases i; exacts [Ne.symm ad, Ne.symm bd, Ne.symm cd]⟩
@[step] theorem purpose_seed_spec (w : Words64) (sk : Slice U8) (purpose) (draw : U8) (fresh) (h : sk.val.length < 2 ^ 48) :
    keygen.seeds.purpose_seed sk purpose draw fresh ⦃ r =>
      bytes r.val = C.purposeSeed (bytes sk.val) (bytes purpose.val) draw.val (bytes fresh.val) ⦄ := by
  unfold keygen.seeds.purpose_seed
  try unfold alloc.vec.Vec.deref
  have := big64 w
  step*
  rw [out_post "purpose-seed" (by rw [s2_post]; rfl)]
  simp_all [Calls.purposeSeed]
@[step] theorem own_key_spec (sigma) : keygen.seeds.own_key sigma ⦃ r => bytes r.val = C.kappa (bytes sigma.val) ⦄ := by
  unfold keygen.seeds.own_key
  try unfold alloc.vec.Vec.deref
  step*
  have e := v_post "own" (by rw [s_post]; rfl)
  rw [to_slice_mut_back_post, from_slice_val _ _ (by simp [s4_post, s3_post]), s4_post, s3_post, Calls.kappa]
  simp [List.slice, bytes_take, e, s1_post]
@[step] theorem own_spec (sigma) (p x : Slice U8) (hp : p.val.length < 2 ^ 60) (hx : x.val.length < 2 ^ 60) :
    keygen.seeds.own sigma p x ⦃ r => ∀ s, bytes p.val = ascii s →
      bytes r.val = C.key (C.kappa (bytes sigma.val)) s (bytes x.val) ⦄ := by
  unfold keygen.seeds.own
  try unfold alloc.vec.Vec.deref
  step as ⟨key, ek⟩
  step with law.prf key p x hp hx as ⟨s, g⟩
  step*
  intro t ht
  rw [to_slice_mut_back_post, from_slice_val _ _ (by simp_all)]
  simp_all [Calls.key, Calls.F]
@[step] theorem kem_seed_spec (sigma) (peer : Usize) (draw : U8) :
    keygen.seeds.kem_seed sigma peer draw ⦃ r => bytes r.val = C.kemSeed (bytes sigma.val) peer.val draw.val ⦄ := by
  unfold keygen.seeds.kem_seed
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step as ⟨key, ek⟩
  step as ⟨s, es⟩
  step as ⟨c, ec⟩
  step as ⟨i, ei⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨i1, ei1⟩
  step as ⟨c2, e2, l2⟩
  step as ⟨s2, g⟩
  replace g := g "kem" (by rw [es]; rfl)
  step*
  rw [to_slice_mut_back_post, from_slice_val _ _ (by simp_all)]
  simp_all [Calls.kemSeed]
@[step] theorem contribution_spec (sigma) (l : Usize) :
    keygen.seeds.contribution sigma l ⦃ r => bytes r.val = C.contribution (bytes sigma.val) l.val ⦄ := by
  unfold keygen.seeds.contribution
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  rw [r_post "contribution" (by rw [s_post]; rfl)]
  simp_all [Calls.contribution]
@[step] theorem part_spec (sigma) (j : Usize) :
    keygen.seeds.part sigma j ⦃ r => bytes r.val = C.part (bytes sigma.val) j.val ⦄ := by
  unfold keygen.seeds.part
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  rw [r_post "part" (by rw [s_post]; rfl)]
  simp_all [Calls.part]
@[step] theorem coins_spec (sigma purpose) (i j : Usize) (hk) : keygen.seeds.coins sigma purpose i j hk ⦃ r => bytes r.val =
    C.key (C.kappa (bytes sigma.val)) "coins" (bytes purpose.val ++ n4 i.val ++ n4 j.val ++ bytes hk.val) ⦄ := by
  unfold keygen.seeds.coins
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  rw [r_post "coins" (by rw [s_post]; rfl)]
  simp_all []
@[step] theorem cookie_key_spec (sigma kd) :
    keygen.seeds.cookie_key sigma kd ⦃ r => bytes r.val = C.cookie (bytes sigma.val) (bytes kd.val) ⦄ := by
  unfold keygen.seeds.cookie_key
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  rw [r_post "cookie" (by rw [s_post]; rfl)]
  simp_all [Calls.cookie]
@[step] theorem key_hash_spec (ek : Slice U8) (h : ek.val.length < 2 ^ 60) :
    keygen.seeds.key_hash ek ⦃ r => bytes r.val = C.keyHash (bytes ek.val) ⦄ := by
  unfold keygen.seeds.key_hash
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  rw [r_post "kem-key" (by rw [s_post]; rfl)]
  simp_all [Calls.keyHash]
@[step] theorem item_digest_spec (x : keygen.seeds.Item) (h : (toItem x).Fits) :
    keygen.seeds.Item.digest x ⦃ r => bytes r.val = C.itemHash (toItem x) ⦄ := by
  unfold keygen.seeds.Item.digest
  try unfold alloc.vec.Vec.deref
  have := usize_big
  simp only [Item.Fits, toItem, bytes_length] at h
  step*
  rw [r_post "item" (by rw [s3_post]; rfl)]
  simp_all [Calls.itemHash, toItem]
@[step] theorem key_of_spec (p x : Slice U8) (hp : p.val.length < 2 ^ 60) (hx : x.val.length < 2 ^ 60) :
    keygen.seeds.key_of p x ⦃ r => ∀ s, bytes p.val = ascii s → bytes r.val = (C.G s (bytes x.val)).take 32 ⦄ := by
  unfold keygen.seeds.key_of
  try unfold alloc.vec.Vec.deref
  step*
  intro p hp
  rw [to_slice_mut_back_post, from_slice_val _ _ (by simp [s2_post, s1_post]), s2_post, s1_post]
  simp [List.slice, bytes_take, v_post p hp]
@[step] theorem pair_name_spec (kd0 a b) :
    keys.pair_name kd0 a b ⦃ r => bytes r.val = C.G "pair-name" (bytes kd0.val ++ (bytes a.val ++ bytes b.val)) ⦄ := by
  unfold keys.pair_name
  have := usize_big
  have e0 : (alloc.vec.Vec.with_capacity U8 128#usize).val = [] := rfl
  step as ⟨s, es⟩
  step with Stateless.code_fixed_spec _ s (by rw [e0, es]; simp only [List.length_nil, Array.length_to_slice]; scalar_tac) as ⟨x1, e1⟩
  have l1 := len_of e1
  step as ⟨s1, es1⟩
  step with Stateless.code_fixed_spec x1 s1 (by simp_all; omega) as ⟨x2, e2⟩
  have l2 := len_of e2
  step as ⟨s2, es2⟩
  step with Stateless.code_fixed_spec x2 s2 (by simp_all; omega) as ⟨x3, e3⟩
  have l3 := len_of e3
  step as ⟨s3, es3⟩
  step with view_spec law s3 x3.deref (by simp [es3]) (by simp_all) as ⟨r, er⟩
  step*
  rw [er "pair-name" (by rw [es3]; rfl)]
  simp_all
end

@[step] theorem distinct_spec (s) : keygen.wire.distinct s ⦃ r => r = true ↔ (toSigs s).Distinct ⦄ := by
  unfold keygen.wire.distinct keygen.wire.distinct_loop
  try unfold alloc.vec.Vec.deref
  have h4 := parties
  refine index_loop _ (fun k (x : Std.Array Bool 4#usize × Bool) => (x.2 = true ↔ Sigs.Distinct ((toSigs s).take k)) ∧
    (x.2 = true → ∀ i < 4, x.1.val[i]! = true ↔ i ∈ ((toSigs s).take k).map (·.1))) _ 0#usize s.len _ (by simp)
    (by simp [Sigs.Distinct]; intro i hi; interval_cases i <;> simp) ?_ ?_
  · rintro k it it' ⟨seen, b⟩ hk e ⟨h1, h2⟩
    have hk' : k.val < s.val.length := by simpa using hk
    have tk : (toSigs s).take (k.val + 1) = (toSigs s).take k.val ++ [(s.val[k.val].1.val, bytes s.val[k.val].2.val)] := by
      rw [List.take_succ_eq_append_getElem (by simpa [toSigs] using hk')]; simp [toSigs]
    have di : Sigs.Distinct ((toSigs s).take (k.val + 1)) ↔ Sigs.Distinct ((toSigs s).take k.val) ∧
        s.val[k.val].1.val < 4 ∧ s.val[k.val].1.val ∉ ((toSigs s).take k.val).map (·.1) := by
      simp only [tk, Sigs.Distinct, List.map_append, List.nodup_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton, List.nodup_singleton]
      constructor
      · rintro ⟨a, b, -, c⟩; exact ⟨⟨fun x h => a x (.inl h), b⟩, a _ (.inr rfl), fun h => c _ h _ rfl rfl⟩
      · rintro ⟨⟨a, b⟩, c, d⟩
        exact ⟨by rintro x (h | rfl); exacts [a x h, c], b, trivial, by rintro x h y rfl rfl; exact d h⟩
    have ix := vec_at s k hk'
    obtain ⟨p, v, pv⟩ : ∃ p v, s.val[k.val] = (p, v) := ⟨_, _, rfl⟩
    simp only [pv] at tk di ix
    simp only [keygen.wire.distinct_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, ix]
    dsimp only at h1 h2
    cases b with
    | false => simpa [di] using fun h => absurd (h1.2 h) (by simp)
    | true =>
      have d0 := h1.1 rfl
      by_cases c : p.val < 4
      · have c' : p < params.PARTIES := by scalar_tac
        have ia := array_at seen p c
        have m := h2 rfl _ c
        simp only [if_true, c', ia, bind_tc_ok, Std.uncurry_apply_pair]
        cases hs : seen.val[p.val]! with
        | true => simpa [di] using fun _ _ => by simpa using m.1 hs
        | false =>
          simp only [Bool.false_eq_true, not_false_eq_true, decide_true, if_true]
          step as ⟨a, ea⟩
          have nm : p.val ∉ ((toSigs s).take k.val).map (·.1) := fun h => by simp [m.2 h] at hs
          refine ⟨_, rfl, by simp only [di, true_iff]; exact ⟨d0, c, nm⟩, fun _ i hi => ?_⟩
          rw [tk, List.map_append, List.mem_append, ← h2 rfl i hi]
          by_cases q : i = p.val
          · subst q; simp [ea, c]
          · simp [ea, q, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
      · have c' : ¬ p < params.PARTIES := by scalar_tac
        simp [c', di, c]
  · rintro it it' ⟨seen, b⟩ e ⟨h1, -⟩
    simp only [keygen.wire.distinct_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [toSigs])]⟩

section
variable {E : Setting} (law : Laws E.toCalls)
include law
@[step] theorem statement_spec (purpose) (i : Usize) (kind body : Slice U8) (hp : bytes purpose.val = E.π)
    (hk : kind.val.length ≤ 64) (hb : body.val.length ≤ 2 ^ 30) :
    keygen.seeds.statement purpose i kind body ⦃ r => ∀ s, bytes kind.val = ascii s →
      bytes r.val = E.covered i.val s (bytes body.val) ⦄ := by
  unfold keygen.seeds.statement
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  rename_i t ht
  rw [r_post "signed" (by rw [s_post]; rfl)]
  simp_all [Setting.covered]
@[step] theorem sign_spec (sk ids purpose) (i : Usize) (kind body : Slice U8) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hm : i.val < 4) (hk : kind.val.length ≤ 64) (hb : body.val.length ≤ 2 ^ 30) :
    keygen.seeds.sign sk ids purpose i kind body ⦃ r => ∀ s, bytes kind.val = ascii s →
      Gives r (E.sig (bytes sk.val) i.val s (bytes body.val)) fun a b => bytes a.val = b ∧ a.val.length = 3309 ⦄ := by
  unfold keygen.seeds.sign
  have := parties
  rw [if_neg (by scalar_tac), array_at ids i hm, bind_tc_ok]
  have ek : bytes (ids.val[i.val]!).deref.val = E.ids[i.val]! := by rw [deref_val, ← hi, owned_getElem!]
  step as ⟨a, ea⟩
  step with law.sign sk (ids.val[i.val]!).deref a as ⟨o, eo, lo⟩
  rw [ek] at eo
  cases o with
  | none => simp only [spec_ok]; intro t ht; simp only [Setting.sig, ← ea t ht, ← eo]; simp [Gives]
  | some v => simp only [spec_ok]; intro t ht; simp only [Setting.sig, ← ea t ht, ← eo]; simpa [Gives] using lo v rfl
@[step] theorem signed_spec (ids purpose) (i : Usize) (kind body sig : Slice U8) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hk : kind.val.length ≤ 64) (hb : body.val.length ≤ 2 ^ 30) :
    keygen.seeds.signed ids purpose i kind body sig ⦃ r => ∀ s, bytes kind.val = ascii s →
      (r = true ↔ E.Signed i.val s (bytes body.val) (bytes sig.val)) ⦄ := by
  unfold keygen.seeds.signed
  try unfold alloc.vec.Vec.deref
  have := parties
  split
  · step as ⟨v, ev⟩
    step as ⟨a, ea⟩
    refine spec_mono (law.verify _ _ _) fun r er t ht => ?_
    have : i.val < 4 := by scalar_tac
    simp [Setting.Signed, er, ← ea t ht, ← hi, ev, this]
  · have : ¬ i.val < 4 := by scalar_tac
    simp [Setting.Signed, this]
@[step] theorem enough_spec (ids purpose sigs) (kind body : Slice U8) (n : Usize) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hk : kind.val.length ≤ 64) (hb : body.val.length ≤ 2 ^ 30) :
    keygen.seeds.enough ids purpose sigs kind body n ⦃ r => ∀ s, bytes kind.val = ascii s →
      (r = true ↔ E.Enough n.val s (bytes body.val) (toSigs sigs)) ⦄ := by
  unfold keygen.seeds.enough keygen.seeds.enough_loop
  try unfold alloc.vec.Vec.deref
  step as ⟨b, eb⟩
  split
  · have lp : loop (fun (x : Span × Usize) => keygen.seeds.enough_loop.body ids purpose sigs kind body x.1 x.2)
        (⟨0#usize, sigs.len⟩, 0#usize) ⦃ g => ∀ s, bytes kind.val = ascii s →
          g.val = (toSigs sigs).countP fun y => E.Signed y.1 s (bytes body.val) y.2 ⦄ := by
      refine index_loop _ (fun k (g : Usize) => g.val ≤ k ∧ ∀ s, bytes kind.val = ascii s →
        g.val = ((toSigs sigs).take k).countP fun y => E.Signed y.1 s (bytes body.val) y.2) _ _ _ _ (by simp) (by simp) ?_ ?_
      · rintro k it it' g hk' e ⟨h1, h2⟩
        have hk' : k.val < sigs.val.length := by simpa using hk'
        have ix := vec_at sigs k hk'
        have tk : (toSigs sigs).take (k.val + 1) =
            (toSigs sigs).take k.val ++ [(sigs.val[k.val].1.val, bytes sigs.val[k.val].2.val)] := by
          rw [List.take_succ_eq_append_getElem (by simpa [toSigs] using hk')]; simp [toSigs]
        obtain ⟨p, v, pv⟩ : ∃ p v, sigs.val[k.val] = (p, v) := ⟨_, _, rfl⟩
        simp only [pv] at tk ix
        simp only [keygen.seeds.enough_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, ix]
        step as ⟨c, ec⟩
        split
        · step as ⟨g1, e1⟩
          refine ⟨_, rfl, by omega, fun s hs => ?_⟩
          have := (ec s hs).1 (by assumption)
          rw [tk, List.countP_append, ← h2 s hs, e1]; simpa using this
        · refine (spec_ok _).2 ⟨_, rfl, by omega, fun s hs => ?_⟩
          have := (ec s hs).not.1 (by assumption)
          rw [tk, List.countP_append, ← h2 s hs]; simpa using this
      · rintro it it' g e ⟨-, h2⟩
        simp only [keygen.seeds.enough_loop.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, fun s hs => by rw [h2 s hs, List.take_of_length_le (by simp [toSigs])]⟩
    step with lp as ⟨g, eg⟩
    intro s hs
    simp [Setting.Enough, ← eg s hs, ← eb, *]
  · simp_all [Setting.Enough]
@[step] theorem certificate_statement_spec (purpose) (key : Slice U8) (lambda) (hp : bytes purpose.val = E.π)
    (hk : key.val.length < 2 ^ 60) : keygen.seeds.Certificate.statement purpose key lambda ⦃ r =>
      bytes r.val = E.certified (bytes key.val) (bytes lambda.val) ⦄ := by
  unfold keygen.seeds.Certificate.statement
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step as ⟨c, ec⟩
  step with law.nameOf key hk as ⟨a, ea⟩
  step*
  rw [r_post "certificate" (by rw [s2_post]; rfl)]
  simp_all [Setting.certified, parties]
@[step] theorem certificate_make_spec (purpose lambda accepts) (key secret : Slice U8) (hp : bytes purpose.val = E.π)
    (hk : key.val.length < 2 ^ 60) : keygen.seeds.Certificate.make purpose lambda accepts key secret ⦃ r =>
      Gives r ((E.sign (bytes secret.val) (bytes key.val) (E.certified (bytes key.val) (bytes lambda.val))).elim (.error .Key) .ok) fun c s =>
        c.accepts = accepts ∧ c.key.val = key.val ∧ bytes c.sig.val = s ∧ c.sig.val.length = 3309 ⦄ := by
  unfold keygen.seeds.Certificate.make
  try unfold alloc.vec.Vec.deref
  step as ⟨a, ea⟩
  step with law.sign secret key a as ⟨o, eo, lo⟩
  cases o with
  | none => simp [← ea, ← eo, Gives]
  | some v =>
    step as ⟨k, ek⟩
    simpa [← ea, ← eo, Gives, ek] using lo v rfl
@[step] theorem certificate_valid_spec (c ids purpose) (named : Slice (Std.Array U8 64#usize)) (lambda)
    (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π) (hc : (toCertificate c).Fits) :
    keygen.seeds.Certificate.valid c ids purpose named lambda ⦃ r =>
      r = true ↔ E.Certifies (strings named.val) (bytes lambda.val) (toCertificate c) ⦄ := by
  unfold keygen.seeds.Certificate.valid
  obtain ⟨-, hk, -⟩ := hc
  simp only [toCertificate, bytes_length] at hk
  have dk : c.key.deref.val.length = 1952 := by rw [deref_val, hk]
  step with law.nameOf c.key.deref (by simp [Brief, hk]) as ⟨a, ea⟩
  simp only [contains_mem, bind_tc_ok, quorum, decide_eq_true_eq]
  have m : E.nameOf (bytes c.key.val) ∈ strings named.val ↔ a ∈ named.val := by rw [← mem_strings, ea, deref_val]
  split
  · step as ⟨a1, e1⟩
    step with law.verify c.key.deref a1 c.sig.deref as ⟨b, eb⟩
    split
    · step*
      rw [r_post "accept" (by rw [s4_post]; rfl)]
      simp_all [Setting.Certifies, toCertificate]
    · simp_all [Setting.Certifies, toCertificate]
  · simp_all [Setting.Certifies, toCertificate]
@[step] theorem first_digest_spec (purpose l) (hp : bytes purpose.val = E.π) :
    keygen.seeds.first_digest purpose l ⦃ r => bytes r.val = E.kd0 (bytes l.val) ⦄ := by
  unfold keygen.seeds.first_digest
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  rw [r_post "kd0" (by rw [s_post]; rfl)]
  simp_all [Setting.kd0]
@[step] theorem entry_spec (purpose) (i l : Usize) (b) (hp : bytes purpose.val = E.π) :
    keygen.seeds.entry purpose i l b ⦃ r => bytes r.val = E.entry i.val l.val (bytes b.val) ⦄ := by
  unfold keygen.seeds.entry
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  rw [out_post "table-entry" (by rw [s2_post]; rfl)]
  simp_all [Setting.entry]
end

end Refine.StatelessKeygen
