import Refine.Ogive.Proof.Recover.Identity
import Refine.Ogive.Proof.Sets.Sets
/-! # The decoder of descriptions -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}

theorem place_in_spec (keys : Slice (alloc.vec.Vec U8)) (vk : Slice U8) (h : keys.length < 2 ^ 16) : describe.place_of keys vk
    ⦃ r => r.val = if bytes vk.val ∈ owned keys.val then (owned keys.val).idxOf (bytes vk.val) + 1 else 0 ⦄ := by
  have h : keys.val.length < 2 ^ 16 := h
  unfold describe.place_of describe.place_of_loop
  refine index_loop _ (fun k (r : U16) => r.val = if bytes vk.val ∈ (owned keys.val).take k then (owned keys.val).idxOf (bytes vk.val) + 1 else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e hr
    have hj : j.val < keys.val.length := by simpa using hj
    have t := owned_take hj
    unfold describe.place_of_loop.body
    simp only [e, bind_tc_ok]
    split
    · next z =>
      have n : bytes vk.val ∉ (owned keys.val).take j.val := fun m => by rw [if_pos m, z] at hr; simp at hr
      step as ⟨v, hv⟩
      refine spec_bind (same_spec _ _) fun b hb => ?_
      have hv : v = keys.val[j.val] := by rw [hv]
      rw [deref_val, hv] at hb
      split
      · next y =>
        have q : bytes keys.val[j.val].val = bytes vk.val := by simpa [y] using hb
        have c : (UScalar.cast .U16 j).val = j.val := by simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
        simp only [lift, bind_tc_ok]
        step as ⟨f, hf⟩
        refine ⟨_, rfl, ?_⟩
        rw [t, if_pos (by simp [q]), hf, c]
        congr 1
        rw [← List.take_append_drop (j.val + 1) (owned keys.val), t, List.append_assoc, List.idxOf_append, if_neg n, q]
        simp; omega
      · next y =>
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        have q : bytes vk.val ≠ bytes keys.val[j.val].val := fun q => y (by rw [hb, q]; simp)
        rw [hr, if_neg n, if_neg (by rw [t]; simp only [List.mem_append, List.mem_singleton]; tauto)]
    · next z =>
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have m : bytes vk.val ∈ (owned keys.val).take j.val := by
        by_contra n; rw [if_neg n] at hr; exact z (UScalar.eq_of_val_eq hr)
      rw [hr, if_pos m, if_pos (by rw [t]; simp [m])]
  · intro it it' r e hr
    unfold describe.place_of_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hr
theorem read_keys_spec (b : Slice U8) (a t : Usize) (ht : t.val ≤ 16) (h : a.val + 2592 * t.val ≤ b.val.length) :
    describe.read_keys b a t ⦃ keys distinct => owned keys.val = (upTo t.val fun j => part (bytes b.val) (a.val + 2592 * j) 2592) ∧
      (distinct = true ↔ (owned keys.val).Nodup) ⦄ := by
  have := b.property
  have := usize_big
  have c := consts.2.2.2.2.2.2.2.2.2.1
  unfold describe.read_keys describe.read_keys_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) =>
    owned z.1.val = (upTo k fun j => part (bytes b.val) (a.val + 2592 * j) 2592) ∧ (z.2 = true ↔ (owned z.1.val).Nodup)) _ _ _ _ (by simp)
    ⟨rfl, by simp [owned]⟩ ?_ ?_
  · rintro j it it' ⟨keys, ds⟩ hj e ⟨hk, hd⟩
    dsimp only at hk hd
    have lk : keys.val.length = j.val := by simpa using congrArg List.length hk
    unfold describe.read_keys_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨s, es, ls⟩
    step as ⟨vk, hv⟩
    refine spec_bind (place_in_spec _ _ (by simp [Slice.length]; omega)) fun i5 h5 => ?_
    step as ⟨keys1, hk1⟩
    have q : bytes vk.val = part (bytes b.val) (a.val + 2592 * j.val) 2592 := by
      rw [hv, es, slice_bytes, h4, h1, h3, h2, hi, c]
      congr 1; omega
    have o : owned keys1.val = owned keys.val ++ [bytes vk.val] := by rw [hk1, owned_push]
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [o, hk, q, upTo_succ]
    · simp only [deref_val] at h5
      rw [o, List.nodup_append_comm, List.singleton_append, List.nodup_cons, Bool.and_eq_true, hd, and_comm, decide_eq_true_eq]
      refine and_congr_left fun _ => ⟨fun z m => ?_, fun m => UScalar.eq_of_val_eq (by rw [h5, if_neg m]; rfl)⟩
      rw [if_pos m, z] at h5; simp at h5
  · rintro it it' ⟨keys, ds⟩ e hk
    unfold describe.read_keys_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hk⟩
theorem within_all {N : ℕ} (hN : N ≤ 16) (team a : U16) (ha : a.val = 2 ^ N - 1) : (team &&& ~~~a) = 0#u16 ↔ Within team.val N := by
  rw [and_not_zero', ha, Nat.and_two_pow_sub_one_eq_mod, Within]
  exact ⟨fun h => h ▸ Nat.mod_lt _ (by positivity), Nat.mod_eq_of_lt⟩
theorem other_val {N : ℕ} (hN : N ≤ 16) (team a : U16) (ha : a.val = 2 ^ N - 1) (hw : Within team.val N) :
    (a &&& ~~~team).val = (2 ^ N - 1) ^^^ team.val := by
  rw [and_val, ha]
  refine Nat.eq_of_testBit_eq fun i => ?_
  have e : (~~~team).val.testBit i = (decide (i < 16) && !team.val.testBit i) := by
    show (~~~team.bv).toNat.testBit i = _
    rw [BitVec.testBit_toNat, BitVec.getLsbD_not]; rfl
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, e]
  by_cases c : i < N
  · simp [c, show i < 16 by omega]
  · simp [c, Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : N ≤ i)))]
theorem terms_fit_spec (f) {x ρ} (h : IsRow x ρ) (t n team : U16) : describe.terms f x t n team ⦃ r => match r with
    | .Ok y => IsTerms y ⟨form f, ρ, t.val, n.val, team.val⟩
    | .Err e => e = .Malformed ∧ ¬ Terms.Fit ⟨form f, ρ, t.val, n.val, team.val⟩ ⦄ := by
  have en := h.fields.2.1
  unfold describe.terms
  rw [form_eq, bind_tc_ok, form_three]
  split
  · next c =>
    have c : form f = .three := by simpa using c
    have no (q : ¬ (ρ.n ≠ 0 ∧ n.val = ρ.n ∧ 2 ≤ t.val ∧ t.val ≤ 3 ∧ team.val = 0)) :
        Abort.Malformed = .Malformed ∧ ¬ Terms.Fit ⟨form f, ρ, t.val, n.val, team.val⟩ :=
      ⟨rfl, fun k => q (by simpa [c] using k.2)⟩
    refine spec_bind (row_three_spec h) fun b hb => ?_
    split
    swap
    · next k => exact (spec_ok _).2 (no fun q => k (hb.2 q.1))
    next k =>
    split
    · exact (spec_ok _).2 (no fun q => by scalar_tac)
    split
    · exact (spec_ok _).2 (no fun q => by scalar_tac)
    split
    · exact (spec_ok _).2 (no fun q => by scalar_tac)
    split
    · exact (spec_ok _).2 (no fun q => by scalar_tac)
    have := (h.tame.three (hb.1 k)).2.1
    have e : n.val = ρ.n := by scalar_tac
    refine spec_bind (singles_spec n (by omega)) fun v hv => (spec_ok _).2 ⟨⟨h.1, ?_⟩, rfl, h, rfl, rfl, rfl, ?_⟩
    · rw [if_pos c]; exact ⟨hb.1 k, e, by scalar_tac, by scalar_tac, by scalar_tac⟩
    · rw [Terms.blocks, if_pos c]; exact hv
  next c =>
  have c : form f ≠ .three := by simpa using c
  have no (q : ¬ (ρ.n = 0 ∧ 4 ≤ n.val ∧ n.val ≤ 16 ∧ 2 ≤ t.val ∧ t.val ≤ 4 ∧ Within team.val n.val ∧ has team.val 1 ∧ 2 ≤ size team.val ∧
      2 ≤ size ((2 ^ n.val - 1) ^^^ team.val))) : Abort.Malformed = .Malformed ∧ ¬ Terms.Fit ⟨form f, ρ, t.val, n.val, team.val⟩ :=
    ⟨rfl, fun k => q (by have := k.2; rwa [if_neg c] at this)⟩
  refine spec_bind (row_three_spec h) fun b hb => ?_
  split
  · next k => exact (spec_ok _).2 (no fun q => hb.1 k q.1)
  next k =>
  split
  · exact (spec_ok _).2 (no fun q => by scalar_tac)
  split
  · exact (spec_ok _).2 (no fun q => by scalar_tac)
  split
  · exact (spec_ok _).2 (no fun q => by scalar_tac)
  split
  · exact (spec_ok _).2 (no fun q => by scalar_tac)
  have hn : n.val ≤ 16 := by scalar_tac
  simp only [lift, bind_tc_ok]
  refine spec_bind (all_spec' n hn) fun a ha => spec_bind (all_spec' n hn) fun a' ha' => ?_
  have w := within_all hn team a' ha'
  split
  · next z => exact (spec_ok _).2 (no fun q => by simp [w.2 q.2.2.2.2.2.1] at z)
  next z =>
  have w : Within team.val n.val := w.1 (by by_contra q; exact z (bne_iff_ne.2 q))
  have o := other_val hn team a ha w
  refine spec_bind (has_spec _ _) fun b2 h2 => ?_
  split
  swap
  · next y => exact (spec_ok _).2 (no fun q => y (h2.2 q.2.2.2.2.2.2.1))
  next y =>
  refine spec_bind (size_spec _) fun s1 e1 => ?_
  split
  · exact (spec_ok _).2 (no fun q => by scalar_tac)
  refine spec_bind (size_spec _) fun s2 e2 => ?_
  rw [o] at e2
  split
  · exact (spec_ok _).2 (no fun q => by scalar_tac)
  step as ⟨lo, elo⟩
  step as ⟨hi, ehi⟩
  refine ⟨⟨h.1, ?_⟩, rfl, h, rfl, rfl, rfl, ?_⟩
  · rw [if_neg c]
    exact ⟨by by_contra q; exact k (hb.2 q), by scalar_tac, hn, by scalar_tac, by scalar_tac, w, h2.1 y, by scalar_tac,
      by unfold Terms.other; scalar_tac⟩
  · have e1 : lo.val = min team.val (a &&& ~~~team).val := by rw [elo]; simp only [core.cmp.impls.OrdU16.min]; split <;> scalar_tac
    have e2 : hi.val = max team.val (a &&& ~~~team).val := by rw [ehi]; simp only [core.cmp.impls.OrdU16.max]; split <;> scalar_tac
    rw [Terms.blocks, if_neg c, Terms.other, ← o, ← e1, ← e2]
    simp [alloc.slice.Slice.into_vec, nats]
/-- The terms that the head of a description names. -/
def headTerms (b : Bytes) : Step Terms := do
  let form ← must .malformed [Form.three, .pairs, .slots][num b 1 1]?
  let ρ ← must .malformed (Row.find (num b 2 1))
  let τ : Terms := ⟨form, ρ, num b 3 1, num b 4 1, num b 6 2⟩
  need τ.Fit .malformed
  pure τ
theorem read_terms_spec (b : Slice U8) (h : 8 ≤ b.val.length) :
    describe.read_terms b ⦃ r => Gave IsTerms r (headTerms (bytes b.val)) ∧ ∀ e, r = .Err e → e = .Malformed ⦄ := by
  have rest (f : params.Form) : (do
      let i1 ← Slice.index_usize b 2#usize
      let o ← params.Row.find i1
      match o with
      | none => ok (core.result.Result.Err Abort.Malformed)
      | some row =>
        let i2 ← Slice.index_usize b 3#usize
        let i3 ← lift (core.convert.num.FromU16U8.from i2)
        let i4 ← Slice.index_usize b 4#usize
        let i5 ← lift (core.convert.num.FromU16U8.from i4)
        let i6 ← Slice.index_usize b 6#usize
        let i7 ← Slice.index_usize b 7#usize
        let i8 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i6, i7 ]))
        describe.terms f row i3 i5 i8) ⦃ r => Gave IsTerms r (do
          let ρ ← must .malformed (Row.find (num (bytes b.val) 2 1))
          let τ : Terms := ⟨form f, ρ, num (bytes b.val) 3 1, num (bytes b.val) 4 1, num (bytes b.val) 6 2⟩
          need τ.Fit .malformed
          pure τ) ∧ ∀ e, r = .Err e → e = .Malformed ⦄ := by
    have g (i : Usize) (hi : i.val < 8) : Slice.index_usize b i ⦃ y => y = b.val[i.val]! ⦄ :=
      Rime.Tie.slice_index b i (by omega)
    refine spec_bind (g _ (by decide)) fun i1 e1 => spec_bind (find_spec i1) fun o ho => ?_
    rw [num_one _ (by omega), show (b.val[2]!).val = i1.val by rw [e1]; rfl]
    generalize Row.find i1.val = o' at ho
    cases ho with
    | none => exact (spec_ok _).2 ⟨rfl, by simp⟩
    | @some x ρ hx =>
      simp only [lift, bind_tc_ok]
      refine spec_bind (g _ (by decide)) fun i2 e2 => spec_bind (g _ (by decide)) fun i4 e4 => spec_bind (g _ (by decide)) fun i6 e6 =>
        spec_bind (g _ (by decide)) fun i7 e7 => spec_mono (terms_fit_spec f hx _ _ _) fun r hr => ?_
      have a3 : (core.convert.num.FromU16U8.from i2).val = num (bytes b.val) 3 1 := by rw [num_one _ (by omega), e2]; simp
      have a4 : (core.convert.num.FromU16U8.from i4).val = num (bytes b.val) 4 1 := by rw [num_one _ (by omega), e4]; simp
      have a6 : (core.num.U16.from_le_bytes (Array.make 2#usize [ i6, i7 ])).val = num (bytes b.val) 6 2 := by
        rw [num_two _ (by omega), u16_from_le, e6, e7]; rfl
      rw [a3, a4, a6] at hr
      simp only [must, step_ok]
      cases r with
      | Ok y => rw [need_pos hr.fit]; exact ⟨hr, by simp⟩
      | Err e => rw [need_neg hr.2, hr.1]; exact ⟨rfl, by simp⟩
  unfold describe.read_terms headTerms
  refine spec_bind (Rime.Tie.slice_index b 1#usize (by scalar_tac)) fun i e => ?_
  rw [num_one _ (by omega), show (b.val[1]!).val = i.val by rw [e]; rfl]
  split
  · exact rest .Three
  · exact rest .Pairs
  · exact rest .Slots
  · next n0 n1 n2 =>
    have : 3 ≤ i.val := by
      by_contra q
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with q | q | q
      exacts [n0 (UScalar.eq_of_val_eq q), n1 (UScalar.eq_of_val_eq q), n2 (UScalar.eq_of_val_eq q)]
    rw [List.getElem?_eq_none (by simpa using this)]
    exact (spec_ok _).2 ⟨rfl, by simp⟩
omit X in
theorem readDescription_eq (b : Bytes) : readDescription b = (do
    need (8 ≤ b.length ∧ num b 0 1 = 3) .malformed
    let τ ← headTerms b
    let keys := upTo τ.N fun j => part b (8 + num b 5 1 + 2592 * j) 2592
    need (b.length = 8 + num b 5 1 + 2592 * τ.N ∧ keys.Nodup) .malformed
    pure ⟨b, τ, keys⟩) := by
  unfold readDescription headTerms
  congr 1; funext _
  cases [Form.three, .pairs, .slots][num b 1 1]? with
  | none => rfl
  | some f => cases Row.find (num b 2 1) with
    | none => rfl
    | some ρ =>
      simp only [must, step_ok]
      by_cases c : Terms.Fit ⟨f, ρ, num b 3 1, num b 4 1, num b 6 2⟩
      · rw [need_pos c]; simp only [c, true_and, step_ok, step_pure]
      · rw [need_neg c, need_neg fun q => c q.1]; rfl
omit X in
theorem headTerms_N {b : Bytes} {τ} (h : headTerms b = .ok τ) : τ.N = num b 4 1 := by
  unfold headTerms at h
  cases e : [Form.three, .pairs, .slots][num b 1 1]? <;> cases e' : Row.find (num b 2 1) <;> simp only [e, e', must, step_ok, step_err] at h <;>
    try cases h
  unfold need at h
  split at h
  · cases h; rfl
  · cases h
theorem description_read_spec (hX : Computes φ) (b : Slice U8) :
    describe.Description.read b ⦃ r => Gave (IsDescription φ) r (readDescription (bytes b.val)) ⦄ := by
  have := usize_big
  have c := consts.2.2.2.2.2.2.2.2.2.1
  have hh : describe.HEAD.val = 8 := by simp [describe.HEAD]
  have hv : describe.VERSION.val = 3 := by simp [describe.VERSION]
  rw [readDescription_eq, bytes_length]
  unfold describe.Description.read
  dsimp only
  split
  · rw [need_neg fun q => by scalar_tac]; exact (spec_ok _).2 rfl
  have l : 8 ≤ b.val.length := by scalar_tac
  refine spec_bind (Rime.Tie.slice_index b 0#usize (by scalar_tac)) fun i e => ?_
  have e : num (bytes b.val) 0 1 = i.val := by rw [num_one _ (by omega), e]; rfl
  split
  · rw [need_neg fun q => by scalar_tac]; exact (spec_ok _).2 rfl
  rw [need_pos ⟨l, by scalar_tac⟩, step_ok]
  refine spec_bind (read_terms_spec b l) fun r ⟨hr, _⟩ => try_gave hr (fun _ => residual_err _ _) fun x τ hx eτ => ?_
  have hN := hx.fit.N.2.1
  have en := hx.N
  refine spec_bind (Rime.Tie.slice_index b 5#usize (by scalar_tac)) fun i5 e5 => ?_
  have e5 : num (bytes b.val) 5 1 = i5.val := by rw [num_one _ (by omega), e5]; rfl
  have := i5.hBounds
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨m, hm⟩
  step as ⟨z, hz⟩
  have ha : a.val = 8 + num (bytes b.val) 5 1 := by rw [ha, e5, hh]; simp
  have hm : m.val = 2592 * τ.N := by rw [hm, c, ← en]; simp
  split
  · rw [need_neg fun q => by scalar_tac]; exact (spec_ok _).2 rfl
  have lb : b.val.length = 8 + num (bytes b.val) 5 1 + 2592 * τ.N := by scalar_tac
  have n' : (core.convert.num.FromUsizeU16.from x.n).val = τ.N := by rw [← en]; simp
  refine spec_bind (read_keys_spec b a _ (by omega) (by omega)) fun ⟨keys, ds⟩ ⟨hk, hd⟩ => ?_
  rw [ha, n'] at hk
  show (if ds = true then _ else _ : Result _) ⦃ _ ⦄
  split
  swap
  · next y => rw [need_neg fun q => y (hd.2 (hk ▸ q.2))]; exact (spec_ok _).2 rfl
  next y =>
  rw [need_pos ⟨lb, hk ▸ hd.1 y⟩]
  step as ⟨v, ev⟩
  refine spec_bind (description_id_spec hX b) fun d hd => (spec_ok _).2 ⟨⟨by rw [Same, ev], ?_⟩, hx, ⟨hk, by simp, ?_⟩, hd⟩
  · simp only [bytes_length, UScalarTy.numBits] at this ⊢; omega
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    have := List.mem_range.1 hj
    exact part_length _ (by rw [bytes_length]; omega)
theorem party_of_spec (hX : Computes φ) {x d} (h : IsDescription φ x d) (seed) :
    describe.Description.party_of x seed ⦃ r =>
      Gave (fun (i : U16) j => i.val = j ∧ j ∈ d.τ.parties) r (d.partyOf φ (bytes seed.val)) ⦄ := by
  obtain ⟨k1, k2, -⟩ := h.keys
  have := h.terms.fit.N.2.1
  have l : x.keys.val.length = d.τ.N := by rw [← k2, ← k1, owned_len]
  unfold describe.Description.party_of Description.partyOf
  refine spec_bind (identity_key_spec hX seed) fun r hr => try_gave hr (fun _ => residual_err _ _) fun v vk hv _ => ?_
  dsimp only
  rw [wiped_new, bind_tc_ok]
  refine spec_bind (place_in_spec _ _ (by simp [Slice.length]; omega)) fun i hi => ?_
  rw [deref_val, deref_val, show owned x.keys.val = d.keys from k1, show bytes v.val = vk from hv] at hi
  by_cases m : vk ∈ d.keys
  · rw [if_pos m] at hi
    rw [if_neg (by scalar_tac), need_pos m]
    refine (spec_ok _).2 ⟨hi, Terms.mem_parties.2 ⟨by omega, ?_⟩⟩
    have := List.idxOf_lt_length_iff.2 m
    omega
  · rw [if_neg m] at hi
    rw [if_pos (by scalar_tac), need_neg m]
    exact (spec_ok _).2 rfl
end Refine.Ogive
