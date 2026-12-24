import Refine.RimeEarned.Proof.View.Seeds
/-! # The sums of pads -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Seeds
open Basics ControlFlow
theorem mapM_succ {α : Type} (f : ℕ → Except Why α) (k : ℕ) : (List.range (k + 1)).mapM f =
    (List.range k).mapM f >>= fun l => f k >>= fun a => pure (l ++ [a]) := by
  rw [List.range_succ, List.mapM_append]
  cases (List.range k).mapM f with
  | error w => rfl
  | ok l => rw [List.mapM_cons, List.mapM_nil]; cases f k <;> rfl
/-- A loop that runs a step while no step has refused. -/
theorem try_loop {σ α : Type} (body : Span × σ × Res Unit → Result (ControlFlow (Span × σ × Res Unit) (σ × Res Unit)))
    (f : ℕ → Except Why α) (I : ℕ → σ → List α → Prop) (n : Usize) (s : σ) (h0 : I 0 s [])
    (hs : ∀ (i : Usize) it it' s l, i.val < n.val → nextOf it = ok (some i, it') → I i.val s l → body (it, s, .Ok ())
      ⦃ r => ∃ s' r', r = cont (it', s', r') ∧ Gives (fun _ a => I (i.val + 1) s' (l ++ [a])) r' (f i.val) ⦄)
    (hk : ∀ i it it' s e, nextOf it = ok (some i, it') → body (it, s, .Err e) = ok (cont (it', s, .Err e)))
    (hd : ∀ it it' s r, nextOf it = ok (none, it') → body (it, s, r) = ok (done (s, r))) :
    loop body (⟨0#usize, n⟩, s, .Ok ()) ⦃ y => Gives (fun _ l => I n.val y.1 l) y.2 ((List.range n.val).mapM f) ⦄ := by
  refine index_loop body (fun k y => Gives (fun _ l => I k y.1 l) y.2 ((List.range k).mapM f)) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro i it it' ⟨s, r⟩ hi e h
    rw [mapM_succ]
    cases r <;> cases e' : (List.range i.val).mapM f <;> rw [e'] at h
    · exact h.elim
    · refine spec_mono (hs i it it' s _ hi e h) ?_
      rintro _ ⟨s', r', rfl, h'⟩
      refine ⟨_, rfl, ?_⟩
      cases r' <;> cases e'' : f i.val <;> rw [e''] at h' <;> exact h'
    · rw [hk i it it' s _ e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
    · exact h.elim
  · rintro it it' ⟨s, r⟩ e h
    rw [hd it it' s r e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem nats_at {ty} (l : List (UScalar ty)) (p : ℕ) : (nats l)[p]! = (l[p]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[p]?
  · simp
  · rfl
theorem add_pads_spec (pads : Slice U8) (sum : Slice U16) (hl : sum.val.length ≤ pads.val.length)
    (hb : ∀ p < sum.val.length, (sum.val[p]!).val < 2 ^ 15) : view.add_pads pads sum
    ⦃ r => r.val.length = sum.val.length ∧ ∀ p < sum.val.length, (r.val[p]!).val = (sum.val[p]!).val + (pads.val[p]!).val ⦄ := by
  unfold view.add_pads view.add_pads_loop
  refine spec_mono (fill_list (·.val) _ (fun j (u : U16) => u.val = (sum.val[j]!).val + (pads.val[j]!).val) _ _ sum (by simp)
    (by simp) ?_ ?_) ?_
  · intro i it it' s _ hi e hl' _ h2
    unfold view.add_pads_loop.body
    simp only [e, bind_tc_ok, lift]
    have hi' : i.val < sum.val.length := by simpa using hi
    refine spec_bind (slice_index s i (by omega)) fun a ha => spec_bind (slice_index pads i (by omega)) fun b hb' => ?_
    step as ⟨s', hs'⟩
    refine ⟨_, _, ?_, by rw [hs']; simp; rfl, rfl⟩
    have := hb _ hi'
    have := b.hBounds
    rw [h2 _ (.inr le_rfl)] at ha
    rw [core.num.U16.wrapping_add_val_eq, core.convert.num.FromU16U8.from_val_eq, Scalar.size_eq, ← ha, ← hb'] at *
    simp only [UScalarTy.numBits] at *
    omega
  · intro it it' s e
    unfold view.add_pads_loop.body
    simp [e]
  · rintro r ⟨hl, h1, -⟩
    exact ⟨hl, fun p hp => h1 p (by simp) (by simpa using hp)⟩
theorem unpacked_four (l : List U8) (p : ℕ) : unpacked 4 (bytes l) p = ((l[p / 2]!).val >>> (4 * (p % 2)) % 16 : ℕ) := by
  rw [unpacked, bitsToInteger_part]
  refine congrArg _ (Nat.eq_of_testBit_eq fun q => ?_)
  rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_div_two_pow,
    number_bit, bit_bytes]
  by_cases c : q < 4
  · rw [show (q + 4 * p) / 8 = p / 2 by omega, show (q + 4 * p) % 8 = 4 * (p % 2) + q by omega]
  · simp [c]
theorem add_nibbles_spec (top sum : Slice U8) (hl : sum.val.length = 2 * top.val.length) : view.add_nibbles top sum
    ⦃ r => r.val.length = sum.val.length ∧
      ∀ p < sum.val.length, ((r.val[p]!).val : ℤ) = ((sum.val[p]!).val + unpacked 4 (bytes top.val) p) % 16 ⦄ := by
  unfold view.add_nibbles view.add_nibbles_loop
  have big : sum.val.length ≤ Usize.max := sum.property
  refine index_loop _ (fun k (r : Slice U8) => r.val.length = sum.val.length ∧
    (∀ p < 2 * k, ((r.val[p]!).val : ℤ) = ((sum.val[p]!).val + unpacked 4 (bytes top.val) p) % 16) ∧
    ∀ p, 2 * k ≤ p → r.val[p]! = sum.val[p]!) _ _ _ _ (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' s hi e ⟨a1, a2, a3⟩
    have hi : i.val < top.val.length := by simpa using hi
    unfold view.add_nibbles_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    refine spec_bind (slice_index s j (by omega)) fun u hu => spec_bind (slice_index top i hi) fun t ht => ?_
    step as ⟨j', hj'⟩
    step as ⟨s1, hs1⟩
    step as ⟨j6, hj6⟩
    step as ⟨j7, hj7⟩
    have v1 : s1.val = s.val.set (2 * i.val) (core.num.U8.wrapping_add u t &&& 15#u8) := by rw [hs1, ← hj']; simp
    have l1 : s1.val.length = sum.val.length := by rw [v1]; simpa using a1
    refine spec_bind (slice_index s1 j7 (by omega)) fun w hw => spec_bind (slice_index top i hi) fun t' ht' => ?_
    step as ⟨t4, ht4⟩
    step as ⟨j12, hj12⟩
    step as ⟨j13, hj13⟩
    step as ⟨s2, hs2⟩
    have v2 : s2.val = s1.val.set (2 * i.val + 1) (core.num.U8.wrapping_add w t4 &&& 15#u8) := by
      rw [hs2, ← hj12, ← hj13]; simp
    have low (a b : U8) : (core.num.U8.wrapping_add a b &&& 15#u8).val = (a.val + b.val) % 16 := by
      rw [Scalar.and_low (k := 4) (by rfl), core.num.U8.wrapping_add_val_eq, Scalar.size_eq]
      simp only [UScalarTy.numBits]; omega
    rw [v1, hj7, hj6, get_set _ _ _ _ (by omega), if_neg (by omega), a3 _ (by omega)] at hw
    rw [hj, a3 _ le_rfl] at hu
    refine ⟨_, rfl, by rw [v2, v1]; simpa using a1, fun p hp => ?_, fun p hp => ?_⟩
    · rw [v2, get_set _ _ _ _ (by rw [v1]; simp; omega), v1, get_set _ _ _ _ (by omega)]
      split_ifs with c1 c2
      · rw [low, unpacked_four, c1, hw, ht4, ht', show (2 * i.val + 1) / 2 = i.val by omega, show (2 * i.val + 1) % 2 = 1 by omega]
        push_cast; omega
      · rw [low, unpacked_four, c2, hu, ht, show 2 * i.val / 2 = i.val by omega, show 2 * i.val % 2 = 0 by omega]
        push_cast; simp
      · exact a2 p (by omega)
    · rw [v2, get_set _ _ _ _ (by rw [v1]; simp; omega), v1, get_set _ _ _ _ (by omega), if_neg (by omega), if_neg (by omega),
        a3 p (by omega)]
  · rintro it it' s e ⟨a1, a2, -⟩
    unfold view.add_nibbles_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, fun p hp => a2 p (by simpa [hl] using hp)⟩
theorem zeros_at {ty} (n p : ℕ) (z : UScalar ty) (hz : z.val = 0) : ((List.replicate n z)[p]!).val = 0 := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs
  · exact hz
  · simp
theorem mapM_zipIdx {α : Type} (S : List ℕ) (f : ℕ × ℕ → Except Why α) :
    S.zipIdx.mapM f = (List.range S.length).mapM fun a => f (S[a]!, a) := by
  have : S.zipIdx = (List.range S.length).map fun a => (S[a]!, a) :=
    List.ext_getElem (by simp) fun i h1 _ => by
      have : i < S.length := by simpa using h1
      simp [this]
  rw [this, List.mapM_map]; rfl
end Seeds
end Refine.RimeEarned
