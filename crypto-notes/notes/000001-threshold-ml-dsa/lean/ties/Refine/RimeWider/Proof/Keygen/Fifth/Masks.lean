import Refine.RimeWider.Proof.Keygen.Fifth.Parted
/-! # The pieces that a party deals, and the masks of its pairs -/
noncomputable section
namespace Refine.RimeWider.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (word_set word_at get_set slice_index vec_index allRed_of word_lt unpackAt_lt)

theorem wide16 (u : U16) : (core.convert.num.FromUsizeU16.from u).val = u.val := by simp
theorem Small.add {A B : ℤ} {a b : Pair} (ha : Small A a) (hb : Small B b) : Small (A + B) (a + b) := fun p => by
  have e : coef (a + b) p = coef a p + coef b p := by unfold coef; split_ifs <;> simp
  rw [e]; exact (abs_add_le _ _).trans (add_le_add (ha p) (hb p))
theorem small_zero : Small 0 0 := fun p => by unfold coef; split_ifs <;> simp
theorem reach_pos (v : (ℕ × ℕ) × (ℕ × ℕ)) : 0 ≤ reach v := by
  refine le_trans ?_ (le_max_left _ _)
  unfold Rime.Lemmas.Sampler.bound Rime.Lemmas.Sampler.half
  refine add_nonneg (by positivity) (Int.fdiv_nonneg (List.sum_nonneg fun x hx => ?_) (by norm_num))
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  positivity
/-- The value of every, and the sum of the values on its list. -/
theorem every_eq (l : List ℕ) (f : ℕ → Option Pair) : (∀ m ∈ l, (f m).isSome) →
    ∃ x, every l f = some x ∧ (l.map x).sum = (l.map fun m => (f m).getD 0).sum := fun h =>
  ⟨_, if_pos h, congrArg _ (List.map_congr_left fun _ hm => if_pos hm)⟩
theorem vec_from {T : Type} (s : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ x => x.val = s.val.drop a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ s.slice h) fun _ h => h.1
theorem tens_drop (n : ℕ) (b : Bytes) (a : ℕ) : tens n (b.drop a) 0 = tens n b a := by
  funext p; simp only [tens, num, part, List.drop_drop, zero_add]

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem dealt_spec {x : keygen.KeyGen} {w : Run} {n : ℕ} (h : Core φ x w n) (salt : Array U8 64#usize)
    (rho : Array U8 32#usize) : let l := (w.held φ).filter (w.d.ρ.Deals φ w.i); let f m := piece φ w.d.ρ (w.seeds m) (bytes salt.val) m
    keygen.KeyGen.dealt { x with salt := salt, rho := rho } ⦃ v good => ∃ y, IsVec v.val y ∧ Small (2 ^ 31) y ∧
      (good = true ↔ ∀ m ∈ l, (f m).isSome) ∧ (good = true → y = (l.map fun m => (f m).getD 0).sum) ⦄ := by
  intro l f
  have big := usize_big
  have hρ := h.setup.row.listed
  have T := tame hρ
  have hl : x.held.val.length = (w.held φ).length := by rw [← h.held, nats_length]
  have few : (w.held φ).length ≤ w.d.ρ.most := held_length hρ _
  have few' := T.counts.1
  have nd : (w.held φ).Nodup := held_nodup _
  unfold keygen.KeyGen.dealt
  refine spec_bind (piece_shape_spec h.setup.row) fun s hs => spec_bind zero_long_spec fun z hz => ?_
  unfold keygen.KeyGen.dealt_loop
  refine index_loop _ (fun k (st : alloc.vec.Vec U8 × alloc.vec.Vec Long × Bool) => st.1 = x.seeds ∧ ∃ y, IsVec st.2.1.val y ∧
    Small (k * reach w.d.ρ.piece) y ∧ let l := ((w.held φ).take k).filter (w.d.ρ.Deals φ w.i)
    (st.2.2 = true ↔ ∀ m ∈ l, (f m).isSome) ∧ (st.2.2 = true → y = (l.map fun m => (f m).getD 0).sum)) _ _ _ _ (by simp)
    ⟨rfl, 0, hz, by simpa using small_zero, by simp, by simp⟩ ?_ ?_
  · rintro m it it' ⟨sd, acc, good⟩ hm e ⟨rfl, y, hy, sy, g1, g2⟩
    have hm : m.val < x.held.val.length := by simpa using hm
    dsimp only at hy g1 g2
    unfold keygen.KeyGen.dealt_loop.body
    simp only [e, bind_tc_ok, Std.lift]
    refine spec_bind (vec_index x.held m hm) fun pl epl => ?_
    have ep : pl.val = (w.held φ)[m.val]'(by omega) := by
      simp only [← h.held, nats, List.getElem_map, epl, getElem!_pos x.held.val m.val hm]
    have mem : pl.val ∈ w.held φ := ep ▸ List.getElem_mem _
    have lt : pl.val < (w.d.ρ.holders φ).length := (mem_holding.1 mem).1
    have hh : x.s.holders.val.length = (w.d.ρ.holders φ).length := by simpa using congrArg List.length h.setup.holders
    refine spec_bind (vec_index x.s.holders pl (by omega)) fun u eu => ?_
    rw [eu]
    refine spec_bind (deals_spec h.setup pl lt) fun j hj => ?_
    have tk : (w.held φ).take (m.val + 1) = (w.held φ).take m.val ++ [pl.val] := by rw [ep, List.take_succ_eq_append_getElem]
    split
    · rename_i c
      have c : w.d.ρ.Deals φ w.i pl.val := (hj _).2 (by rw [c, h.party.1])
      step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      step as ⟨b, hb⟩
      refine spec_bind (AllLive.Tie.vec_range x.seeds a b (by omega) (by rw [h.seeds.1]; omega)) fun seed es => ?_
      have es : bytes seed.val = w.seeds pl.val := by
        rw [← h.seeds.2 _ mem (.inr c), es, ep, nd.idxOf_getElem, part, bytes_take, bytes_drop, show b.val - a.val = 32 by omega, ha]
      refine spec_bind (vec_index x.held m hm) fun pl' epl' => ?_
      rw [epl', ← epl]
      refine spec_bind (piece_spec hX hs seed salt pl) ?_
      rintro ⟨p, fine⟩ ⟨y', hy', sy', ey'⟩
      refine spec_bind (ct.open_spec _ fine) fun b' eb' => ?_
      simp only [alloc.vec.Vec.deref_mut]
      have r1 := T.reach.1
      have r0 := reach_pos w.d.ρ.piece
      refine spec_bind (add_small_spec _ _ hy (by simpa [alloc.vec.Vec.deref] using hy') sy sy' ?_) fun t ht => ?_
      · have : (m.val : ℤ) * reach w.d.ρ.piece ≤ 735471 * 2 ^ 16 := mul_le_mul (by omega) r1.le r0 (by norm_num)
        omega
      rw [es] at ey'
      have fp : f pl.val = if fine then some y' else none := ey'
      refine (spec_ok _).2 ⟨_, rfl, rfl, y + y', by simpa using ht, by push_cast; rw [add_mul, one_mul]; exact Small.add sy sy', ?_⟩
      simp only [tk, List.filter_append, List.filter_cons, decide_eq_true c, if_true, List.filter_nil, List.forall_mem_append,
        List.forall_mem_singleton, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Bool.and_eq_true, eb', fp, ← g1]
      cases fine
      · simp
      · simpa using g2
    · rename_i c
      have c : ¬ w.d.ρ.Deals φ w.i pl.val := fun k => c (by have := (hj _).1 k; rw [← h.party.1] at this; scalar_tac)
      refine (spec_ok _).2 ⟨_, rfl, rfl, y, hy, fun p => (sy p).trans ?_, ?_⟩
      · have := reach_pos w.d.ρ.piece
        push_cast; linarith
      · simp only [tk, List.filter_append, List.filter_cons, decide_eq_false c, List.filter_nil, Bool.false_eq_true, if_false,
          List.append_nil]
        exact ⟨g1, g2⟩
  · rintro it it' ⟨sd, acc, good⟩ e ⟨-, y, hy, sy, g⟩
    simp only [keygen.KeyGen.dealt_loop.body, e, bind_tc_ok]
    simp only [alloc.vec.Vec.len_val, hl, List.take_length] at g sy
    refine (spec_ok _).2 ⟨_, rfl, y, hy, fun p => (sy p).trans ?_, g⟩
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast few) (reach_pos _)).trans T.reach.2.2.2.le

/-- The mask of the pair with j. -/
def maskOf (φ : Fns) (w : Run) (salt : Bytes) (j : ℕ) : Bytes := φ.H "keygen-mask" [w.pair j, salt] (2 * 2816 + 10 * 1536)
theorem mask_spec {x : keygen.KeyGen} {w : Run} {n : ℕ} (h : Core φ x w n) (hn : 2 ≤ n) (salt : Array U8 64#usize)
    (rho : Array U8 32#usize) (f z : Slice Poly) (c : ℕ → ℤ) (hf : f.val.length = 11)
    (hc : ∀ p < 2816, (word f.val p : ℤ) = c p % 2 ^ w.d.ρ.grid) (hz : z.val.length = 6 ∧ AllRed z.val 6) :
    let sign (j : ℕ) : ℤ := if w.i < j then 1 else -1
    keygen.KeyGen.mask { x with salt := salt, rho := rho } f z ⦃ f' z' => f'.val.length = 11 ∧ (∀ p < 2816, (word f'.val p : ℤ) =
      (c p + (w.others.map fun j => sign j * num (maskOf φ w (bytes salt.val) j) (2 * p) 2).sum) % 2 ^ w.d.ρ.grid) ∧
      z'.val.length = 6 ∧ AllRed z'.val 6 ∧
      fqs 6 z'.val = fqs 6 z.val + (w.others.map fun j => sign j • tens 6 (maskOf φ w (bytes salt.val) j) 5632).sum ⦄ := by
  intro sign
  have big := usize_big
  have T := tame h.setup.row.listed
  have ⟨_, _, eN, _, _, eg⟩ := h.setup.row.sizes
  have hN := T.sizes.2.2.1
  have hg : x.s.row.grid.val ≤ 10 := by have := T.grid; omega
  have ⟨pl, pv⟩ := h.pairs hn
  unfold keygen.KeyGen.mask keygen.KeyGen.mask_loop
  step as ⟨b, hb⟩
  refine span_loop steps16 _ (fun k (st : Slice Poly × Slice Poly) => let l := (List.range' 1 (k - 1)).filter (· ≠ w.i)
    st.1.val.length = 11 ∧ (∀ p < 2816, (word st.1.val p : ℤ) =
      (c p + (l.map fun j => sign j * num (maskOf φ w (bytes salt.val) j) (2 * p) 2).sum) % 2 ^ w.d.ρ.grid) ∧
      st.2.val.length = 6 ∧ AllRed st.2.val 6 ∧
      fqs 6 st.2.val = fqs 6 z.val + (l.map fun j => sign j • tens 6 (maskOf φ w (bytes salt.val) j) 5632).sum) _ _ _ _
    ⟨hf, by simpa using hc, hz.1, hz.2, by simp⟩ ?_ ?_
  · rintro j it it' ⟨f1, z1⟩ h1 h2 e ⟨l1, v1, l2, r2, v2⟩
    have h1 : 1 ≤ j.val := by simpa using h1
    dsimp only at l1 v1 l2 r2 v2
    have tk : List.range' 1 (j.val + 1 - 1) = List.range' 1 (j.val - 1) ++ [j.val] := by
      rw [show j.val + 1 - 1 = j.val - 1 + 1 by omega, List.range'_concat]; congr 2; omega
    unfold keygen.KeyGen.mask_loop.body
    simp only [e, bind_tc_ok, Std.lift]
    show WP.spec (if (j != x.i) = true then _ else _) _
    split
    · rename_i k
      have k : j.val ≠ w.i := by rw [← h.party.1]; intro c; apply (bne_iff_ne.1 k); scalar_tac
      have w16 := wide16 j
      step as ⟨a, ha⟩
      refine spec_bind (vec_index x.pairs a (by omega)) fun key ek => ?_
      have ek : bytes key.val = w.pair j.val := by
        rw [ek, show a.val = j.val - 1 by omega]; exact pv _ (mem_others.2 ⟨mem_parties.2 ⟨h1, by omega⟩, k⟩)
      refine spec_bind SIZE_spec fun s1 e1 => ?_
      rw [K_val]
      step as ⟨s2, e2⟩
      step as ⟨s3, e3⟩
      step as ⟨s4, e4⟩
      step as ⟨s5, e5⟩
      have e5 : s5.val = 2 * 2816 + 10 * 1536 := by omega
      refine spec_bind (hX.keygenMask key salt s5 (by omega)) fun m em => ?_
      have em : bytes m.val = maskOf φ w (bytes salt.val) j.val := by rw [em, ek, e5]; rfl
      have lm : m.val.length = 20992 := by rw [← bytes_length, em, maskOf, H_length]
      refine spec_bind (mask_fraction_spec _ _ _ f1 hg (by simp [alloc.vec.Vec.deref, lm]) l1) fun f2 ⟨l3, v3⟩ => ?_
      refine spec_bind SIZE_spec fun t1 d1 => ?_
      step as ⟨t2, d2⟩
      refine spec_bind (vec_from m t2 (by omega)) fun tail et => ?_
      refine spec_bind (add_mask_spec (n := 6) tail _ z1 le_rfl (by rw [et, List.length_drop]; omega) l2 r2) fun z2 ⟨l4, r4, v4⟩ => ?_
      have sg : (if decide (x.i < j) = true then 1 else -1 : ℤ) = sign j.val := by
        simp only [sign, ← h.party.1, decide_eq_true_eq, UScalar.lt_equiv]
      refine (spec_ok _).2 (.inl ⟨_, rfl, l3, fun p hp => ?_, l4, r4, ?_⟩)
      · rw [v3 p hp, v1 p hp, sg, eg, tk]
        simp only [alloc.vec.Vec.deref, Slice.from_val, em, List.filter_append, List.filter_cons, decide_eq_true k, if_true, List.filter_nil,
          List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.emod_add_emod, add_assoc]
      · rw [v4, v2, sg, et, bytes_drop, em, show t2.val = 5632 by omega, tens_drop, tk]
        simp only [List.filter_append, List.filter_cons, decide_eq_true k, if_true, List.filter_nil,
          List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
    · rename_i k
      have k : ¬ j.val ≠ w.i := by rw [← h.party.1]; intro c; apply k; apply bne_iff_ne.2; intro d; exact c (by rw [d])
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      simp only [tk, List.filter_append, List.filter_cons, decide_eq_false k, List.filter_nil, Bool.false_eq_true, if_false, List.append_nil]
      exact ⟨l1, v1, l2, r2, v2⟩
  · rintro it it' ⟨f1, z1⟩ e g
    simp only [keygen.KeyGen.mask_loop.body, e, bind_tc_ok]
    have eo : w.others = (List.range' 1 (max (1#u16).val b.val - 1)).filter (· ≠ w.i) := by
      rw [Run.others, Row.parties, (List.nodup_range' (s := 1) (n := w.d.ρ.N)).erase_eq_filter,
        show max (1#u16).val b.val - 1 = w.d.ρ.N by simp; omega]
      exact List.filter_congr fun a _ => by by_cases c : a = w.i <;> simp [c]
    rw [eo]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
end Refine.RimeWider.Late
