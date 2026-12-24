import Refine.SeedEngine.Proof.Lanes.Round
import Refine.SeedEngine.Proof.Lanes.Sponge
/-! # Keccak side by side -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open Refine.Mldsa.Sponge
open Fips204.Keccak (bytepad encodeString leftEncode keccakF_eq_keccakP)

theorem words_val : lanes.WORDS.val = 17 := by unfold lanes.WORDS; rfl
theorem lanes_val : lanes.LANES.val = 4 := by unfold lanes.LANES; rfl
theorem prefix_fill (b : Array U8 136#usize) : lanes.prefix_loop ⟨0#usize, lanes.WORDS⟩ b (Array.repeat 25#usize 0#u64) ⦃ r =>
    st r = xorBlock (Vector.replicate 25 0) (bytes b.val) ⦄ := by
  unfold lanes.prefix_loop
  have hw := words_val
  refine spec_mono (fill_loop _ (fun j (v : U64) => v.bv = BitVec.ofNat 64 (number (((bytes b.val).drop (8 * j)).take 8))) _ _ _
    (by simp) (by simp [hw]) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    simp only [lanes.prefix_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    step with word_bv s i (by simp [hs]; omega) as ⟨v, hv⟩
    step as ⟨a, ha⟩
    exact ⟨v, by simpa [hs] using hv, by rw [ha]⟩
  · intro it it' x e
    simp [lanes.prefix_loop.body, e]
  · rintro r ⟨h1, h2⟩
    refine lane_ext fun l hl => ?_
    rw [lane_st _ _ hl, lane_xorBlock _ _ 17 (by simp) _ hl]
    split_ifs with c
    · rw [h1 l (by simp) (by omega)]; simp [Fips204.Keccak.lane, hl]
    · rw [h2 l (.inr (by omega)), ← lane_st _ _ hl, st_zero]
theorem leftEncode_small (n : ℕ) (h : n < 32) : leftEncode (8 * n) = [1, Fin.ofNat 256 (8 * n)] := by
  revert n; decide +kernel
theorem head_eq (N S : Bytes) (hN : N.length < 32) (hS : S.length < 32) : cshakeHead N S =
    [1, 136, 1, Fin.ofNat 256 (8 * N.length)] ++ N ++ [1, Fin.ofNat 256 (8 * S.length)] ++ S ++ List.replicate (130 - N.length - S.length) 0 := by
  simp only [cshakeHead, bytepad, encodeString, leftEncode_small _ hN, leftEncode_small _ hS,
    show leftEncode 136 = [1, 136] by rewrite [Fips204.Keccak.leftEncode_fun]; decide +kernel, List.length_append, List.length_cons, List.length_nil]
  rw [show (136 - (0 + 1 + 1 + (0 + 1 + 1 + N.length + (0 + 1 + 1 + S.length))) % 136) % 136 = 130 - N.length - S.length by omega]
  simp
/-- A write after x, over zeros. -/
theorem setSlice_zeros {α : Type} (x w : List α) (z : α) (i n : ℕ) (hi : x.length = i) (h : w.length ≤ n) :
    (x ++ List.replicate n z).setSlice! i w = x ++ w ++ List.replicate (n - w.length) z := by
  rw [← setSlice_mid x (List.replicate w.length z) _ w i hi (by simp), List.append_assoc, List.replicate_append_replicate]
  congr 3; omega
@[step] theorem prefix_spec (a b : Slice U8) (ha : a.val.length < 32) (hb : b.val.length < 32) :
    lanes.prefix a b ⦃ r => st r = absorb 136 (cshakeHead (bytes a.val) (bytes b.val)) ⦄ := by
  unfold lanes.prefix
  simp only [core.str.Str.len, core.str.Str.as_bytes, bind_tc_ok]
  step*
  · simp only [Slice.length] at *; scalar_tac
  · simp only [Slice.length] at *; scalar_tac
  step with prefix_fill as ⟨c, hc⟩
  step as ⟨r, hr⟩
  have e : bytes (index_mut_back3 s11).val = cshakeHead (bytes a.val) (bytes b.val) := by
    have e2 : byte i2 = Fin.ofNat 256 (8 * a.val.length) := Fin.ext (by simp; scalar_tac)
    have e8 : byte i8 = Fin.ofNat 256 (8 * b.val.length) := Fin.ext (by simp; scalar_tac)
    rw [s9_post2, s6_post2, s3_post2, s_post2, s11_post, s8_post, s7_post, s5_post, s2_post, s1_post, head_eq _ _ (by simpa) (by simpa),
      Array.repeat_val, ← List.nil_append (List.replicate _ _), setSlice_zeros [] _ _ 0 _ rfl (by simp),
      setSlice_zeros _ _ _ _ _ (by simp) (by simp; omega), setSlice_zeros _ _ _ _ _ (by simp; scalar_tac) (by simp; omega),
      setSlice_zeros _ _ _ _ _ (by simp; scalar_tac) (by simp; omega)]
    simp [bytes, byte]
    exact ⟨e2, e8, by omega⟩
  rw [hr, hc, e, ← List.nil_append (cshakeHead _ _), absorb_block _ _ rfl (by rw [← e]; simp), ← keccakF_eq_keccakP]
  rfl
theorem repeat_get {α : Type} [Inhabited α] (n : Usize) (x : α) (i : ℕ) (h : i < n.val) : (Array.repeat n x).val[i]! = x := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa), List.getElem_replicate]
theorem set_get {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (j : Usize) (x : α) (i : ℕ) (h : j.val < n.val) :
    (a.set j x).val[i]! = if i = j.val then x else a.val[i]! := by
  have := a.property
  rw [Array.set_val_eq]
  split_ifs with c
  · subst c; rw [getElem!_pos _ _ (by simpa)]; simp
  · simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
theorem side_ext {s : lanes.States} {l : ℕ} {A : State} (h : ∀ w < 25, ((s.words.val[w]!).val[l]!).bv = Fips204.Keccak.lane A w) :
    side s l = A := lane_ext fun w hw => by rw [lane_side _ _ _ hw, h w hw]
@[step] theorem states_new_spec : lanes.States.new ⦃ r => ∀ l < 4, side r l = Vector.replicate 25 0 ⦄ := by
  unfold lanes.States.new
  refine (spec_ok _).2 fun l hl => side_ext fun w hw => ?_
  rw [repeat_get _ _ _ (by simpa), repeat_get _ _ _ (by simpa)]
  simp [Fips204.Keccak.lane, hw]
@[step] theorem states_start_spec (s : lanes.States) (a : Array U64 25#usize) :
    lanes.States.start s a ⦃ r => ∀ l < 4, side r l = st a ⦄ := by
  unfold lanes.States.start lanes.States.start_loop
  refine index_loop _ (fun k (x : lanes.States) => ∀ w < k, ∀ l < 4, (x.words.val[w]!).val[l]! = a.val[w]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    simp only [lanes.States.start_loop.body, e, bind_tc_ok]
    have hi' : i.val < 25 := by simpa using hi
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, fun w hw l hl => ?_⟩
    by_cases c : w = i.val
    · rw [hy, set_get _ _ _ _ hi, if_pos c, repeat_get _ _ _ (by simpa), hv, c, getElem!_pos]
    · rw [hy, set_get _ _ _ _ hi, if_neg c, h w (by omega) l hl]
  · intro it it' x e h
    simp only [lanes.States.start_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => side_ext fun w hw => by rw [h w hw l hl, lane_st _ _ hw]⟩
@[step] theorem states_absorb_spec (s : lanes.States) (i : Usize) (b : Array U8 136#usize) (h : i.val < 4) :
    lanes.States.absorb s i b ⦃ r => ∀ l < 4, side r l = if l = i.val then xorBlock (side s l) (bytes b.val) else side s l ⦄ := by
  unfold lanes.States.absorb lanes.States.absorb_loop
  have hw := words_val
  refine index_loop _ (fun k (x : lanes.States) => ∀ w < 25, ∀ l < 4, ((x.words.val[w]!).val[l]!).bv = ((s.words.val[w]!).val[l]!).bv ^^^
    if l = i.val ∧ w < k then BitVec.ofNat 64 (number (((bytes b.val).drop (8 * w)).take 8)) else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' x hj e h
    simp only [lanes.States.absorb_loop.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    step with word_bv t j (by simp [ht]; omega) as ⟨v, hv⟩
    step*
    refine ⟨_, rfl, fun w hw l hl => ?_⟩
    have hj' : j.val < 25 := by omega
    rw [← getElem!_pos x.words.val j.val (by simpa)] at a_post a1_post
    rw [← getElem!_pos a.val i.val (by simpa)] at i2_post
    simp only [index_mut_back_post, set_get _ _ _ _ (show j.val < (25#usize).val from hj')]
    by_cases c : w = j.val
    · subst c
      rw [if_pos rfl, a2_post, set_get _ _ _ _ (show i.val < (4#usize).val from ‹_›), a1_post]
      by_cases d : l = i.val
      · subst d
        rw [if_pos rfl, if_pos ⟨rfl, by omega⟩]
        refine i3_post1.trans ?_
        have k := h _ hw _ hl
        rw [if_neg (by omega)] at k
        rw [i2_post, a_post]
        exact congrArg₂ _ (k.trans BitVec.xor_zero) (hv.trans (by simp [ht]))
      · rw [if_neg d, h _ hw _ hl, if_neg (fun k => d k.1), if_neg (fun k => d k.1)]
    · rw [if_neg c, h _ hw _ hl]
      exact congrArg _ (if_congr (and_congr_right fun _ => by omega) rfl rfl)
  · intro it it' x e h
    simp only [lanes.States.absorb_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun l hl => side_ext fun w hw => ?_⟩
    rw [h w hw l hl]
    split_ifs with c d d
    · rw [lane_xorBlock _ _ 17 (by simp) _ hw, if_pos (by omega), lane_side _ _ _ hw]
    · exact absurd c.1 d
    · rw [lane_xorBlock _ _ 17 (by simp) _ hw, if_neg (by omega), lane_side _ _ _ hw]; simp
    · rw [lane_side _ _ _ hw]; simp
theorem lanes_holds : Lanes :=
  ⟨prefix_spec, states_new_spec, fun s => ⟨states_start_spec s, states_absorb_spec s, permute_spec s⟩⟩

end Refine.SeedEngine.Proof
