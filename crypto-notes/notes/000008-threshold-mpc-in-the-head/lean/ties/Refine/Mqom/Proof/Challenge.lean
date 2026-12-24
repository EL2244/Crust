import Refine.Mqom.Proof.Hash
/-! challenge.rs -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

namespace Grinding

/-- The key and the first 96 bits of the block for ciphertext `i`. -/
def key (id : BitVec 256) (i : Nat) : K := ⟨BitVec.ofNat 2 (2 + i) ++ (xof 5 (toBits id) 448).extractLsb' (192 + 128 * i) 126⟩
def low (id : BitVec 256) (i : Nat) : BitVec 96 := (xof 5 (toBits id) 448).extractLsb' (96 * i) 96
def text (id : BitVec 256) (i : Nat) (nonce : BitVec 32) : K := cipher (key id i) ⟨nonce ++ low id i⟩
def Good (P : Params) (id : BitVec 256) (nonce : BitVec 32) : Prop :=
  (text id 0 nonce + text id 1 nonce).val.extractLsb' 0 (P.w - 1) = 0
def hidden (P : Params) (id : BitVec 256) (nonce : BitVec 32) : Indices P := .ofFn fun e =>
  (xof 6 (toBits id ++ toBits nonce ++ toBits (text id 0 nonce).val ++ toBits (text id 1 nonce).val)
    (16 * P.tau)).extractLsb' (16 * e) P.ell

attribute [local irreducible] xof cipher in
theorem derive_good {id n} (h : Good P id n) : ev (fns P D) (deriveChallenge id n) = some (hidden P id n) := by
  simp only [deriveChallenge, ev_bind]
  rw [ite_eq_left (by simp only [ev_enc, ev_hash]; exact h)]; simp only [ev_bind, ev_enc, ev_hash]; rfl
attribute [local irreducible] xof cipher in
theorem derive_bad {id n} (h : ¬Good P id n) : ev (fns P D) (deriveChallenge id n) = none := by
  simp only [deriveChallenge, ev_bind]
  rw [ite_eq_right (by simp only [ev_enc, ev_hash]; exact h)]; rfl

theorem search_skip {id} (left n : Nat) (h : ∀ l, left ≤ l → l < left + n → ¬Good P id (.ofNat 32 (2 ^ 32 - 1 - l))) :
    ev (fns P D) (search id (left + n)) = ev (fns P D) (search id left) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih fun l h1 h2 => h l h1 (by omega), ← Nat.add_assoc, search, ev_bind, derive_bad (h _ (by omega) (by omega))]
theorem sample_skip {id} {n : Nat} (hn : n ≤ 2 ^ 32) (h : ∀ j < n, ¬Good P id (.ofNat 32 j)) :
    ev (fns P D) (sampleChallenge id) = ev (fns P D) (search id (2 ^ 32 - n)) := by
  rw [← search_skip (2 ^ 32 - n) n fun l h1 h2 => h _ (by omega), Nat.sub_add_cancel hn, sampleChallenge]
theorem sample_good {id} {n : Nat} (hn : n < 2 ^ 32) (h : ∀ j < n, ¬Good P id (.ofNat 32 j)) (hg : Good P id (.ofNat 32 n)) :
    ev (fns P D) (sampleChallenge id) = (ev (fns P D) (deriveChallenge id (.ofNat 32 n))).map (.ofNat 32 n, ·) := by
  rw [sample_skip hn.le h, show 2 ^ 32 - n = 2 ^ 32 - 1 - n + 1 by omega, search, ev_bind,
    show 2 ^ 32 - 1 - (2 ^ 32 - 1 - n) = n by omega, derive_good hg]; rfl

/-- A part of the output of SHAKE128. -/
def part (x : Bits) (d start n : Nat) : BitVec n := (ofBits d (Standards.Fips202.SHAKE128 x d).toList).extractLsb' start n

theorem bits_part (x : Bits) {start n : Nat} (d : Nat) (h : 8 * (start + n) ≤ d) :
    bits (output x start n) = toBits (part x d (8 * start) (8 * n)) := by
  rw [bits_output x h, part, extract_ofBits _ (by omega), TfCore.toBits_ofBits (by simp [length_shake128]; omega)]

theorem toBits_append {m n : Nat} (x : BitVec m) (y : BitVec n) : toBits (x ++ y) = toBits y ++ toBits x := by
  simp only [toBits, Nat.add_comm m, List.range_add, List.map_append, List.map_map]
  congr 1 <;> refine List.map_congr_left fun i hi => ?_
  · simp [BitVec.getLsbD_append, List.mem_range.1 hi]
  · simp [BitVec.getLsbD_append]

theorem start_spec (d : U8) : hash.xof d ⦃ s => s.input = toBits d.bv ⦄ := by
  simp [hash.xof, tf_core.shake.Shake.new, tf_core.shake.Shake.absorb, Std.lift, bits]
theorem bytes_spec (N : Usize) (m : tf_core.shake.Xof 168#usize) (d : Nat) (h : 8 * (m.read + N.val) ≤ d) :
    m.bytes N ⦃ a m' => bits a.val = toBits (part m.input d (8 * m.read) (8 * N.val)) ∧ m' = ⟨m.input, m.read + N.val⟩ ⦄ := by
  simp [tf_core.shake.Xof.bytes, bits_part _ d h]

theorem block_spec (m : tf_core.shake.Xof 168#usize) (h : m.read + 12 ≤ 56) : challenge.block m ⦃ y m' =>
    y = ⟨0#32 ++ part m.input 448 (8 * m.read) 96⟩ ∧ m' = ⟨m.input, m.read + 12⟩ ⦄ := by
  unfold challenge.block
  step as ⟨s, back, hs, hl, hb⟩
  have e : bits (back (.from (output m.input m.read s.length) (by simp [length_output]))).val =
      toBits (0#32 ++ part m.input 448 (8 * m.read) 96) := by
    rw [hb, toBits_append, ← bits_part m.input (n := 12) 448 (by omega)]
    simp [List.setSlice!, length_output, hl, List.take_of_length_le]
    decide
  simp [tf_core.shake.Xof.fill, Std.lift, UScalar.eq_equiv_bv_eq, u128_from_le, e]
  exact hl

theorem top_bits (t y : BitVec 128) : y <<< 2 >>> 2 ||| t <<< 126 = t.setWidth 2 ++ y.extractLsb' 0 126 :=
  bv_ext fun i hi => by
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h : i < 126
    · simp [h, hi, show 2 + i < 128 by omega, show ¬2 + i < 2 by omega]
    · simp [h, hi, show ¬2 + i < 128 by omega, show i - 126 < 2 by omega]

theorem cipher_spec (m : tf_core.shake.Xof 168#usize) (top : U128) (h : m.read + 16 ≤ 56) : challenge.cipher m top ⦃ a m' =>
    a = ⟨⟨top.bv.setWidth 2 ++ part m.input 448 (8 * m.read) 126⟩⟩ ∧ m' = ⟨m.input, m.read + 16⟩ ⦄ := by
  unfold challenge.cipher
  step with bytes_spec (d := 448) as ⟨a, m', ha, hm⟩
  simp only [tf_core.aes.Aes128.new, Std.lift, bind_tc_ok]
  step*
  simp [*, top_bits, u128_from_le]
  refine congrArg _ (bv_ext fun i hi => ?_)
  simp only [BitVec.getLsbD_extractLsb', getLsbD_ofBits, toBits_getD, part]
  simp [hi, show i < 128 by omega]

def Of (g : challenge.Grinding) (id : BitVec 256) : Prop :=
  g.ciphers.val = tab 2 (fun i => ⟨key id i⟩) ∧ g.blocks.val = tab 2 fun i => ⟨0#32 ++ low id i⟩

theorem new_spec (id : Digest) : challenge.Grinding.new id ⦃ g => Of g (dig id) ⦄ := by
  unfold challenge.Grinding.new
  step with start_spec
  simp only [tf_core.shake.Shake.absorb, tf_core.shake.Shake.finish, Std.lift, bind_tc_ok]
  step with block_spec; step with block_spec; step with cipher_spec; step with cipher_spec
  simp [*, Of, key, low, xof, part, toBits_dig, tab, List.range_succ]

attribute [local irreducible] key low aes text Good

theorem nonce_bits (x : BitVec 96) (n : BitVec 32) : 0#32 ++ x ||| n.setWidth 128 <<< 96 = n ++ x :=
  bv_ext fun i hi => by
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
    by_cases h : i < 96 <;> simp [h, hi]
    omega

theorem texts_spec {g id} (hg : Of g id) (N i : Usize) (first : U32) (hi : i.val < 2) (h : first.val + N.val ≤ 2 ^ 32) :
    challenge.Grinding.ciphertexts N g i first ⦃ r => r.val = tab N.val fun k => text id i.val (.ofNat 32 (first.val + k)) ⦄ := by
  obtain ⟨hc, hb⟩ := hg
  have turns (a : Std.Array K N) : challenge.Grinding.ciphertexts_loop ⟨0#usize, N⟩ g i first a ⦃ g' r => g' = g ∧
      ∀ k < N.val, r.val[k]! = ⟨BitVec.ofNat 32 (first.val + k) ++ low id i.val⟩ ⦄ := by
    refine index_loop _ (fun n (r : Std.Array K N) => ∀ k < n, r.val[k]! = ⟨BitVec.ofNat 32 (first.val + k) ++ low id i.val⟩)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' r hk e hr
      simp only [challenge.Grinding.ciphertexts_loop.body, e]
      step as ⟨x, hx⟩; step with UScalar.cast_inBounds_spec as ⟨k', hk'⟩; step as ⟨n, hn⟩
      simp only [Std.lift, bind_tc_ok]
      step*
      have hn : n.bv = .ofNat 32 (first.val + k.val) := by rw [← U32.BitVec_ofNat_val, hn, hk']
      refine ⟨_, rfl, fun j hj => ?_⟩
      rcases (by omega : j < k.val ∨ j = k.val) with c | rfl
      · rw [← hr j c, a_post]; simp_lists
      · simp [*, tab, nonce_bits]
    · intro it it' r e hr
      simpa [challenge.Grinding.ciphertexts_loop.body, e] using hr
  unfold challenge.Grinding.ciphertexts
  step; step with turns as ⟨g', r, hg, hr⟩; subst hg; step as ⟨a, ha⟩
  simp only [tf_core.aes.Aes128.encrypt, spec_ok, Array.from_val]
  refine List.ext_getElem (by simp [tab]) fun k h1 h2 => ?_
  have hk : k < N.val := by simpa using h1
  have := hr k hk
  rw [getElem!_pos r.val k (by simpa using hk)] at this
  simp [this, ha, hc, tab, text, cipher]

theorem valid_spec (h : Set P p) (c c' : K) :
    challenge.valid p c c' ⦃ b => b = true ↔ (c + c').val.extractLsb' 0 (P.w - 1) = 0 ⦄ := by
  have hw : 8 ≤ P.w ∧ P.w ≤ 9 := by cases h <;> decide
  have := h.grinding
  unfold challenge.valid
  step; step as ⟨x, hx⟩; step as ⟨n, hn⟩; step as ⟨y, hy⟩
  have hy : y.val = 2 ^ (P.w - 1) := by rcases (by omega : n.val = 7 ∨ n.val = 8) with e | e <;> scalar_tac
  have := Nat.two_pow_pos (P.w - 1)
  step*
  rw [decide_eq_true_iff, UScalar.eq_equiv, i4_post, UScalar.val_and, i3_post, hy, Nat.and_two_pow_sub_one_eq_mod,
    ← BitVec.toNat_inj, ← g_post, ← hx]
  simp

theorem least_spec (h : Set P p) {g id} (hg : Of g id) (first : U32) (hf : first.val + 8 ≤ 2 ^ 32) :
    g.least p first ⦃ k => k.val ≤ 8 ∧ (∀ j < k.val, ¬Good P id (.ofNat 32 (first.val + j))) ∧
      (k.val < 8 → Good P id (.ofNat 32 (first.val + k.val))) ⦄ := by
  unfold challenge.Grinding.least challenge.Grinding.least_loop
  step with texts_spec hg as ⟨c, hc⟩; step with texts_spec hg as ⟨c', hc'⟩
  refine loop.spec_decr_nat (fun k => 8 - k.val)
    (fun k => k.val ≤ 8 ∧ ∀ j < k.val, ¬Good P id (.ofNat 32 (first.val + j))) _ _ _ ?_ (by simp)
  rintro k ⟨h1, h2⟩
  unfold challenge.Grinding.least_loop.body
  split
  · step as ⟨x, hx⟩; step as ⟨y, hy⟩; step with valid_spec h as ⟨b, hb⟩
    replace hb : b = true ↔ Good P id (.ofNat 32 (first.val + k.val)) := by simp [hb, hx, hy, hc, hc', tab, Good]
    split
    · simp_all
    · step as ⟨k', hk⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rcases (by omega : j < k.val ∨ j = k.val) with e | rfl
      exacts [h2 j e, by simp_all]
  · exact (spec_ok _).2 ⟨h1, h2, by scalar_tac⟩

theorem hidden_spec (h : Set P p) (x : Bits) : challenge.Grinding.challenge_loop ⟨0#usize, p.tau⟩ p.tau p.depth p.field
    p.grinding ⟨x, 0⟩ (alloc.vec.Vec.with_capacity Usize p.tau) ⦃ v =>
    v.val.map (·.val) = tab P.tau fun e => (part x (16 * P.tau) (16 * e) P.ell).toNat ⦄ := by
  have := h.tau; have := h.sizes
  refine index_loop _ (fun k (s : tf_core.shake.Xof 168#usize × alloc.vec.Vec Usize) => s.1 = ⟨x, 2 * k⟩ ∧
    s.2.val.map (·.val) = tab k fun e => (part x (16 * P.tau) (16 * e) P.ell).toNat) _ _ _ _ (by simp)
    (by simp [tab, alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro k it it' ⟨_, v⟩ hk e ⟨rfl, hv⟩
    have hl : v.val.length = k.val := by simpa [tab] using congrArg List.length hv
    have := Nat.two_pow_pos P.ell
    simp only [challenge.Grinding.challenge_loop.body, e]
    step with bytes_spec (d := 16 * P.tau) as ⟨a, m, ha, hm⟩
    simp only [Std.lift, bind_tc_ok]
    step with leaves_spec h as ⟨n, hn⟩; step as ⟨i, hi⟩; step as ⟨v', hv'⟩
    have hi : i.val = (part x (16 * P.tau) (16 * k.val) P.ell).toNat := by
      have : (core.num.U16.from_le_bytes a).bv = part x (16 * P.tau) (16 * k.val) 16 := by
        rw [u16_from_le, ha, ← Nat.mul_assoc]; exact Faest.ofBits_toBits _
      rw [hi, hn, core.convert.num.FromUsizeU16.from_val_eq, ← U16.bv_toNat, this]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    exact ⟨_, rfl, hm, by simpa [hv', hi, tab, List.range_succ] using hv⟩
  · rintro it it' ⟨_, v⟩ e ⟨-, hv⟩
    simpa [challenge.Grinding.challenge_loop.body, e, *] using hv

theorem challenge_spec (h : Set P p) (id : Digest) {g} (hg : Of g (dig id)) (nonce : U32) : g.challenge p id nonce ⦃ c =>
    ChallengeOf id c ((ev (fns P D) (deriveChallenge (dig id) nonce.bv)).map (nonce.bv, ·)) ⦄ := by
  unfold challenge.Grinding.challenge
  step with texts_spec hg as ⟨c, hc⟩; step as ⟨x, hx⟩; step with texts_spec hg as ⟨c', hc'⟩; step as ⟨y, hy⟩
  replace hx : x = text (dig id) 0 nonce.bv := by simp [hx, hc, tab]
  replace hy : y = text (dig id) 1 nonce.bv := by simp [hy, hc', tab]
  step with valid_spec h as ⟨b, hb⟩
  rw [hx, hy, ← Good] at hb
  split
  · rw [derive_good (hb.1 ‹_›)]
    step with start_spec as ⟨s, hs⟩
    simp only [tf_core.shake.Shake.absorb, tf_core.shake.Shake.finish, Std.lift, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨a', ha'⟩; step with hidden_spec h as ⟨v, hv⟩
    simp [ChallengeOf, hidden, xof, hv, hs, ha, ha', hx, hy, u32_to_le, toBits_dig, tab, part, Vector.toList_ofFn]
    exact List.ext_getElem (by simp) fun e _ _ => by simp
  · rw [derive_bad fun e => ‹¬_› (hb.2 e)]; simp [ChallengeOf]

theorem find_loop_spec (h : Set P p) {g id} (hg : Of g id) (k : Usize) (h1 : k.val ≤ 8)
    (h2 : ∀ j < k.val, ¬Good P id (.ofNat 32 j)) (h3 : k.val < 8 → Good P id (.ofNat 32 k.val)) :
    challenge.Challenge.find_loop p g 0#u32 k ⦃ first k => first.val + 8 ≤ 2 ^ 32 ∧ k.val ≤ 8 ∧
      (∀ j < first.val + k.val, ¬Good P id (.ofNat 32 j)) ∧ (k.val < 8 → Good P id (.ofNat 32 (first.val + k.val))) ∧
      (k.val = 8 → first.val + 8 = 2 ^ 32) ⦄ := by
  refine loop.spec_decr_nat (fun (s : U32 × Usize) => 2 ^ 32 - s.1.val)
    (fun s => s.1.val % 8 = 0 ∧ s.2.val ≤ 8 ∧ (∀ j < s.1.val + s.2.val, ¬Good P id (.ofNat 32 j)) ∧
      (s.2.val < 8 → Good P id (.ofNat 32 (s.1.val + s.2.val)))) _ _ _ ?_ 
    ⟨rfl, h1, by simpa using h2, by simpa using h3⟩
  rintro ⟨first, k⟩ ⟨h0, h1, h2, h3⟩
  dsimp only at *
  have : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
  unfold challenge.Challenge.find_loop.body
  split
  · step; split
    · step as ⟨n, hn⟩; step with least_spec h hg as ⟨k', h4, h5, h6⟩
      refine ⟨by omega, h4, fun j hj => ?_, h6, by scalar_tac⟩
      by_cases c : j < n.val
      · exact h2 j (by scalar_tac)
      · simpa [show n.val + (j - n.val) = j by omega] using h5 (j - n.val) (by omega)
    · exact (spec_ok _).2 ⟨by scalar_tac, h1, h2, h3, by scalar_tac⟩
  · exact (spec_ok _).2 ⟨by scalar_tac, h1, h2, h3, by scalar_tac⟩

end Grinding
open Grinding

theorem derive_spec (h : Set P p) (id : Digest) (nonce : U32) : challenge.Challenge.derive p id nonce ⦃ c =>
    ChallengeOf id c ((ev (fns P D) (deriveChallenge (dig id) nonce.bv)).map (nonce.bv, ·)) ⦄ := by
  unfold challenge.Challenge.derive
  step with Grinding.new_spec; step with challenge_spec (D := D) h; assumption

attribute [local irreducible] sampleChallenge Good in
theorem find_spec (h : Set P p) (id : Digest) : challenge.Challenge.find p id ⦃ c =>
    ChallengeOf id c (ev (fns P D) (sampleChallenge (dig id))) ⦄ := by
  unfold challenge.Challenge.find
  step with Grinding.new_spec as ⟨g, hg⟩; step with least_spec h hg as ⟨k, h1, h2, h3⟩
  step with find_loop_spec h hg as ⟨first, k, h1, h2, h3, h4, h5⟩
  split
  · rw [sample_skip le_rfl fun j hj => h3 j (by scalar_tac), Nat.sub_self]; simp [search, ChallengeOf]
  · step with UScalar.cast_inBounds_spec as ⟨k', hk'⟩; step as ⟨n, hn⟩
    rw [sample_good (by scalar_tac) h3 (h4 (by scalar_tac)), ← hk', ← hn, U32.BitVec_ofNat_val]
    exact challenge_spec h id hg n

end Refine.Mqom
