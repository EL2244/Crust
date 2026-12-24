import Refine.Ogive.Proof.Recover.Describe
import Refine.Ogive.Proof.Recover.Group
import Refine.Ogive.Proof.Keygen.Base
import Refine.Ogive.Proof.Nonce.Piece
import Refine.Mldsa.Proof.Verify
/-! # record.rs -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}
open Keygen
open AllLive.Tie (word fqs)

theorem key_name_spec (hX : Computes φ) (did view) (pub : Slice U8) :
    record.key_name did view pub ⦃ r => bytes r.val = keyName φ (bytes did.val) (bytes view.val) (bytes pub.val) ⦄ := by
  unfold record.key_name
  simp only [lift, bind_tc_ok]
  refine spec_bind (hk_lit hX "group") fun f h0 => spec_bind (put hX h0 (arr_bytes rfl)) fun f h1 => spec_bind (put hX h1 (arr_bytes rfl)) fun f h2 =>
    spec_bind (hk_lit hX "public") fun f g0 => spec_bind (part_spec hX g0 _) fun f g1 => spec_bind (public_spec hX g1 _) fun a ha =>
    spec_bind (put hX h2 (arr_bytes ha)) fun f h3 => spec_mono (public_spec hX h3 _) fun r e => e
theorem certified_spec (hX : Computes φ) (gid) (i : U16) (boxed : Slice U8) :
    record.certified gid i boxed ⦃ r => bytes r.val = certified φ (bytes gid.val) i.val (bytes boxed.val) ⦄ := by
  unfold record.certified
  simp only [lift, bind_tc_ok]
  exact spec_bind (hk_lit hX "certify") fun f h0 => spec_bind (put hX h0 (arr_bytes rfl)) fun f h1 => spec_bind (word_spec hX h1 _) fun f h2 =>
    spec_bind (part_spec hX h2 _) fun f h3 => spec_mono (public_spec hX h3 _) fun r e => e
theorem boxed_keys_spec {x τ} (h : IsTerms x τ) : record.boxed_keys x ⦃ r => r.val = τ.boxedKeys ⦄ := by
  unfold record.boxed_keys Terms.boxedKeys
  rw [seeded_eq h, bind_tc_ok]
  by_cases c : τ.form = .three
  · rw [if_pos (by simpa using c), if_pos c]; exact (spec_ok _).2 rfl
  · rw [if_neg (by simpa using c), if_neg c]; exact (spec_ok _).2 (by rw [← h.N]; simp)
omit X in
theorem Terms.Fit.blocks_le {τ : Terms} (h : τ.Fit) : τ.blocks.length ≤ 5 := by
  have := h.N; have := h.blocks_length
  split at this <;> simp_all
omit X in
theorem Terms.Fit.secretLen_le {τ : Terms} (h : τ.Fit) (i : ℕ) : τ.secretLen i ≤ 1024 := by
  have := h.N; have := h.blocks_le
  have : (τ.held i).length ≤ τ.blocks.length := List.length_filter_le _ _
  unfold Terms.secretLen Terms.boxedKeys; split <;> omega
theorem held_spec {x τ} (h : IsTerms x τ) (i : U16) : sets.without x.blocks.deref i ⦃ r => nats r.val = τ.held i.val ⦄ :=
  spec_mono (without_spec _ i) fun r hr => by rw [hr, deref_val, h.blocks]; rfl
theorem secret_len_spec {x τ} (h : IsTerms x τ) (i : U16) :
    record.secret_len x i ⦃ r => r.val = τ.secretLen i.val ∧ r.val ≤ 1024 ⦄ := by
  have := usize_big
  have b := h.fit.secretLen_le i.val
  unfold record.secret_len
  refine spec_bind (boxed_keys_spec h) fun k hk => spec_bind (held_spec h i) fun v hv => ?_
  have l : v.val.length = (τ.held i.val).length := by rw [← hv, nats_length]
  unfold Terms.secretLen at b ⊢
  step as ⟨s, hs⟩
  have hs : s.val = τ.boxedKeys + (τ.held i.val).length := by rw [hs, hk, ← l]; simp
  step as ⟨r, hr⟩
  omega

/-! ## Sums over the parties -/
omit X in
theorem before_succ {j : ℕ} (f : ℕ → ℕ) (h : 1 ≤ j) : before (j + 1) f = before j f + f j := by
  unfold before
  rw [show j + 1 - 1 = j - 1 + 1 by omega, List.range'_concat, List.map_append, List.sum_append, show 1 + 1 * (j - 1) = j by omega]; simp
omit X in
theorem before_mono (f : ℕ → ℕ) {j k : ℕ} (h1 : 1 ≤ j) (h : j ≤ k) : before j f ≤ before k f := by
  induction h with
  | refl => rfl
  | step h ih => rw [before_succ f (h1.trans h)]; omega
omit X in
theorem before_le (f : ℕ → ℕ) {m : ℕ} (hf : ∀ j, f j ≤ m) (j : ℕ) : before j f ≤ m * j := by
  induction j with
  | zero => simp [before]
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp [before]
    · rw [before_succ f h, Nat.mul_succ]; have := hf j; omega
omit X in
theorem before_all (τ : Terms) (f : ℕ → ℕ) : before (τ.N + 1) f = (τ.parties.map f).sum := rfl
omit X in
theorem Terms.Fit.certLen_le {τ : Terms} (h : τ.Fit) (j : ℕ) : τ.certLen j ≤ 5715 := by
  have := h.secretLen_le j; unfold Terms.certLen; omega
theorem last_spec {x τ} (h : IsTerms x τ) : (x.n + 1#u16 : Result U16) ⦃ i => i.val = τ.N + 1 ⦄ := by
  have := h.fit.N; have := h.N
  step; omega
theorem certified_len_spec {x τ} (h : IsTerms x τ) : record.certified_len x ⦃ r => r.val = (τ.parties.map τ.certLen).sum ⦄ := by
  have := usize_big; have := h.fit.N
  have s := signature_val
  unfold record.certified_len record.certified_len_loop
  refine spec_bind (last_spec h) fun n hn => span_loop steps16 _ (fun k (l : Usize) => l.val = before k τ.certLen) _ _ _ _ rfl ?_ ?_
  · intro j it it' l h1 h2 e hl
    have := before_le _ h.fit.certLen_le j.val
    have h1 : 1 ≤ j.val := h1
    simp only [record.certified_len_loop.body, e, bind_tc_ok]
    refine spec_bind (secret_len_spec h j) fun a ⟨ha, la⟩ => ?_
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    exact .inl ⟨_, rfl, by rw [before_succ _ h1, Terms.certLen]; omega⟩
  · intro it it' l e hl
    simp only [record.certified_len_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [hn, max_eq_right (by simp), before_all] at hl
theorem public_len_spec {x τ} (h : IsTerms x τ) : record.public_len x ⦃ r => r.val = τ.publicLen ⦄ := by
  have := usize_big; have := h.fit.N; have := h.fit.blocks_le
  have l : x.blocks.val.length = τ.blocks.length := by rw [← h.blocks, nats_length]
  unfold record.public_len record.public_len_loop
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  have hc : c.val = 96 + 4416 * τ.blocks.length := by rw [hc, hb, ha, ← l]; simp
  refine spec_bind (last_spec h) fun n hn => span_loop steps16 _ (fun k (l : Usize) => l.val = c.val + before k τ.idsLen) _ _ _ _ rfl ?_ ?_
  · intro j it it' l h1 h2 e hl
    have := before_le _ h.fit.idsLen_le j.val
    have := h.fit.idsLen_le j.val
    have h1 : 1 ≤ j.val := h1
    simp only [record.public_len_loop.body, e, bind_tc_ok]
    refine spec_bind (ids_len_spec h j (by omega)) fun a ha => ?_
    step as ⟨d, hd⟩
    exact .inl ⟨_, rfl, by rw [before_succ _ h1]; omega⟩
  · intro it it' l e hl
    simp only [record.public_len_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [hn, max_eq_right (by simp), before_all, hc] at hl
theorem read_ids_spec {x τ} (h : IsTerms x τ) (pub : Slice U8) (hp : pub.val.length = τ.publicLen) :
    record.read_ids x pub ⦃ r => Sames r (τ.parties.map fun j => part (bytes pub.val) (96 + before j τ.idsLen) (τ.idsLen j)) ⦄ := by
  have := usize_big; have := h.fit.N
  unfold record.read_ids record.read_ids_loop
  refine spec_bind (last_spec h) fun n hn => span_loop steps16 _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8) × Usize) =>
    owned z.1.val = (List.range' 1 (k - 1)).map (fun j => part (bytes pub.val) (96 + before j τ.idsLen) (τ.idsLen j)) ∧
      z.2.val = 96 + before k τ.idsLen) _ _ _ _ ⟨rfl, rfl⟩ ?_ ?_
  · rintro j it it' ⟨v, a⟩ h1 h2 e ⟨hv, ha⟩
    dsimp only at hv ha
    have h1 : 1 ≤ j.val := h1
    have m := before_mono τ.idsLen (j := j.val + 1) (k := τ.N + 1) (by omega) (by omega)
    rw [before_succ _ h1, before_all] at m
    have := pub.property
    have lv : v.val.length = j.val - 1 := by simpa using congrArg List.length hv
    unfold Terms.publicLen at hp
    simp only [record.read_ids_loop.body, e, bind_tc_ok]
    refine spec_bind (ids_len_spec h j (by omega)) fun b hb => ?_
    step as ⟨c, hc⟩
    refine spec_bind (slice_range rfl a c (n := τ.idsLen j.val) (by omega) (by rw [bytes_length]; omega)) fun s hs =>
      spec_bind (vec_bytes hs) fun w hw => ?_
    step as ⟨v', hv'⟩
    exact .inl ⟨_, rfl, by rw [hv', owned_push, hv, map_succ _ h1, hw, ha], by rw [before_succ _ h1]; dsimp only; omega⟩
  · rintro it it' ⟨v, a⟩ e ⟨hv, -⟩
    simp only [record.read_ids_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [hn, max_eq_right (by simp)] at hv
omit X in
theorem red_word {v : List Poly} (hl : v.length = 6) : AllRed v 6 ↔ ∀ p < 1536, word v p < q := by
  refine ⟨fun h p hp => h.2 _ (by omega) _ (Nat.mod_lt _ (by norm_num)), fun h => ⟨hl.ge, fun i hi j hj => ?_⟩⟩
  have := h (256 * i + j) (by omega)
  rwa [word, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at this
theorem read_images_spec (n : Usize) (pub : Slice U8) (hn : n.val ≤ 5) (hp : 4416 * n.val ≤ pub.val.length) :
    record.read_images n pub ⦃ v fine =>
      let listed (a : ℕ) := unpackQ (part (bytes pub.val) ((bytes pub.val).length - 4416 * n.val + 4416 * a) 4416)
      (fine = true ↔ ∀ a < n.val, ∀ p < 1536, listed a p < q) ∧
      (fine = true → List.Forall₂ (fun v w => IsImage v.val w) v.val (upTo n.val fun a p => (listed a p.val : ℕ))) ⦄ := by
  have := usize_big; have := pub.property
  have k2 := consts.1
  unfold record.read_images record.read_images_loop
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  step as ⟨first, hf⟩
  have hf : first.val = (bytes pub.val).length - 4416 * n.val := by rw [hf, hm, hi, bytes_length]; simp
  rw [← hf]
  rw [bytes_length] at hf
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec Poly) × Bool) => z.1.val.length = k ∧
    (z.2 = true ↔ ∀ a < k, ∀ p < 1536, unpackQ (part (bytes pub.val) (first.val + 4416 * a) 4416) p < q) ∧
    (z.2 = true → List.Forall₂ (fun v w => IsImage v.val w) z.1.val
      (upTo k fun a p => (unpackQ (part (bytes pub.val) (first.val + 4416 * a) 4416) p.val : ℕ)))) _ _ _ _ (by simp)
    ⟨rfl, ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩, fun _ => .nil⟩ ?_ ?_
  · rintro a it it' ⟨v, ok1⟩ ha e ⟨lv, h1, h2⟩
    dsimp only at lv h1 h2
    simp only [record.read_images_loop.body, e, bind_tc_ok]
    step as ⟨c0, e0⟩
    step as ⟨c1, e1⟩
    step as ⟨c2, e2⟩
    step as ⟨c3, e3⟩
    step as ⟨c4, e4⟩
    step as ⟨c5, e5⟩
    step as ⟨c6, e6⟩
    rw [e0] at e1
    rw [e4, e3] at e5
    refine spec_bind (slice_range rfl c2 c6 (n := 4416) (by omega) (by rw [bytes_length]; omega)) fun s hs =>
      spec_bind (unpacked_spec s) fun w ⟨lw, hw⟩ => ?_
    have ls : s.val.length = 4416 := by rw [length_of hs, part_length _ (by rw [bytes_length]; omega)]
    rw [ls] at lw hw
    rw [hs, e2, e1] at hw
    refine spec_bind (Mldsa.reduced_spec _ _ (by rw [deref_val, k2]; omega)) fun b hb => ?_
    rw [deref_val, k2, red_word lw] at hb
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', lv], ?_, fun c => ?_⟩
    · rw [Bool.and_eq_true, h1, hb, Nat.forall_lt_succ_right (n := a.val)]
      exact and_congr_right fun _ => forall₂_congr fun p hp => by rw [hw p hp]
    · have c : ok1 = true ∧ b = true := by simpa using c
      rw [hv', upTo_succ]
      refine List.rel_append (h2 c.1) (.cons ⟨lw, (red_word lw).2 (hb.1 c.2), funext fun p => ?_⟩ .nil)
      rw [fqs, hw _ p.isLt]
  · rintro it it' ⟨v, ok1⟩ e ⟨-, h⟩
    simp only [record.read_images_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem record_read_spec (hX : Computes φ) {x d} (h : IsDescription φ x d) (view) (pub : Slice U8) (hp : pub.val.length = d.τ.publicLen) :
    record.read x view pub ⦃ r => Gave (fun y g => IsGroup y g ∧ g.τ = d.τ) r (d.group φ (bytes view.val) (bytes pub.val)) ⦄ := by
  have t := h.terms
  have := t.fit.blocks_le
  have l : x.terms.blocks.len.val = d.τ.blocks.length := by rw [← t.blocks, nats_length]; simp
  have lp : 96 + 4416 * d.τ.blocks.length ≤ pub.val.length := by rw [hp, Terms.publicLen]; omega
  unfold record.read Description.group
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (slice_to rfl _ (by rw [bytes_length]; scalar_tac)) fun s hs => ?_
  have ls : s.val.length = 32 := by rw [length_of hs]; simp; omega
  step as ⟨s', hs'⟩
  refine spec_bind (slice_range rfl _ _ (n := 64) rfl (by rw [bytes_length]; scalar_tac)) fun u hu => ?_
  have lu : u.val.length = 64 := by rw [length_of hu, part_length _ (by rw [bytes_length]; scalar_tac)]
  step as ⟨u', hu'⟩
  refine spec_bind (read_images_spec _ pub (by omega) (by omega)) fun ⟨v, fine⟩ ⟨h1, h2⟩ => ?_
  rw [l] at h1 h2
  show (if fine = true then _ else _ : Result _) ⦃ _ ⦄
  split
  swap
  · next c => rw [need_neg fun q => c (h1.2 q)]; exact (spec_ok _).2 rfl
  next c =>
  rw [need_pos (h1.1 c), step_ok]
  refine spec_bind (key_name_spec hX _ _ _) fun gid hg => spec_bind (read_ids_spec t pub hp) fun ids hi => ?_
  refine spec_mono (group_new_spec hX t _ _ _ _ ids v ⟨hi, ?_⟩ ⟨h2 c, upTo_length _ _⟩) fun r hr => ?_
  · rw [List.map_map]
    refine List.map_congr_left fun j hj => part_length _ ?_
    have hj := Terms.mem_parties.1 hj
    have m := before_mono d.τ.idsLen (j := j + 1) (k := d.τ.N + 1) (by omega) (by omega)
    rw [before_succ _ hj.1, before_all] at m
    rw [bytes_length, hp, Terms.publicLen]; omega
  · rw [Array.from_slice_val _ _ (by simp [hs', ls]), Array.from_slice_val _ _ (by simp [hu', lu]), hs', hu', hs, hu, hg, h.did] at hr
    change Gave _ _ (Except.map _ (matrix ((bytes pub.val).take 32))) at hr
    cases e : matrix ((bytes pub.val).take 32) <;> rw [e] at hr <;> cases r
    exacts [hr, hr, ⟨hr, rfl⟩, hr]
end Refine.Ogive
