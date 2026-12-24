import Refine.RimeEarned.Proof.FixedSet.Keygen.Board
import Refine.RimeEarned.Proof.FixedSet.Piece
import Refine.Mldsa.Proof.Verify
/-! # The tests of the four rounds -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns}
variable {x : transcript.Transcript} {t : Board} {e s : ℕ → Bytes}

/-- The entries and signatures of T parties. -/
def IsListed (v : List transcript.Listed) (T : ℕ) (e s : ℕ → Bytes) : Prop :=
  v.length = T ∧ ∀ a (h : a < v.length), bytes v[a].entry.val = e (a + 1) ∧ bytes v[a].sig.val = s (a + 1)
/-- The entries have the lengths of the open round. -/
def Fill (t : Board) (e : ℕ → Bytes) : Prop := ∀ j, 1 ≤ j → j ≤ t.d.ρ.T → (e j).length = lenAt t.d.ρ t.round j
theorem listed_at {l : Slice transcript.Listed} {T} (h : IsListed l.val T e s) (a : Usize) (ha : a.val < T) :
    Slice.index_usize l a ⦃ y => bytes y.entry.val = e (a.val + 1) ∧ bytes y.sig.val = s (a.val + 1) ⦄ := by
  have := h.1
  step as ⟨y, hy⟩
  exact hy ▸ h.2 _ _
theorem owned_spec {l : Slice (alloc.vec.Vec U8)} {L : List Bytes} (h : owned l.val = L) (a : Usize) (ha : a.val < L.length) :
    Slice.index_usize l a ⦃ y => bytes y.val = L[a.val]! ⦄ := by
  subst h
  have := owned_length l.val
  step as ⟨y, hy⟩
  rw [hy, owned_get]
theorem listed_spec (h : IsBoard φ x t) {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) {j} (hb : b.length = t.listedLen j) :
    transcript.Transcript.listed x y ⦃ r => bytes r.entry.val = b.take (t.entryLen j) ∧ bytes r.sig.val = b.drop (t.entryLen j) ⦄ := by
  unfold transcript.Transcript.listed
  have l := length_of hy
  refine spec_bind (sig_len_spec h.round.1) fun a ha => ?_
  have : a.val + t.entryLen j = y.val.length := by rw [l, hb, ha, Board.listedLen]; omega
  step as ⟨i, hi⟩
  have hi : i.val = t.entryLen j := by simp at hi; omega
  refine spec_bind (slice_to hy i (by omega)) fun u hu => spec_bind (vec_bytes hu) fun v hv => ?_
  refine spec_bind (slice_from hy i (by omega)) fun u' hu' => spec_bind (vec_bytes hu') fun v' hv' => ?_
  exact (spec_ok _).2 ⟨hi ▸ hv, hi ▸ hv'⟩
theorem all_listed_spec (h : IsBoard φ x t) (l : Slice (alloc.vec.Vec U8)) {L : List Bytes} (hl : owned l.val = L) (hL : L.length = t.d.ρ.T)
    (hb : ∀ j, 1 ≤ j → j ≤ t.d.ρ.T → (L[j - 1]!).length = t.listedLen j) : transcript.Transcript.all_listed x l
    ⦃ r => IsListed r.val t.d.ρ.T (fun j => (L[j - 1]!).take (t.entryLen j)) fun j => (L[j - 1]!).drop (t.entryLen j) ⦄ := by
  unfold transcript.Transcript.all_listed transcript.Transcript.all_listed_loop
  have := usize_big; have := h.T
  have n : l.len.val = t.d.ρ.T := by rw [← hL, ← hl]; simp [owned]
  refine index_loop _ (fun k (o : alloc.vec.Vec transcript.Listed) => IsListed o.val k (fun j => (L[j - 1]!).take (t.entryLen j))
    fun j => (L[j - 1]!).drop (t.entryLen j)) _ _ _ _ (by simp) ⟨rfl, fun a h => by simp at h⟩ ?_ ?_
  · intro i it it' o hi e ho
    unfold nextOf at e
    simp only [transcript.Transcript.all_listed_loop.body, e, bind_tc_ok]
    refine spec_bind (owned_spec hl i (by omega)) fun v hv => ?_
    refine spec_bind (listed_spec h (deref_bytes hv) (hb (i.val + 1) (by omega) (by omega))) fun y hy => ?_
    have := ho.1
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', this], fun a ha => ?_⟩
    simp only [ho']
    by_cases c : a < o.val.length
    · rw [List.getElem_append_left c]; exact ho.2 a c
    · obtain rfl : a = i.val := by simp [ho'] at ha; omega
      rw [List.getElem_append_right (by omega)]; simpa using hy
  · intro it it' o e ho
    unfold nextOf at e
    simp only [transcript.Transcript.all_listed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ho⟩

/-! ## Round 1 -/
theorem empty_deals_spec (C : Computes φ) (h : IsBoard φ x t) (i stop : U16) (hi : i.val ≤ t.d.ρ.T) (hs : stop.val = t.d.ρ.T + 1)
    {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) (hb : b.length = 96 + 64 * (t.d.ρ.T - i.val)) :
    transcript.Transcript.empty_deals x i stop y
    ⦃ r => (r = true ↔ ∀ l ∈ Finset.Ioc i.val t.d.ρ.T, part b (96 + 64 * (l - i.val - 1)) 64 = t.dealDigest φ i.val l) ⦄ := by
  unfold transcript.Transcript.empty_deals transcript.Transcript.empty_deals_loop
  have := usize_big; have := h.T
  step as ⟨a, ha⟩
  refine span_loop steps16 _ (fun k (r : Bool) => r = true ↔
    ∀ l, i.val < l → l < k → part b (96 + 64 * (l - i.val - 1)) 64 = t.dealDigest φ i.val l) _ _ _ _ (by simp; omega) ?_ ?_
  · intro j it it' r h1 h2 e hr
    simp only [transcript.Transcript.empty_deals_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine spec_bind (slice_part hy i5 i6 e6 (by omega)) fun u hu => ?_
    refine spec_bind (deal_digest_spec C h.d i j) fun a' ha' => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (same_bytes hu (arr_bytes ha')) fun c hc => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    rw [Bool.and_eq_true, hr, hc, show i5.val = 96 + 64 * (j.val - i.val - 1) by omega]
    refine ⟨fun ⟨u, v⟩ l l1 l2 => ?_, fun u => ⟨fun l l1 l2 => u l l1 (by omega), u _ (by omega) (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 l2 with c | rfl
    exacts [u l l1 c, v]
  · intro it it' r e hr
    simp only [transcript.Transcript.empty_deals_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hr.trans ⟨fun u l hl => ?_, fun u l l1 l2 => u l (Finset.mem_Ioc.2 ⟨l1, by omega⟩)⟩⟩
    have := Finset.mem_Ioc.1 hl
    exact u l this.1 (by omega)
theorem false_empty_spec (C : Computes φ) (h : IsBoard φ x t) (h1 : t.round = 1) {l : Slice transcript.Listed}
    (hl : IsListed l.val t.d.ρ.T e s) (he : Fill t e) (stop : U16) (hs : stop.val = t.d.ρ.T + 1) :
    transcript.Transcript.false_empty x l stop ⦃ (Names · t.d.ρ.T fun j =>
      ∀ l ∈ Finset.Ioc j t.d.ρ.T, part (e j) (96 + 64 * (l - j - 1)) 64 = t.dealDigest φ j l) ⦄ := by
  unfold transcript.Transcript.false_empty transcript.Transcript.false_empty_loop
  have := h.T
  have n : l.len.val = t.d.ρ.T := by simpa using hl.1
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.Transcript.false_empty_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (party_spec a (by omega)) fun j' hj' => ?_
  refine spec_bind (listed_at hl a (by omega)) fun y hy => ?_
  refine spec_bind (empty_deals_spec C h j' stop (by omega) hs (deref_bytes hy.1)
    (by rw [he _ (by omega) (by omega), h1, hj']; rfl)) fun b hb => ?_
  refine spec_bind (first_spec hw hj (by rw [hb, hj', n])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩

/-! ## Round 2 -/
theorem is_signed_spec (C : Computes φ) (h : IsBoard φ x t) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.T) (y : transcript.Listed) {b g : Bytes}
    (hy : bytes y.entry.val = b ∧ bytes y.sig.val = g) (hb : b.length ≤ 2 ^ 20) :
    transcript.Transcript.is_signed x j y ⦃ r => (r = true ↔ t.d.Signed φ j.val "round" (t.signed φ j.val b) g) ⦄ := by
  unfold transcript.Transcript.is_signed
  simp only [lift, bind_tc_ok]
  refine spec_bind (key_spec h.d j hj) fun k hk => spec_bind (signed_spec C h j (deref_bytes hy.1) hb) fun a ha => ?_
  refine spec_mono (identity_verify_spec C _ _ "round" ⟨by decide, by decide⟩ _ _) fun r hr => ?_
  rw [hr, hk, arr_bytes ha, deref_bytes hy.2]; rfl
theorem unsigned_spec (C : Computes φ) (h : IsBoard φ x t) {l : Slice transcript.Listed} (hl : IsListed l.val t.d.ρ.T e s) (he : Fill t e) :
    transcript.Transcript.unsigned x l ⦃ (Names · t.d.ρ.T fun j => t.d.Signed φ j "round" (t.signed φ j (e j)) (s j)) ⦄ := by
  unfold transcript.Transcript.unsigned transcript.Transcript.unsigned_loop
  have := h.T
  have n : l.len.val = t.d.ρ.T := by simpa using hl.1
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.Transcript.unsigned_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (party_spec a (by omega)) fun j' hj' => ?_
  refine spec_bind (listed_at hl a (by omega)) fun y hy => ?_
  have := lenAt_le h.d.row.sizes t.round (a.val + 1)
  refine spec_bind (is_signed_spec C h j' (by omega) y hy (by rw [he _ (by omega) (by omega)]; omega)) fun b hb => ?_
  refine spec_bind (first_spec hw hj (by rw [hb, hj'])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem vec_to {v : alloc.vec.Vec U8} {b : Bytes} (h : bytes v.val = b) (n : Usize) (hn : n.val ≤ b.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) v { «end» := n } ⦃ r => bytes r.val = b.take n.val ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, ← bytes_take]; simp [List.slice]
theorem vec_from {v : alloc.vec.Vec U8} {b : Bytes} (h : bytes v.val = b) (n : Usize) (hn : n.val ≤ b.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v { start := n } ⦃ r => bytes r.val = b.drop n.val ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, ← bytes_drop]
theorem invalid_key_spec (C : Computes φ) {T : ℕ} (hT : T ≤ 17) {l : Slice transcript.Listed} (hl : IsListed l.val T e s)
    (he : ∀ j, 1 ≤ j → j ≤ T → (e j).length = 1600) : transcript.invalid_key l ⦃ (Names · T fun j => φ.valid ((e j).take 1568)) ⦄ := by
  unfold transcript.invalid_key transcript.invalid_key_loop
  have n : l.len.val = T := by simpa using hl.1
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.invalid_key_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (listed_at hl a (by omega)) fun y hy => ?_
  have := he (a.val + 1) (by omega) (by omega)
  refine spec_bind (vec_to hy.1 _ (by rw [kem_val]; omega)) fun u hu => ?_
  rw [kem_val] at hu
  refine spec_bind (C.valid u (by have := length_of hu; simp only [List.length_take] at this; simp only [Slice.length]; omega)) fun b hb => ?_
  refine spec_bind (first_spec hw hj (by rw [hb, hu])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem opens_coin_spec (C : Computes φ) (h : IsBoard φ x t) (h2 : t.round = 2) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.T) {y : Slice U8}
    {b : Bytes} (hy : bytes y.val = b) (hb : b.length = 1600) :
    transcript.Transcript.opens_coin x j y ⦃ r => (r = true ↔ part (t.entry 1 j.val) 32 64 = t.coinDigest φ j.val (b.drop 1568)) ⦄ := by
  unfold transcript.Transcript.opens_coin
  simp only [lift, bind_tc_ok]
  refine spec_bind (entry_spec h 1#usize j (by simp; omega) hj) fun u hu => ?_
  have := (h.lens 1 le_rfl (by omega)).2 j.val hj.1 hj.2
  refine spec_bind (slice_part (n := 64) hu 32#usize 96#usize rfl (by simp [this, lenAt])) fun u1 hu1 => ?_
  refine spec_bind (slice_from hy _ (by rw [kem_val]; omega)) fun u2 hu2 => ?_
  rw [kem_val] at hu2
  refine spec_bind (coin_digest_spec C h.d j hu2 (by simp; omega)) fun a ha => ?_
  exact same_bytes hu1 (arr_bytes ha)
theorem false_coin_spec (C : Computes φ) (h : IsBoard φ x t) (h2 : t.round = 2) {l : Slice transcript.Listed}
    (hl : IsListed l.val t.d.ρ.T e s) (he : Fill t e) : transcript.Transcript.false_coin x l
    ⦃ (Names · t.d.ρ.T fun j => part (t.entry 1 j) 32 64 = t.coinDigest φ j ((e j).drop 1568)) ⦄ := by
  unfold transcript.Transcript.false_coin transcript.Transcript.false_coin_loop
  have := h.T
  have n : l.len.val = t.d.ρ.T := by simpa using hl.1
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.Transcript.false_coin_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (party_spec a (by omega)) fun j' hj' => ?_
  refine spec_bind (listed_at hl a (by omega)) fun y hy => ?_
  refine spec_bind (opens_coin_spec C h h2 j' (by omega) (deref_bytes hy.1) (by rw [he _ (by omega) (by omega), h2]; rfl)) fun b hb => ?_
  refine spec_bind (first_spec hw hj (by rw [hb, hj'])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem test_second_spec (C : Computes φ) (h : IsBoard φ x t) (h2 : t.round = 2) {l : Slice transcript.Listed}
    (hl : IsListed l.val t.d.ρ.T e s) (he : Fill t e) : transcript.Transcript.test_second x l
    ⦃ (Gives (fun _ _ => ∀ j, 1 ≤ j → j ≤ t.d.ρ.T → φ.valid ((e j).take 1568)) · (do
      quiet t.d.ρ.T fun j => t.d.Signed φ j "round" (t.signed φ j (e j)) (s j)
      blame t.d.ρ.T fun j => φ.valid ((e j).take 1568)
      blame t.d.ρ.T fun j => part (t.entry 1 j) 32 64 = t.coinDigest φ j ((e j).drop 1568))) ⦄ := by
  unfold transcript.Transcript.test_second
  refine spec_bind (unsigned_spec C h hl he) fun w hw => spec_bind (nobody_spec hw) fun r hr => ?_
  refine try_then hr (fun _ => residual_err _) fun _ _ _ _ => ?_
  refine spec_bind (invalid_key_spec C h.T.2 hl fun j j1 j2 => by rw [he j j1 j2, h2]; rfl) fun w hw => spec_bind (require_spec hw) fun r hr => ?_
  refine try_then hr (fun _ => residual_err _) fun _ _ hv _ => ?_
  refine spec_bind (false_coin_spec C h h2 hl he) fun w hw => spec_mono (require_spec hw) fun r hr => ?_
  exact gives_mono hr fun _ _ _ _ => blame_ok hv
end Refine.RimeEarned.FixedSet.Keygen
