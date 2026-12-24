import Refine.Ogive.Proof.Keygen.Board
import Refine.Ogive.Proof.Sets.Parts
/-! # The tests of rounds 1 and 2 -/
noncomputable section
namespace Refine.Ogive.Keygen
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly AllRed read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns}
variable {x : transcript.Transcript} {t : Board} {e s : ℕ → Bytes}

/-- The entries and signatures of T parties. -/
def IsListed (v : List transcript.Listed) (T : ℕ) (e s : ℕ → Bytes) : Prop :=
  v.length = T ∧ ∀ a (h : a < v.length), bytes v[a].entry.val = e (a + 1) ∧ bytes v[a].sig.val = s (a + 1)
/-- The entries have the lengths of the open round. -/
def Fill (t : Board) (e : ℕ → Bytes) : Prop := ∀ j, 1 ≤ j → j ≤ t.d.τ.N → (e j).length = t.d.τ.entryLen t.round j
theorem listed_at {l : Slice transcript.Listed} {T} (h : IsListed l.val T e s) (a : Usize) (ha : a.val < T) :
    Slice.index_usize l a ⦃ y => bytes y.entry.val = e (a.val + 1) ∧ bytes y.sig.val = s (a.val + 1) ⦄ := by
  have := h.1
  step as ⟨y, hy⟩
  exact hy ▸ h.2 _ _
theorem listed_spec (h : IsBoard φ x t) {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) {j} (hb : b.length = t.listedLen j) :
    transcript.Transcript.listed x y ⦃ r => bytes r.entry.val = b.take (t.d.τ.entryLen t.round j) ∧
      bytes r.sig.val = b.drop (t.d.τ.entryLen t.round j) ⦄ := by
  unfold transcript.Transcript.listed
  have l := length_of hy
  refine spec_bind (sig_len_spec h.round.1) fun a ha => ?_
  have : a.val + t.d.τ.entryLen t.round j = y.val.length := by rw [l, hb, ha, Board.listedLen]; omega
  step as ⟨i, hi⟩
  have hi : i.val = t.d.τ.entryLen t.round j := by simp at hi; omega
  refine spec_bind (slice_to hy i (by omega)) fun u hu => spec_bind (vec_bytes hu) fun v hv => ?_
  refine spec_bind (slice_from hy i (by omega)) fun u' hu' => spec_bind (vec_bytes hu') fun v' hv' => ?_
  exact (spec_ok _).2 ⟨hi ▸ hv, hi ▸ hv'⟩
theorem all_listed_spec (h : IsBoard φ x t) (l : Slice (alloc.vec.Vec U8)) {L : List Bytes} (hl : owned l.val = L) (hL : L.length = t.d.τ.N)
    (hb : ∀ j, 1 ≤ j → j ≤ t.d.τ.N → (L[j - 1]!).length = t.listedLen j) : transcript.Transcript.all_listed x l
    ⦃ r => IsListed r.val t.d.τ.N (fun j => (L[j - 1]!).take (t.d.τ.entryLen t.round j)) fun j => (L[j - 1]!).drop (t.d.τ.entryLen t.round j) ⦄ := by
  unfold transcript.Transcript.all_listed transcript.Transcript.all_listed_loop
  have := usize_big; have := h.N
  have n : l.len.val = t.d.τ.N := by rw [← hL, ← hl]; simp [owned]
  refine index_loop _ (fun k (o : alloc.vec.Vec transcript.Listed) => IsListed o.val k (fun j => (L[j - 1]!).take (t.d.τ.entryLen t.round j))
    fun j => (L[j - 1]!).drop (t.d.τ.entryLen t.round j)) _ _ _ _ (by simp) ⟨rfl, fun a h => by simp at h⟩ ?_ ?_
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
omit X in
theorem mem_above {τ : Terms} {i l : ℕ} (hi : i ≤ τ.N) : l ∈ τ.above i ↔ i < l ∧ l ≤ τ.N := by
  rw [Terms.above, List.mem_range'_1]; omega
theorem empty_deal_spec (C : Computes φ) (h : IsBoard φ x t) (i j : U16) (hij : i.val < j.val ∧ j.val ≤ t.d.τ.N) {y : Slice U8} {b : Bytes}
    (hy : bytes y.val = b) (hb : b.length = t.d.τ.entryLen 1 i.val) : transcript.Transcript.empty_deal x i j y
    ⦃ r => (r = true ↔ (t.d.τ.sent i.val j.val = [] → t.d.τ.listedDeal b i.val j.val = t.dealDigest φ i.val j.val [])) ⦄ := by
  unfold transcript.Transcript.empty_deal
  refine spec_bind (sent_spec h.terms i j) fun v hv => ?_
  have e : v.val = [] ↔ t.d.τ.sent i.val j.val = [] := by rw [← hv]; simp [nats]
  step as ⟨c, hc⟩
  split <;> rename_i k
  · simp only [lift, bind_tc_ok]
    refine spec_bind (listed_deal_spec h.terms hy i j hij hb) fun u hu => spec_bind (deal_digest_spec C h.d i j empty_bytes) fun a ha => ?_
    refine spec_mono (same_bytes hu (arr_bytes ha)) fun r hr => hr.trans ⟨fun c _ => c, fun c => c (e.1 ?_)⟩
    simpa [k] using hc
  · exact (spec_ok _).2 (iff_of_true rfl fun c' => absurd (by simpa [e.2 c'] using hc) k)
theorem empty_deals_spec (C : Computes φ) (h : IsBoard φ x t) (i stop : U16) (hi : i.val ≤ t.d.τ.N) (hs : stop.val = t.d.τ.N + 1)
    {y : Slice U8} {b : Bytes} (hy : bytes y.val = b) (hb : b.length = t.d.τ.entryLen 1 i.val) :
    transcript.Transcript.empty_deals x i stop y ⦃ r => (r = true ↔
      ∀ l ∈ t.d.τ.above i.val, t.d.τ.sent i.val l = [] → t.d.τ.listedDeal b i.val l = t.dealDigest φ i.val l []) ⦄ := by
  unfold transcript.Transcript.empty_deals transcript.Transcript.empty_deals_loop
  have := usize_big; have := h.N
  step as ⟨a, ha⟩
  refine span_loop steps16 _ (fun k (r : Bool) => r = true ↔ ∀ l, i.val < l → l < k → t.d.τ.sent i.val l = [] →
    t.d.τ.listedDeal b i.val l = t.dealDigest φ i.val l []) _ _ _ _ (by simp; omega) ?_ ?_
  · intro j it it' r h1 h2 e hr
    simp only [transcript.Transcript.empty_deals_loop.body, e, bind_tc_ok]
    refine spec_bind (empty_deal_spec C h i j (by omega) hy hb) fun c hc => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    rw [Bool.and_eq_true, hr, hc]
    refine ⟨fun ⟨u, v⟩ l l1 l2 => ?_, fun u => ⟨fun l l1 l2 => u l l1 (by omega), u _ (by omega) (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 l2 with c | rfl
    exacts [u l l1 c, v]
  · intro it it' r e hr
    simp only [transcript.Transcript.empty_deals_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hr.trans ⟨fun u l hl => ?_, fun u l l1 l2 => u l ((mem_above hi).2 ⟨l1, by omega⟩)⟩⟩
    have := (mem_above hi).1 hl
    exact u l this.1 (by omega)
theorem false_empty_spec (C : Computes φ) (h : IsBoard φ x t) (h1 : t.round = 1) {l : Slice transcript.Listed}
    (hl : IsListed l.val t.d.τ.N e s) (he : Fill t e) (stop : U16) (hs : stop.val = t.d.τ.N + 1) :
    transcript.Transcript.false_empty x l stop ⦃ (Names · t.d.τ.N fun j =>
      ∀ l ∈ t.d.τ.above j, t.d.τ.sent j l = [] → t.d.τ.listedDeal (e j) j l = t.dealDigest φ j l []) ⦄ := by
  unfold transcript.Transcript.false_empty transcript.Transcript.false_empty_loop
  have := h.N
  have n : l.len.val = t.d.τ.N := by simpa using hl.1
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.Transcript.false_empty_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (party_spec a (by omega)) fun j' hj' => ?_
  refine spec_bind (listed_at hl a (by omega)) fun y hy => ?_
  refine spec_bind (empty_deals_spec C h j' stop (by omega) hs (deref_bytes hy.1)
    (by rw [he _ (by omega) (by omega), h1, hj'])) fun b hb => ?_
  refine spec_bind (first_spec hw hj (by rw [hb, hj'])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩

/-! ## Round 2 -/
theorem is_signed_spec (C : Computes φ) (h : IsBoard φ x t) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.τ.N) (y : transcript.Listed) {b g : Bytes}
    (hy : bytes y.entry.val = b ∧ bytes y.sig.val = g) :
    transcript.Transcript.is_signed x j y ⦃ r => (r = true ↔ t.d.Signed φ j.val "round" (t.signed φ j.val b) g) ⦄ := by
  unfold transcript.Transcript.is_signed
  simp only [lift, bind_tc_ok]
  refine spec_bind (description_key_spec h.d j (Terms.mem_parties.2 hj)) fun k hk => spec_bind (signed_spec C h j (deref_bytes hy.1)) fun a ha => ?_
  refine spec_mono (identity_verify_spec C "round" _ _ _ _ hk (by decide) (by decide)) fun r hr => ?_
  rw [hr, arr_bytes ha, deref_bytes hy.2]
theorem unsigned_spec (C : Computes φ) (h : IsBoard φ x t) {l : Slice transcript.Listed} (hl : IsListed l.val t.d.τ.N e s) :
    transcript.Transcript.unsigned x l ⦃ (Names · t.d.τ.N fun j => t.d.Signed φ j "round" (t.signed φ j (e j)) (s j)) ⦄ := by
  unfold transcript.Transcript.unsigned transcript.Transcript.unsigned_loop
  have := h.N
  have n : l.len.val = t.d.τ.N := by simpa using hl.1
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.Transcript.unsigned_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (party_spec a (by omega)) fun j' hj' => ?_
  refine spec_bind (listed_at hl a (by omega)) fun y hy => ?_
  refine spec_bind (is_signed_spec C h j' (by omega) y hy) fun b hb => ?_
  refine spec_bind (first_spec hw hj (by rw [hb, hj'])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
omit X in
theorem fix_take (n : ℕ) (b : Bytes) : fix n (b.take n) = fix n b := funext fun i => by
  simp [fix, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]
theorem valid_spec (C : Computes φ) {u : Slice U8} {b : Bytes} (hu : bytes u.val = b.take 1568) (hb : 1568 ≤ b.length) :
    ext.kem_valid u ⦃ r => (r = true ↔ φ.rime.valid (fix 1568 b)) ⦄ :=
  spec_mono (kem_valid_spec C u (by have := length_of hu; simp only [List.length_take] at this; simp only [Slice.length]; omega))
    fun r hr => by rw [hr, hu, fix_take]
theorem invalid_key_spec (C : Computes φ) {T : ℕ} (hT : T ≤ 16) {l : Slice transcript.Listed} (hl : IsListed l.val T e s)
    (he : ∀ j, 1 ≤ j → j ≤ T → (e j).length = 1600) : transcript.invalid_key l ⦃ (Names · T fun j => φ.rime.valid (fix 1568 (e j))) ⦄ := by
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
  refine spec_bind (valid_spec C hu (by omega)) fun b hb => ?_
  refine spec_bind (first_spec hw hj hb) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem opens_coin_spec (C : Computes φ) (h : IsBoard φ x t) (h2 : t.round = 2) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.τ.N) {y : Slice U8}
    {b : Bytes} (hy : bytes y.val = b) (hb : b.length = 1600) : transcript.Transcript.opens_coin x j y
      ⦃ r => (r = true ↔ part (t.entry 1 j.val) 32 t.d.τ.coinLen = t.coinDigest φ j.val (b.drop 1568)) ⦄ := by
  unfold transcript.Transcript.opens_coin
  have := usize_big
  refine spec_bind (entry_spec h 1#usize j (by simp; omega) hj) fun u hu => spec_bind (coin_len_spec h.terms) fun c hc => ?_
  have l : (t.entry 1 j.val).length = 32 + t.d.τ.coinLen + 64 * (t.d.τ.N - j.val) := (h.lens 1 le_rfl (by omega)).2 j.val hj.1 hj.2
  step as ⟨i1, e1⟩
  refine spec_bind (slice_range (n := t.d.τ.coinLen) hu 32#usize i1 (by simp; omega) (by show _ ≤ (t.entry 1 j.val).length; omega))
    fun u1 hu1 => ?_
  refine spec_bind (slice_from hy _ (by rw [kem_val]; omega)) fun u2 hu2 => ?_
  rw [kem_val] at hu2
  exact spec_bind (coin_digest_spec C h.d j hu2) fun a ha => same_bytes hu1 (deref_bytes ha)
theorem false_coin_spec (C : Computes φ) (h : IsBoard φ x t) (h2 : t.round = 2) {l : Slice transcript.Listed}
    (hl : IsListed l.val t.d.τ.N e s) (he : Fill t e) : transcript.Transcript.false_coin x l
    ⦃ (Names · t.d.τ.N fun j => part (t.entry 1 j) 32 t.d.τ.coinLen = t.coinDigest φ j ((e j).drop 1568)) ⦄ := by
  unfold transcript.Transcript.false_coin transcript.Transcript.false_coin_loop
  have := h.N
  have n : l.len.val = t.d.τ.N := by simpa using hl.1
  rw [← n]
  refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.Transcript.false_coin_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (party_spec a (by omega)) fun j' hj' => ?_
  refine spec_bind (listed_at hl a (by omega)) fun y hy => ?_
  refine spec_bind (opens_coin_spec C h h2 j' (by omega) (deref_bytes hy.1) (by rw [he _ (by omega) (by omega), h2]; rfl)) fun b hb => ?_
  refine spec_bind (first_spec hw hj (by rw [hb, hj'])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
theorem test_second_spec (C : Computes φ) (h : IsBoard φ x t) (h2 : t.round = 2) {l : Slice transcript.Listed}
    (hl : IsListed l.val t.d.τ.N e s) (he : Fill t e) : transcript.Transcript.test_second x l
    ⦃ (Gave (fun _ _ => ∀ j, 1 ≤ j → j ≤ t.d.τ.N → φ.rime.valid (fix 1568 (e j))) · (do
      need (∀ j ∈ t.d.τ.parties, t.d.Signed φ j "round" (t.signed φ j (e j)) (s j)) .nobody
      blame t.d.τ.parties fun j => φ.rime.valid (fix 1568 (e j))
      blame t.d.τ.parties fun j => part (t.entry 1 j) 32 t.d.τ.coinLen = t.coinDigest φ j ((e j).drop 1568))) ⦄ := by
  unfold transcript.Transcript.test_second
  refine spec_bind (unsigned_spec C h hl) fun w hw => spec_bind (require_spec hw) fun r hr => ?_
  refine try_then hr (fun _ => residual_err _ _) fun _ _ _ _ => ?_
  refine spec_bind (invalid_key_spec C h.N.2 hl fun j j1 j2 => by rw [he j j1 j2, h2]; rfl) fun w hw => spec_bind (convict_spec hw) fun r hr => ?_
  refine try_then hr (fun _ => residual_err _ _) fun _ _ hv _ => ?_
  refine spec_bind (false_coin_spec C h h2 hl he) fun w hw => spec_mono (convict_spec hw) fun r hr => ?_
  exact gave_mono hr fun _ _ _ _ => blame_ok hv
end Refine.Ogive.Keygen
