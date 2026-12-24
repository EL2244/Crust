import Refine.RimeEarned.Proof.Pieces.Keygen.Board
import Refine.Mldsa.Proof.Verify
/-! # The tests of a round -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {bx : transcript.Transcript} {t : Board} {y : keygen.KeyGen} {u : Run}

variable {e : ℕ → Bytes × Bytes}
theorem entry_at {l : Slice transcript.Entry} (h : IsEntries t l.val e) (a : Usize) (ha : a.val < t.d.ρ.N) :
    Slice.index_usize l a ⦃ y => bytes y.body.val = (e (a.val + 1)).1 ∧ bytes y.sig.val = (e (a.val + 1)).2 ⦄ := by
  have := h.1
  step as ⟨y, hy⟩
  exact hy ▸ ⟨(h.2 _ _).1, (h.2 _ _).2.1⟩
theorem IsEntries.fill {v} (h : IsEntries t v e) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ t.d.ρ.N) : (e j).1.length = lenAt t.d.ρ t.round j := by
  have := (h.2 (j - 1) (by rw [h.1]; omega)).2.2
  rwa [Nat.sub_add_cancel h1] at this
theorem owned_vec {v : alloc.vec.Vec (alloc.vec.Vec U8)} {L : List Bytes} (h : owned v.val = L) (a : Usize) (ha : a.val < L.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) v a ⦃ y => bytes y.val = L[a.val]! ⦄ := by
  subst h
  have := owned_length v.val
  step as ⟨y, hy⟩
  rw [hy, owned_get]
theorem vec_to {v : alloc.vec.Vec U8} {b : Bytes} (h : bytes v.val = b) (n : Usize) (hn : n.val ≤ b.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) v { «end» := n } ⦃ r => bytes r.val = b.take n.val ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, ← bytes_take]; simp [List.slice]
theorem vec_tail {v : alloc.vec.Vec U8} {b : Bytes} (h : bytes v.val = b) (n : Usize) (hn : n.val ≤ b.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v { start := n } ⦃ r => bytes r.val = b.drop n.val ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, ← bytes_drop]
theorem unpacked_spec (b : Slice U8) (k : Usize) {n : ℕ} (hk : k.val = n) (hb : 736 * n ≤ b.length) :
    transcript.unpacked b k ⦃ r => r.length = n ∧ ∀ p < 256 * n, (((r.val[p / 256]!).val[p % 256]!).val : ℤ) = unpacked 23 (bytes b.val) p ⦄ := by
  subst hk
  have big := b.property
  have hb : 736 * k.val ≤ b.val.length := hb
  unfold transcript.unpacked transcript.unpacked_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => r.length = k ∧
    ∀ l < k, ∀ i < 256, (((r.val[l]!).val[i]!).val : ℤ) = unpacked 23 (bytes b.val) (256 * l + i)) _ _ _ _ (by simp) ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro l it it' r hl en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [transcript.unpacked_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    refine spec_bind (Mldsa.unpack_spec b i 23#u32 (by decide) (by decide) (by show _ + 32 * 23 ≤ b.val.length; omega)) fun w hw => ?_
    have lr : r.val.length = l.val := a1
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by show r'.val.length = _; simp [hr, lr], fun m hm j hj => ?_⟩
    by_cases c : m = l.val
    · have := unpack_entry (bytes b.val) 23 l.val j (by decide) hj
      rw [c, ← this, hr, getElem!_pos (r.val ++ [w]) _ (by simp [lr]), List.getElem_append_right (by omega), ← Mldsa.ri_getElem _ _ hj]
      simp only [lr, Nat.sub_self, List.getElem_cons_zero, hw.2, hi, co, getElem!_pos, hj]
      rfl
    · rw [← a2 m (by omega) j hj, hr, getElem!_pos (r.val ++ [w]) _ (by simp; omega), List.getElem_append_left (by omega), getElem!_pos r.val m (by omega)]
  · rintro it it' r en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [transcript.unpacked_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a1, fun p hp => ?_⟩
    rw [a2 (p / 256) (by omega) (p % 256) (by omega), Nat.div_add_mod]
theorem red_iff {z : List Poly} {b : Bytes} {n : ℕ} (lz : z.length = n)
    (hz : ∀ p < 256 * n, (((z[p / 256]!).val[p % 256]!).val : ℤ) = unpacked 23 b p) : AllRed z n ↔ ∀ p < 256 * n, unpacked 23 b p < q := by
  refine ⟨fun c p hp => ?_, fun c => ⟨lz.ge, fun i hi k hk => ?_⟩⟩
  · rw [← hz p hp]; exact_mod_cast c.2 _ (by omega) _ (by omega)
  · have := c (256 * i + k) (by omega)
    rw [← hz _ (by omega), show (256 * i + k) / 256 = i by omega, show (256 * i + k) % 256 = k by omega] at this
    exact_mod_cast this
theorem all_signed_spec (C : Computes φ) (h : IsBoard φ bx t) {l : Slice transcript.Entry} (hl : IsEntries t l.val e) :
    transcript.Transcript.signed bx l ⦃ b => b = true ↔ t.Signed φ e ⦄ := by
  unfold transcript.Transcript.signed transcript.Transcript.signed_loop
  have := h.N
  have n : l.len.val = t.d.ρ.N := by simpa using hl.1
  refine spec_mono (all_loop _ (fun a => t.d.Verifies φ (t.under φ) t.round (a + 1) (e (a + 1)).1 (e (a + 1)).2) _ _ true
    (by simp) ?_ ?_) fun b hb => ?_
  · intro a it it' fine _ ha en
    unfold nextOf at en
    simp only [transcript.Transcript.signed_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (entry_at hl a (by omega)) fun y hy => ?_
    cases fine
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · rw [if_pos rfl]
      refine spec_bind (over_spec h) fun o ho => spec_bind (signed_spec C h.d o bx.round j (by omega) _ _) fun b hb =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hb, ho, h.round.1, hj, deref_bytes hy.1, deref_bytes hy.2]; simp
  · intro it it' fine en
    unfold nextOf at en
    simp [transcript.Transcript.signed_loop.body, en]
  · rw [hb, Board.Signed, Description.parties, n]
    simp only [true_and, List.mem_range'_1]
    refine ⟨fun c j hj => ?_, fun c a _ ha => c (a + 1) (by omega)⟩
    have := c (j - 1) (by simp) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
theorem fits_spec (C : Computes φ) (h : IsBoard φ bx t) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.N) (b : Slice U8) :
    transcript.Transcript.fits bx j b ⦃ r => r = true ↔ (bytes b.val).length = t.bodyLen j.val + 4627 ∧
      t.d.Verifies φ (t.under φ) t.round j.val ((bytes b.val).take (t.bodyLen j.val)) ((bytes b.val).drop (t.bodyLen j.val)) ⦄ := by
  unfold transcript.Transcript.fits
  have := usize_big; have := signature_val; have := h.bodyLen_le j.val
  refine spec_bind (body_len_spec h j hj) fun n hn => ?_
  step as ⟨m, hm⟩
  split
  · next c =>
    have c : (bytes b.val).length = t.bodyLen j.val + 4627 := by rw [bytes_length]; scalar_tac
    refine spec_bind (over_spec h) fun o ho => spec_bind (slice_to rfl n (by omega)) fun s hs =>
      spec_bind (slice_from rfl n (by omega)) fun s1 h1 => spec_mono (signed_spec C h.d o bx.round j hj _ _) fun r hr => ?_
    rw [hr, ho, h.round.1, hs, h1, hn, and_iff_right c]
  · next c =>
    refine (spec_ok _).2 ⟨fun x => (by cases x), fun x => absurd ?_ c⟩
    have := x.1
    rw [bytes_length] at this
    scalar_tac
theorem opens_spec (C : Computes φ) (h : IsBoard φ bx t) (h4 : t.round = 4) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.N) (b : Slice U8) :
    transcript.Transcript.opens bx j b ⦃ r => r = true ↔
      φ.HW "coin-commitment" [t.d.did φ, le 2 j.val, (t.body 1 j.val).drop 64, bytes b.val] = (t.body 1 j.val).take 64 ⦄ := by
  unfold transcript.Transcript.opens
  have L := h.lens 1 le_rfl (by omega)
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  refine spec_bind (owned_vec (h.first (by omega)).2 i1 (by rw [show t.bodies[0]!.length = _ from L.1]; omega)) fun p hp => ?_
  have hp : bytes p.val = t.body 1 j.val := by rw [hp, show i1.val = j.val - 1 by omega]; rfl
  have lp : 64 ≤ (t.body 1 j.val).length := by rw [L.2 _ hj.1 hj.2]; exact Nat.le_add_right _ _
  simp only [lift, bind_tc_ok]
  refine spec_bind (vec_tail hp 64#usize lp) fun s hs => spec_bind (C.coin _ _ _ _) fun d hd => spec_bind (vec_to hp 64#usize lp) fun s3 h3 => ?_
  rw [h.d.did, hs] at hd
  exact same_bytes (arr_bytes hd) h3
theorem in_range_spec (h : IsBoard φ bx t) (b : Slice U8) (hb : 736 * t.d.ρ.k ≤ (bytes b.val).length) :
    transcript.Transcript.in_range bx b ⦃ r => r = true ↔ ∀ p < t.d.ρ.nP, unpacked 23 (bytes b.val) p < q ⦄ := by
  unfold transcript.Transcript.in_range
  refine spec_bind (k2_spec h.d.row.first) fun k hk => spec_bind (unpacked_spec b k hk (by rwa [bytes_length] at hb)) fun z hz => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  have lz : z.val.length = t.d.ρ.k := hz.1
  refine spec_mono (Mldsa.reduced_spec _ _ (by rw [deref_val, hk, lz])) fun r hr => ?_
  rw [hr, deref_val, hk]
  exact red_iff lz hz.2
theorem shows_spec (C : Computes φ) (h : IsBoard φ bx t) (h7 : t.round = 7) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.N) (b : Slice U8)
    (hb : 736 * t.d.ρ.k ≤ (bytes b.val).length) : transcript.Transcript.shows bx j b ⦃ r => r = true ↔
      φ.HW "contribution" [t.d.did φ, t.view 4, le 2 j.val, bytes b.val] = t.body 5 j.val ∧ ∀ p < t.d.ρ.nP, unpacked 23 (bytes b.val) p < q ⦄ := by
  unfold transcript.Transcript.shows
  have L := h.lens 5 (by omega) (by omega)
  refine spec_bind (C.contribution _ _ _ _) fun d hd => ?_
  rw [h.d.did, (h.fourth (by omega)).1] at hd
  rw [show lift (Array.to_slice d) = ok (Array.to_slice d) from rfl, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  refine spec_bind (owned_vec (h.commitments (by omega)) i1 (by rw [show t.bodies[4]!.length = _ from L.1]; omega)) fun p hp => ?_
  have hp : bytes p.val = t.body 5 j.val := by rw [hp, show i1.val = j.val - 1 by omega]; rfl
  refine spec_bind (same_bytes (arr_bytes hd) (deref_bytes hp)) fun c hc => ?_
  split
  · next d => exact spec_mono (in_range_spec h b hb) fun r hr => hr.trans (and_iff_right (hc.1 d)).symm
  · next d => exact (spec_ok _).2 ⟨fun x => (by cases x), fun x => absurd (hc.2 x.1) d⟩
theorem passes_spec (C : Computes φ) (h : IsBoard φ bx t) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.N) (b : Slice U8)
    (hb : t.round = 7 → 736 * t.d.ρ.k ≤ (bytes b.val).length) :
    transcript.Transcript.passes bx j b ⦃ r => r = true ↔ t.Passes φ j.val (bytes b.val) ⦄ := by
  unfold transcript.Transcript.passes Board.Passes
  split
  · next c =>
    have c : t.round = 4 := by rw [← h.round.1, c]; rfl
    exact spec_mono (opens_spec C h c j hj b) fun r hr => hr.trans ⟨fun x => ⟨fun _ => x, fun y => by omega⟩, fun x => x.1 c⟩
  · next c =>
    have c : t.round = 7 := by rw [← h.round.1, c]; rfl
    exact spec_mono (shows_spec C h c j hj b (hb c)) fun r hr => hr.trans ⟨fun x => ⟨fun y => by omega, fun _ => x⟩, fun x => x.2 c⟩
  · next c4 c7 =>
    have c4 : ¬ t.round = 4 := fun x => c4 (UScalar.eq_of_val_eq (h.round.1.trans x))
    have c7 : ¬ t.round = 7 := fun x => c7 (UScalar.eq_of_val_eq (h.round.1.trans x))
    exact (spec_ok _).2 ⟨fun _ => ⟨fun x => absurd x c4, fun x => absurd x c7⟩, fun _ => rfl⟩
theorem IsEntries.seventh {v} (h : IsEntries t v e) (h7 : t.round = 7) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ t.d.ρ.N) :
    736 * t.d.ρ.k ≤ (e j).1.length := by
  have lb := h.fill h1 h2
  rw [h7] at lb
  rw [lb]; exact Nat.le_add_right _ _
theorem failing_spec (C : Computes φ) (h : IsBoard φ bx t) {l : Slice transcript.Entry} (hl : IsEntries t l.val e) :
    transcript.Transcript.failing bx l ⦃ (Blames · t.d.ρ.N fun j => t.Passes φ j (e j).1) ⦄ := by
  unfold transcript.Transcript.failing transcript.Transcript.failing_loop
  have := h.N
  have n : l.len.val = t.d.ρ.N := by simpa using hl.1
  rw [← n]
  refine blames_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
    simp only [transcript.Transcript.failing_loop.body, en, bind_tc_ok, lift]
  swap; · rfl
  refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (entry_at hl a (by omega)) fun y hy => ?_
  refine spec_bind (passes_spec C h j (by omega) _ fun c => ?_) fun b hb => ?_
  · rw [deref_bytes hy.1]; exact hl.seventh c (by omega) (by omega)
  rw [hj, deref_bytes hy.1] at hb
  exact spec_bind (first_spec hw hj hb) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
end Refine.RimeEarned.Pieces.Keygen
