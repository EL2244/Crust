import Refine.Frazil.Proof.List.Alone
import Refine.Frazil.Proof.Honest.Base
import Refine.SeedEngine.Proof.Terms.Pieces
import Refine.SeedEngine.Proof.Relay.Codes
import Refine.SeedEngine.Proof.Order
/-! # Points that are apart, whole values, and pads that cancel -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Polynomial
open frazil.profile (Profile)
open seed_engine.keys (Keys)
open Common (Bytes)
open Refine.Mldsa (read)
open Refine.SeedEngine hiding Fp Six inSix pointP
open Refine.SeedEngine.Large (P Fp Six inSix pointP)

/-! ## Points -/
section
variable {p : Profile} (h : Tabled p)
include h
theorem slot_lt {s : ℕ} (hs : s < p.slots.val) : slotAt p s < 2 ^ deg p ∧ ∀ j < p.n.val, slotAt p s ≠ j + 1 := by
  have := h.degree.2; unfold slotAt; split_ifs <;> exact ⟨by omega, fun j hj => by omega⟩
theorem apartG {s : ℕ} (hs : s < p.slots.val) (w : ℕ) : Apart (pointG (deg p) w) (inG (deg p) w (slotAt p s)) p.n.val := by
  have := h.deg_le.2.2
  exact fun j hj => ⟨unit_inG h.degree.1 (slot_lt h hs).1 (by omega) ((slot_lt h hs).2 j hj),
    fun l hl ne => unit_inG h.degree.1 (by omega) (by omega) (by omega)⟩
theorem unitE {a b : ℕ} (ha : a < 2 ^ deg p) (hb : b < 2 ^ deg p) (ne : a ≠ b) : IsUnit (inE (deg p) a - inE (deg p) b) := by
  refine Rings.isUnit_K fun e => ne ?_
  have c := (fields.2.2.2.2.2.2.2 _ h.degree.1).2
  rw [← (c a ha).1, ← (c b hb).1, sub_eq_zero.1 e]
theorem apartE {s : ℕ} (hs : s < p.slots.val) : Apart (pointE (deg p)) (slotK p s) p.n.val := by
  have := h.deg_le.2.2
  exact fun j hj => ⟨unitE h (slot_lt h hs).1 (by omega) ((slot_lt h hs).2 j hj), fun l hl ne => unitE h (by omega) (by omega) (by omega)⟩
omit h in
theorem apart_cast {m n s : ℕ} (c : ∀ x, 1 ≤ x → x ≤ n + s → x.Coprime m) : Apart (fun j => ((j + 1 : ℕ) : ZMod m)) (-(s : ℕ)) n := by
  have u : ∀ x, 1 ≤ x → x ≤ n + s → IsUnit (x : ZMod m) := fun x a b => (ZMod.isUnit_iff_coprime x m).2 (c x a b)
  refine fun j hj => ⟨?_, fun l hl ne => ?_⟩
  · have := (u (s + (j + 1)) (by omega) (by omega)).neg
    convert this using 1; push_cast; ring
  · rcases Nat.lt_or_gt_of_ne ne with c | c
    · have := u (j - l) (by omega) (by omega)
      convert this using 1; rw [Nat.cast_sub c.le]; push_cast; ring
    · have := (u (l - j) (by omega) (by omega)).neg
      convert this using 1; rw [Nat.cast_sub c.le]; push_cast; ring
theorem apartQ {s : ℕ} (hs : s ≤ 32) : Apart pointQ (-(s : ℕ)) p.n.val := by
  have := h.sizes
  refine apart_cast fun x a b => Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 fun d => ?_)
  have := Nat.le_of_dvd a d; unfold q at this; omega
theorem apartP : Apart pointP 0 p.n.val := by
  have := h.sizes
  have := apart_cast (m := P) (n := p.n.val) (s := 0) fun x a b =>
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Large.fields_holds.1).2 fun d => by
      have := Nat.le_of_dvd a d; rw [P_eq] at this; omega)
  rwa [Nat.cast_zero, neg_zero] at this
theorem apartSix : Apart (inSix <| pointP ·) 0 p.n.val := fun j hj =>
  ⟨by simpa [inSix] using ((apartP h j hj).1.map (AdjoinRoot.of (X ^ 6 - C 31 : Fp[X]))),
    fun l hl ne => by simpa [inSix] using (((apartP h j hj).2 l hl ne).map (AdjoinRoot.of (X ^ 6 - C 31 : Fp[X])))⟩
theorem apartM : Apart (pointM (M₀ p)) 0 p.n.val := by
  have := h.sizes
  have := apart_cast (m := M₀ p) (n := p.n.val) (s := 0) fun x a b => by
    have b : x ≤ 25 := by omega
    rcases primes_mem p with e | e <;> rw [e.2.2] <;> interval_cases x <;> decide
  rwa [Nat.cast_zero, neg_zero] at this
end

theorem forms_holds : Forms := by
  refine ⟨fun R _ π z n hx _ => ⟨fun d S y v hS hd h => h.interp hx hS hd, fun aes all k title φ owner h e => ?_⟩, fun p h =>
    ⟨fun s hs => ⟨apartE h hs, apartG h hs⟩, fun s hs => apartQ h hs, apartP h, apartSix h, apartM h⟩⟩
  subst e
  exact ⟨form_shares aes title φ owner h hx, fun l hl e => e ▸ total_own aes title φ h hl⟩

/-! ## Pads -/
/-- Pads that each pair of members adds once and takes away once. -/
theorem cancel {R : Type} [CommRing R] (S : ℕ) (π : ℕ → ℕ → R) (sym : ∀ j ∈ members S, ∀ l ∈ members S, π j l = π l j) :
    ∑ j ∈ members S, (((rising S).filter (· ≠ j)).map fun l => signed (decide (j < l)) (π j l)).sum = 0 := by
  have e : ∀ j ∈ members S, (((rising S).filter (· ≠ j)).map fun l => signed (decide (j < l)) (π j l)).sum =
      ∑ l ∈ members S, ((if j < l then π j l else 0) - if l < j then π l j else 0) := fun j hj => by
    rw [← List.sum_toFinset _ ((rising_nodup S).filter _), List.toFinset_filter, rising_toFinset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← sym j hj l hl]
    rcases lt_trichotomy j l with c | c | c
    · simp [signed, c, c.ne', c.not_gt]
    · simp [c]
    · simp [signed, c, c.ne, c.not_gt]
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j l => if l < j then π l j else 0), sub_self]
theorem signed_K (b : Bool) (x : K) : signed b x = x := by cases b <;> simp [signed, CharTwo.neg_eq]

/-- Whole pieces from the key of a stream. -/
def kAt (aes : Cipher) (form : seed_engine.keys.Long) (block : ℕ) (κ : Bytes) : K := kOf (read (longTape aes form κ) (16 * block) 32)
def eightAt (aes : Cipher) (form : seed_engine.keys.Long) (κ : Bytes) (m s : ℕ) : ℕ :=
  if number (read (longTape aes form κ) (4 * s) 8) < Large.room m then number (read (longTape aes form κ) (4 * s) 8)
  else spareUnder aes form κ s (Large.room m)
def sixAt (aes : Cipher) (form : seed_engine.keys.Long) (block : ℕ) (κ : Bytes) : Six :=
  Large.sixFrom ((List.range 6).map fun c => eightAt aes form κ P (4 * block + 2 * c) % P)
theorem eight_eq (σ : Source) (m a s : ℕ) : σ.eight m a s = eightAt σ.aes σ.keys.terms.long (pieceKey σ.keys σ.title a) m s := by
  unfold Source.eight eightAt Source.tape pieceTape
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl
theorem pieceK_eq (σ : Source) (block : ℕ) : σ.pieceK block = fun a => kAt σ.aes σ.keys.terms.long block (pieceKey σ.keys σ.title a) := by
  funext a; simp only [Source.pieceK, Source.tape, pieceTape, kAt]
theorem pieceSix_eq (σ : Source) (block : ℕ) : σ.pieceSix block = fun a => sixAt σ.aes σ.keys.terms.long block (pieceKey σ.keys σ.title a) := by
  funext a; simp only [Source.pieceSix, Source.value, eight_eq, sixAt]

namespace Team
variable {g all S s d o} (h : Team g all S s d o)
include h
theorem n_eq : all.terms.n.val = g.profile.n.val := by rw [h.row.2.1]
theorem f_eq : all.terms.f.val = g.profile.f.val := by rw [h.row.2.2.1]
theorem lt {j : ℕ} (hj : j ∈ members S) : j < g.profile.n.val := member_lt h.signers.2 hj
theorem card : (members S).card = 2 * g.profile.f.val + 1 := by rw [← rising_length, h.signers.1, h.row.1.sizes.2.2.1]
theorem terms {j : ℕ} (hj : j ∈ members S) : (s j).keys.terms = all.terms := (h.keys.held j (h.n_eq ▸ h.lt hj)).2.1
theorem sub : members S ⊆ members (2 ^ all.terms.n.val - 1) := fun j hj => by
  have := h.lt hj; have := h.row.1.sizes
  rw [mem_members, Nat.testBit_two_pow_sub_one, h.n_eq]; simp; omega
/-- Sums of weighted points of degree 2f or less. -/
theorem value {R : Type} [CommRing R] {π : ℕ → R} {z b : R} {e : ℕ} {y v} (hx : Apart π b g.profile.n.val) (he : e ≤ 2 * g.profile.f.val)
    (hy : Shares π z e S y v) : ∑ j ∈ members S, weight π z S j * y j = v := hy.interp hx h.signers.2 (by rw [h.card]; omega)
theorem bare {j : ℕ} (hj : j ∈ members S) : Bare (s j).share.group.profile := (h.own j hj).1 ▸ h.row.1.bare
/-- The stream of pads between j and l. -/
def pad (_ : Team g all S s d o) (use i j l : ℕ) : Tape := prf (layerKeys (s j).keys (bytes g.kid.val))[l]! "frazil/pad"
  (bytes g.kid.val ++ d ++ le 1 use ++ le 1 i ++ le 1 (min j l) ++ le 1 (max j l))
theorem pads_eq {j : ℕ} (hj : j ∈ members S) (use i : ℕ) :
    (o j).pads (s j) use i = ((rising S).filter (· ≠ j)).map fun l => (h.pad use i j l, decide (j < l)) := by
  obtain ⟨a, b, c, e⟩ := h.own j hj
  simp only [Opened.pads, pad, a, b, c, e]
theorem layer_symm (kid : Bytes) {j l : ℕ} (hj : j < g.profile.n.val) (hl : l < g.profile.n.val) :
    (layerKeys (s j).keys kid)[l]! = (layerKeys (s l).keys kid)[j]! := by
  rw [← h.n_eq] at hj hl
  obtain ⟨f1, t1, n1, m1, -⟩ := h.keys.held j hj
  obtain ⟨f2, t2, n2, m2, -⟩ := h.keys.held l hl
  have p := h.keys.pairs j hj l hl
  by_cases c : j = l
  · rw [c]
  simp only [layerKeys, t1, t2, m1, m2, tape_plain f1.plain, tape_plain f2.plain, padTape, n1, n2, p, pairTape, hj, hl, List.length_map, List.length_range, getElem!_pos,
    List.getElem_map, List.getElem_range, if_neg c, if_neg (Ne.symm c), min_comm j l, max_comm j l]
theorem pad_symm (use i : ℕ) {j l : ℕ} (hj : j ∈ members S) (hl : l ∈ members S) : h.pad use i j l = h.pad use i l j := by
  simp only [pad, h.layer_symm _ (h.lt hj) (h.lt hl), min_comm j l, max_comm j l]
variable (aes : Cipher) (rid : Bytes)
/-- Whole values are shared, and their owners hold them. -/
theorem sharesK (block owner : ℕ) {slot : ℕ} (hs : slot < g.profile.slots.val) :
    Shares (pointE (deg g.profile)) (slotK g.profile slot) g.profile.f.val S (fun j => (ofBatch aes (s j).keys rid).pointK block slot owner)
      ((ofBatch aes all rid).ownK block owner) := by
  have := (form_shares aes (digest "frazil/pieces" rid) (kAt aes all.terms.long block) owner h.keys
    (h.n_eq ▸ apartE h.row.1 hs)).subset h.sub
  rw [h.f_eq] at this
  refine this.congr (fun j hj => ?_) (by rw [Source.ownK, pieceK_eq, ofBatch])
  rw [Source.pointK, Source.overK, unsigned (h.keys.held j (h.n_eq ▸ h.lt hj)).1, pieceK_eq, Source.deg, ofBatch]
  simp only [h.terms hj, h.row.2.deg, h.row.2.slot]
theorem ownK (block : ℕ) {l : ℕ} (hl : l ∈ members S) :
    (ofBatch aes (s l).keys rid).ownK block (2 ^ l) = (ofBatch aes all rid).ownK block (2 ^ l) := by
  rw [Source.ownK, Source.ownK, pieceK_eq, pieceK_eq, ofBatch, ofBatch]
  simp only [h.terms hl]
  exact total_own aes _ (kAt aes all.terms.long block) h.keys (h.n_eq ▸ h.lt hl)
theorem sharesSix (block owner : ℕ) :
    Shares (inSix <| pointP ·) 0 g.profile.f.val S (fun j => (ofBatch aes (s j).keys rid).pointSix block owner)
      ((ofBatch aes all rid).ownSix block owner) := by
  have := (form_shares aes (digest "frazil/pieces" rid) (sixAt aes all.terms.long block) owner h.keys
    (h.n_eq ▸ apartSix h.row.1)).subset h.sub
  rw [h.f_eq] at this
  refine this.congr (fun j hj => ?_) (by rw [Source.ownSix, pieceSix_eq, ofBatch])
  rw [Source.pointSix, Source.overSix, unsigned (h.keys.held j (h.n_eq ▸ h.lt hj)).1, pieceSix_eq, ofBatch]
  simp only [h.terms hj]
theorem ownSix (block : ℕ) {l : ℕ} (hl : l ∈ members S) :
    (ofBatch aes (s l).keys rid).ownSix block (2 ^ l) = (ofBatch aes all rid).ownSix block (2 ^ l) := by
  rw [Source.ownSix, Source.ownSix, pieceSix_eq, pieceSix_eq, ofBatch, ofBatch]
  simp only [h.terms hl]
  exact total_own aes _ (sixAt aes all.terms.long block) h.keys (h.n_eq ▸ h.lt hl)
end Team

end Refine.Frazil.Honest
