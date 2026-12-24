import MoulinHelped.Adaptive.Proof.PackedLift
import MoulinHelped.Adaptive.Proof.PatchTailDefs
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawAll
/-! # The move of the deals in a packed batch -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Packed
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G} {δ : Bool → Vals}

/-- The move of the points of deal b, at the point e. -/
def bendK (D : Finset (Party G)) (j : Party G) (t : Task G) (δ : Bool → Vals) (b : Bool) (e : ℕ) : Vals :=
  @moveAt (Bad.of D) G t δ b e - @moveAt (Bad.of (insert j D)) G t δ b e
theorem Due.packed (H : Due D j X) (hp : X.d.task.slots ≠ 0) : letI := Bad.of D; X.Packed :=
  letI := Bad.of D; H.ended.resolve_left fun e => hp e.fits.plain
theorem Due.known (H : Due D j X) (hp : X.d.task.slots ≠ 0) : letI := Bad.of D; X.Known :=
  letI := Bad.of D
  have hX := H.packed hp
  have sh := Packed.shapes G _ hX.ok _ (Scene.test3 hX)
  ⟨sizes G _ hX.ok, sh, lists sh, fun V => (Prog.splits G _ hX.ok _ V sh).1⟩
theorem Due.okP (H : Due D j X) (hp : X.d.task.slots ≠ 0) : @Packed.Ok (Bad.of (insert j D)) G X.d.task := @Packed.Ok.mk (Bad.of (insert j D)) G _ H.okE H.ok hp
theorem bendK_true (t : Task G) (i : Party G) : bendK D j t δ true (G.point i) =
    (zeroOn D t.committee i - zeroOn (insert j D) t.committee i) • cut (count t true) (δ true) := by
  rw [bendK, @Redraw.moveAt_true (Bad.of D), @Redraw.moveAt_true (Bad.of (insert j D)), sub_smul]; rfl
theorem bendK_false (t : Task G) (h0 : δ false = 0) (e : ℕ) : bendK D j t δ false e = 0 := by
  funext n; simp [bendK, moveAt, h0, cut]
/-- The messages of a packed batch, round by round. -/
theorem speech_packed (H : Due D j X) (hp : X.d.task.slots ≠ 0) (T : Table G) (e : Party G → Fin 64 → Pair) (i : Party G) (n : ℕ) :
    speech D X.crew X.d T e i n = (sentAt X.d.task X.d.reply i (if n ≤ 18 then n else 1)).body (holds D X.crew X.d T e i) := by
  let := Bad.of D
  unfold speech
  rw [← H.plan.1, (H.packed hp).sent i, List.getElem?_map]
  by_cases h0 : n = 0
  · subst h0; rfl
  split_ifs with h18
  · rw [List.getElem?_range' (by omega), show 1 + 1 * (n - 1) = n by omega]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
theorem speech_at (H : Due D j X) (hp : X.d.task.slots ≠ 0) (T : Table G) (e : Party G → Fin 64 → Pair) (i : Party G) (n : ℕ) :
    speech D X.crew X.d T e i n = (sentAt X.d.task X.d.reply i n).body (holds D X.crew X.d T e i) := by
  let := Bad.of D
  rw [speech_packed H hp]
  split_ifs with h18
  · rfl
  · rw [sentAt_lock (n := n) (by omega)]; rfl
theorem carriers_sub (hp : X.d.task.slots ≠ 0) : carriers D j X.d ⊆ X.d.task.parties \ insert j D := fun i hi => by
  simp only [carriers, if_neg hp] at hi
  exact (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hi))
theorem Due.setting (H : Due D j X) (hp : X.d.task.slots ≠ 0) : letI := Bad.of D; Setting X.d.task (carriers D j X.d) X.crew := by
  let := Bad.of D
  refine ⟨(H.packed hp).ok, (H.known hp).sized, ?_, ?_, H.keyed⟩
  · rw [corrupt_of]; exact (carriers_sub hp).trans (sdiff_subset_sdiff subset_rfl (subset_insert _ _))
  · have h1 := card_sdiff_add_card_inter X.d.task.parties (insert j D)
    have h2 := @corrupt_le (Bad.of (insert j D)) G _ H.okE H.ok
    rw [corrupt_of] at h2
    simp only [carriers, if_neg hp]
    rw [List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, length_sort]
    unfold Packed.width; omega
theorem within_quiet (d : Transcript G) (Z : Table G) : @Packed.Quiet (Bad.of D) G (within D d Z) := fun i c hc => by
  rw [corrupt_of] at hc
  exact ⟨if_neg fun x => (mem_sdiff.1 x.2).2 hc, if_neg fun x => (mem_sdiff.1 x.1).2 hc⟩
theorem within_lifts {d : Transcript G} {K : Finset (Party G)} (hK : K ⊆ d.task.parties \ D) {Z : Table G} {u : Use} {R : ℕ → Vals}
    (hZ : ∀ i c g, c ≠ i → nth (Z i c u) g = @coverCurve (Bad.of D) G d.task K R i g (G.point c))
    (h0 : ∀ c ∈ d.task.parties ∩ D, R (G.point c) = 0) : @Lifts (Bad.of D) G d.task K (within D d Z) u R := fun i hi c hc hci g => by
  let := Bad.of D
  unfold within
  split_ifs with x
  · exact hZ i c g hci
  rw [show (0 : PairStreams) u = 0 from rfl, nth_zero', coverCurve]
  split_ifs with hi'
  · have : R (G.point c) = 0 := h0 c (mem_inter.2 ⟨hc, by_contra fun y => x ⟨hK hi', mem_sdiff.2 ⟨hc, y⟩⟩⟩)
    rw [cut_pair, coverMove, this, map_zero, ite_self]
  · rfl
/-- The move of the points before the cut to the size of the deal. -/
def rawBend (D : Finset (Party G)) (j : Party G) (t : Task G) (δ : Bool → Vals) (b : Bool) (e : ℕ) : Vals :=
  @raw (Bad.of D) G t δ b e - @raw (Bad.of (insert j D)) G t δ b e
theorem bendK_eq (t : Task G) (b : Bool) (e : ℕ) : bendK D j t δ b e = cut (count t b) (rawBend D j t δ b e) :=
  ((cutL _).map_sub _ _).symm
variable (H : Due D j X) (hp : X.d.task.slots ≠ 0)
include H hp
theorem rawBend_deg (b : Bool) : Deg (degree X.d.task b) (rawBend D j X.d.task δ b) :=
  ((@raw_deg (Bad.of D) G _ H.okD (@Scene.Packed.ok (Bad.of D) G X (H.packed hp)) δ b).sub
    (@raw_deg (Bad.of (insert j D)) G _ H.okE (H.okP hp) δ b)).of_eq fun _ => rfl
omit hp in
theorem rawBend_fallen (b : Bool) {c : Party G} (hc : c ∈ G.members X.d.task.committee ∩ D) : rawBend D j X.d.task δ b (G.point c) = 0 := by
  rw [rawBend, @raw_corrupt (Bad.of D) G _ H.okD δ b c (by rwa [corrupt_of]), @raw_corrupt (Bad.of (insert j D)) G _ H.okE δ b c
    (by rw [corrupt_of]; exact inter_subset_inter_left (subset_insert _ _) hc), sub_zero]
theorem rawBend_slot (b : Bool) (s : ℕ) (hs : s = 0 ∨ b = false ∧ s < X.d.task.slots) : rawBend D j X.d.task δ b (slotAt s) = 0 := by
  cases b
  · have lt : s < X.d.task.slots := by rcases hs with rfl | hs; exacts [Nat.pos_of_ne_zero hp, hs.2]
    rw [rawBend, @raw_slot (Bad.of D) G _ H.okD (@Scene.Packed.ok (Bad.of D) G X (H.packed hp)) δ s lt,
      @raw_slot (Bad.of (insert j D)) G _ H.okE (H.okP hp) δ s lt, sub_self]
  · obtain rfl : s = 0 := by simpa using hs
    rw [rawBend, show slotAt 0 = 0 from rfl, @raw_zero (Bad.of D), @raw_zero (Bad.of (insert j D)), sub_self]
theorem shift_lifts (b : Bool) :
    @Lifts (Bad.of D) G X.d.task (carriers D j X.d) (shift D j X.d δ) (.point b) (rawBend D j X.d.task δ b) := by
  let := Bad.of D
  refine within_lifts ((carriers_sub hp).trans (sdiff_subset_sdiff subset_rfl (subset_insert _ _))) (fun i c g hci => ?_)
    fun c hc => rawBend_fallen H b (inter_subset_inter_right H.ok.1 hc)
  simp only [shiftAt, if_neg hp, Pi.sub_apply]
  rw [sub_eq_add_neg, nth_add', nth_neg', @nth_shift_point (Bad.of D), @nth_shift_point (Bad.of (insert j D)), coverCurve]
  by_cases hi : i ∈ carriers D j X.d
  · simp only [hi, hci, ne_eq, not_false_eq_true, and_self, if_true, cut_pair, dealMove, coverMove, rawBend, map_sub]
    split_ifs
    · exact (sub_eq_add_neg _ _).symm
    · simp
  · simp [hi]
/-- The move keeps each entry of the deal, and bends the points. -/
theorem shift_points (T : Table G) (δ : Bool → Vals) (e : Party G → Fin 64 → Pair) {i : Party G}
    (hi : i ∈ X.d.task.parties \ D) (b : Bool) :
    entry X.d.task i (holds D X.crew X.d (T + shift D j X.d δ) e i) b = entry X.d.task i (holds D X.crew X.d T e i) b ∧
    (i ∈ dealtTo X.d.task b → points X.d.task i (holds D X.crew X.d (T + shift D j X.d δ) e i) b =
      points X.d.task i (holds D X.crew X.d T e i) b + bendK D j X.d.task δ b (G.point i)) := by
  let := Bad.of D
  have hi' : i ∈ X.d.task.parties \ G.corrupt := by rwa [corrupt_of]
  rw [bendK_eq]
  exact ⟨entry_lift (H.setting hp) (within_quiet _ _) T hi' (rawBend_deg H hp b) (shift_lifts H hp b),
    points_lift (H.setting hp) (within_quiet _ _) T hi' (rawBend_deg H hp b) (shift_lifts H hp b)⟩
end MoulinHelped.Adaptive.Patch
