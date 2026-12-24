-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ProgSplit`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgPlan
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
import MoulinMajority.Adaptive.Static.Proof.Programs.Fill
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Prog
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {V : Dealt}

def HoldFrom (t : Task G) (V : Dealt) (l : List SlotRelation) (n : ℕ) : Prop := ∀ j (h : j < l.length), ∀ s < t.slots,
  onPoints (read (atSlot t V s)) (l[j].pairs, l[j].l) = l[j].z s (atSlot t V s) + rightOf t V (n + j) s
def HoldAll (t : Task G) (V : Dealt) (l : List SlotRelation) : Prop := ∀ j (h : j < l.length), ∀ s < t.slots,
  onPoints (read (atSlot t V s)) (l[j].pairs, l[j].l) = l[j].z s (atSlot t V s)
theorem holdFrom_zip {l : List SlotRelation} {n : ℕ} : HoldFrom t V l n ↔ ∀ x ∈ l.zipIdx n, ∀ s < t.slots,
    onPoints (read (atSlot t V s)) (x.1.pairs, x.1.l) = x.1.z s (atSlot t V s) + rightOf t V x.2 s := by
  rw [List.forall_mem_zipIdx]; rfl
theorem holdFrom_append {l l' : List SlotRelation} {n : ℕ} : HoldFrom t V (l ++ l') n ↔ HoldFrom t V l n ∧ HoldFrom t V l' (n + l.length) := by
  simp only [holdFrom_zip, List.zipIdx_append, List.forall_mem_append]
theorem holdFrom_off {l : List SlotRelation} {n : ℕ}
    (h : n + l.length ≤ 2 * roots t + zeroed t 4 ∨ 2 * roots t + zeroed t 4 + polysPerVector t ≤ n) : HoldFrom t V l n ↔ HoldAll t V l :=
  forall₂_congr fun j hj => forall₂_congr fun s _ => by
    rw [show rightOf t V (n + j) s = 0 from if_neg (by omega), add_zero]
theorem holdAll_mem {l : List SlotRelation} : HoldAll t V l ↔ ∀ x ∈ l, ∀ s < t.slots,
    onPoints (read (atSlot t V s)) (x.pairs, x.l) = x.z s (atSlot t V s) :=
  (List.forall_mem_iff_forall_getElem (P := fun x : SlotRelation => ∀ s < t.slots,
    onPoints (read (atSlot t V s)) (x.pairs, x.l) = x.z s (atSlot t V s))).symm
theorem holdAll_append {l l' : List SlotRelation} : HoldAll t V (l ++ l') ↔ HoldAll t V l ∧ HoldAll t V l' := by
  simp only [holdAll_mem, List.forall_mem_append]
theorem truthAt_eq {n j : ℕ} (h : j < (claimsAt t n).length) (s : ℕ) : truthAt t V n j s = (claimsAt t n)[j].truth (atSlot t V s) := by
  rw [truthAt, List.getElem?_eq_getElem h]; rfl
theorem leadAt_eq {n p : ℕ} (h : p < (leading t (γ 3) n).length) (s : ℕ) : leadAt t γ V n p s =
    onPoints (read (atSlot t V s)) ((leading t (γ 3) n)[p].pairs, (leading t (γ 3) n)[p].l) := by
  rw [leadAt, List.getElem?_eq_getElem h]; rfl
theorem length_leading (r : Broadcast G) (n : ℕ) : (leading t r n).length = ahead t n := by simp [leading]

theorem hold_roots : HoldAll t V (checkedAt t γ 3) ↔ Rooted t V := by
  simp only [holdAll_mem, checkedAt, if_true, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h e he s hs
    have h1 := h _ ⟨e, he, .inl rfl⟩ s hs
    have h2 := h _ ⟨e, he, .inr rfl⟩ s hs
    exact ⟨by
      change (aAt t V e s - betaAt t V e s) * (aAt t V e s + betaAt t V e s) + 0 + 0 = 0 at h1
      linear_combination h1, by
      change deltaAt t V e s * betaAt t V e s + 0 + -1 = 0 at h2
      linear_combination h2⟩
  · rintro h x ⟨e, he, rfl | rfl⟩ s hs
    · change (aAt t V e s - betaAt t V e s) * (aAt t V e s + betaAt t V e s) + 0 + 0 = 0
      linear_combination (h e he s hs).1
    · change deltaAt t V e s * betaAt t V e s + 0 + -1 = 0
      linear_combination (h e he s hs).2
theorem hold_masked {n m : ℕ} (hm : (claimsAt t n).length = m) :
    HoldAll t V ((claimsAt t n).zipIdx.map fun y => ⟨y.1.pairs, y.1.v - out t n y.2, 0⟩) ↔
      ∀ j < m, ∀ s < t.slots, truthAt t V n j s = out t n j (atSlot t V s) := by
  subst hm
  simp only [holdAll_mem, List.forall_mem_map, List.forall_mem_zipIdx']
  refine forall₂_congr fun j hj => forall₂_congr fun s _ => ?_
  rw [truthAt_eq hj, onPoints_sub]
  exact sub_eq_zero
theorem hold_mixed : HoldFrom t V (leading t (γ 3) 5) (2 * roots t + zeroed t 4) ↔ ∀ p < polysPerVector t, ∀ s < t.slots, leadAt t γ V 5 p s =
    unmix (fun e => mixed t (p - p % polysPerUnit t + e % polysPerUnit t) (atSlot t V (e / polysPerUnit t))) (polysPerUnit t * s + p % polysPerUnit t) := by
  have hl : (leading t (γ 3) 5).length = polysPerVector t := length_leading _ _
  have key (p) (hp : p < (leading t (γ 3) 5).length) (s : ℕ) : (leading t (γ 3) 5)[p].z s (atSlot t V s) +
      rightOf t V (2 * roots t + zeroed t 4 + p) s =
      unmix (fun e => mixed t (p - p % polysPerUnit t + e % polysPerUnit t) (atSlot t V (e / polysPerUnit t))) (polysPerUnit t * s + p % polysPerUnit t) := by
    have z : (leading t (γ 3) 5)[p].z = 0 := by simp [leading]
    rw [z, rightOf, Nat.add_sub_cancel_left, if_pos ⟨Nat.le_add_right _ _, hl ▸ hp⟩]
    exact zero_add _
  exact ⟨fun h p hp s hs => by rw [leadAt_eq (hl ▸ hp), h p (hl ▸ hp) s hs, key],
    fun h p hp s hs => by rw [← leadAt_eq hp, h p (hl ▸ hp) s hs, key]⟩
theorem hold_nx : HoldAll t V (leading t (γ 3) 6) ↔ ∀ p < polysPerVector t, ∀ s < t.slots, leadAt t γ V 6 p s = nonceSlot t (γ 3) p s (atSlot t V s) := by
  have hl : (leading t (γ 3) 6).length = polysPerVector t := length_leading _ _
  have z (p) (hp : p < (leading t (γ 3) 6).length) : (leading t (γ 3) 6)[p].z = nonceSlot t (γ 3) p := by simp [leading]
  exact ⟨fun h p hp s hs => by rw [leadAt_eq (hl ▸ hp), h p (hl ▸ hp) s hs, z],
    fun h p hp s hs => by rw [← leadAt_eq hp, h p (hl ▸ hp) s hs, z]⟩
theorem hold_last (hm : (claimsAt t 11).length = 244 * attemptGroups t) : HoldAll t V (checkedAt t γ 11) ↔ Good t γ V ∧
    ∀ j < 242 * attemptGroups t, ∀ s < t.slots, truthAt t V 11 (2 * attemptGroups t + j) s = (got t γ s (2 * attemptGroups t + j)).2 (atSlot t V s) := by
  have e : HoldAll t V (checkedAt t γ 11) ↔ ∀ j < 244 * attemptGroups t, ∀ s < t.slots, truthAt t V 11 j s = (got t γ s j).2 (atSlot t V s) := by
    rw [← hm, show checkedAt t γ 11 = (claimsAt t 11).zipIdx.map fun y => ⟨y.1.pairs, y.1.v, fun s => (got t γ s y.2).2⟩ from rfl]
    simp only [holdAll_mem, List.forall_mem_map, List.forall_mem_zipIdx']
    exact forall₂_congr fun j hj => forall₂_congr fun s _ => by rw [truthAt_eq hj]; rfl
  have low (j) (hj : j < 2 * attemptGroups t) (s : ℕ) : (got t γ s j).2 (atSlot t V s) = (got t γ s j).1 := by
    simp only [got, if_pos hj, zero_add]
    exact mul_one _
  rw [e]
  refine ⟨fun h => ⟨fun j hj s hs => (h j (by omega) s hs).trans (low j hj s), fun j hj => h _ (by omega)⟩, fun h j hj s hs => ?_⟩
  by_cases lo : j < 2 * attemptGroups t
  · exact (h.1 j lo s hs).trans (low j lo s).symm
  · have := h.2 (j - 2 * attemptGroups t) (by omega) s hs
    rwa [show 2 * attemptGroups t + (j - 2 * attemptGroups t) = j by omega] at this

theorem splits : Splits := by
  intro G t _ γ V hs
  obtain ⟨-, l3, ln, -⟩ := hs.lengths
  have form (n) (h : 4 ≤ n) (h' : n < 11) : checkedAt t γ n = leading t (γ 3) n ++
      (claimsAt t n).zipIdx.map fun y => ⟨y.1.pairs, y.1.v - out t n y.2, 0⟩ := by
    rw [checkedAt, if_neg (by omega), if_pos h']; rfl
  have len (n) (h : 4 ≤ n) (h' : n < 11) : (claimsAt t n).length = zeroed t n := by
    have := ln n (by simp; omega)
    rw [form n h h', List.length_append, length_leading, List.length_map, List.length_zipIdx, openedIn, if_neg (by omega)] at this
    omega
  have len11 : (claimsAt t 11).length = 244 * attemptGroups t := by
    have := ln 11 (by simp)
    rwa [show checkedAt t γ 11 = (claimsAt t 11).zipIdx.map fun y => ⟨y.1.pairs, y.1.v, fun s => (got t γ s y.2).2⟩ from rfl,
      List.length_map, List.length_zipIdx, shown_11] at this
  have plain (n) (h : 4 ≤ n) (h' : n < 11) (h5 : n ≠ 5) (h6 : n ≠ 6) : HoldAll t V (checkedAt t γ n) ↔
      ∀ j < zeroed t n, ∀ s < t.slots, truthAt t V n j s = out t n j (atSlot t V s) := by
    have : leading t (γ 3) n = [] := List.eq_nil_of_length_eq_zero (by rw [length_leading, ahead, if_neg (by omega)])
    rw [form n h h', this, List.nil_append, hold_masked (len n h h')]
  have l4 := ln 4 (by simp)
  have l5 := ln 5 (by simp)
  have five : HoldFrom t V (checkedAt t γ 5) (2 * roots t + zeroed t 4) ↔ (∀ p < polysPerVector t, ∀ s < t.slots, leadAt t γ V 5 p s =
      unmix (fun e => mixed t (p - p % polysPerUnit t + e % polysPerUnit t) (atSlot t V (e / polysPerUnit t))) (polysPerUnit t * s + p % polysPerUnit t)) ∧
      ∀ j < zeroed t 5, ∀ s < t.slots, truthAt t V 5 j s = out t 5 j (atSlot t V s) := by
    rw [form 5 (by omega) (by omega), holdFrom_append, hold_mixed, holdFrom_off (.inr (by rw [length_leading]; exact le_rfl)),
      hold_masked (len 5 (by omega) (by omega))]
  have six : HoldAll t V (checkedAt t γ 6) ↔ (∀ p < polysPerVector t, ∀ s < t.slots, leadAt t γ V 6 p s = nonceSlot t (γ 3) p s (atSlot t V s)) ∧
      ∀ j < zeroed t 6, ∀ s < t.slots, truthAt t V 6 j s = out t 6 j (atSlot t V s) := by
    rw [form 6 (by omega) (by omega), holdAll_append, hold_nx, hold_masked (len 6 (by omega) (by omega))]
  have whole : checked t γ = checkedAt t γ 3 ++ (checkedAt t γ 4 ++ (checkedAt t γ 5 ++ (checkedAt t γ 6 ++ (checkedAt t γ 7 ++
      (checkedAt t γ 8 ++ (checkedAt t γ 9 ++ (checkedAt t γ 10 ++ checkedAt t γ 11))))))) := by
    simp [checked, List.range']
  have s4 : openedIn t 4 = zeroed t 4 := by simp
  have s5 : polysPerVector t ≤ openedIn t 5 := by simp
  rw [Met, ← holdFrom_zip, whole, holdFrom_append, holdFrom_append, holdFrom_append, l3, l4, l5, s4, Nat.zero_add,
    holdFrom_off (l := checkedAt t γ 3) (.inl (by omega)), holdFrom_off (l := checkedAt t γ 4) (.inl (by omega)),
    holdFrom_off (n := 2 * roots t + zeroed t 4 + openedIn t 5) (.inr (by omega)), five]
  simp only [holdAll_append]
  rw [hold_roots, six, hold_last len11, plain 4 (by omega) (by omega) (by omega) (by omega),
    plain 7 (by omega) (by omega) (by omega) (by omega), plain 8 (by omega) (by omega) (by omega) (by omega),
    plain 9 (by omega) (by omega) (by omega) (by omega), plain 10 (by omega) (by omega) (by omega) (by omega)]
  constructor
  · rintro ⟨⟨hr, h4, ⟨hm, h5⟩, ⟨hn, h6⟩, h7, h8, h9, h10, hg, ht⟩, hu⟩
    refine ⟨hr, ⟨fun n hn' => ?_, hm, hn, ht, hu⟩, hg⟩
    obtain ⟨lo, hi⟩ := mem_Icc.1 hn'
    interval_cases n <;> assumption
  · rintro ⟨hr, ⟨h, hm, hn, ht, hu⟩, hg⟩
    exact ⟨⟨hr, h 4 (by simp), ⟨hm, h 5 (by simp)⟩, ⟨hn, h 6 (by simp)⟩, h 7 (by simp), h 8 (by simp), h 9 (by simp),
      h 10 (by simp), hg, ht⟩, hu⟩
end MoulinMajority.Adaptive.Packed.Prog
