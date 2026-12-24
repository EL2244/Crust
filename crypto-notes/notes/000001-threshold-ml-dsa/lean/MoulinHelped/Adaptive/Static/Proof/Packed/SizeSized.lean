-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.SizeSized`.
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeBounds
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeCheck
open MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset
open MoulinMajority.Check (le_per_mul)
variable {G : Setup} {t : Task G}

theorem Facts.products (F : Facts t) : 0 < (plan t).products ∧ (plan t).products ≤ 3751936 := by
  have hB := F.B_le; have hT := F.T_le; have hc := F.c_le; have hK := F.K32
  show 0 < max _ _ ∧ max _ _ ≤ 3751936
  constructor
  · exact lt_max_of_lt_left (by omega)
  · exact max_le (by omega) (by omega)

theorem Facts.seats (F : Facts t) : 1 ≤ t.f ∧ 2 ≤ t.slots ∧ t.slots ≤ 63 ∧ 2 * deg t + 1 ≤ #t.parties ∧ #t.parties ≤ 128 ∧
    2 * t.f + 1 ≤ #t.holders ∧ t.holders ⊆ t.parties ∧ t.dealers.toFinset ⊆ t.holders ∧ t.rounders ⊆ t.dealers.toFinset ∧
    t.receivers = ∅ := ⟨F.f1, F.k2, F.k63, F.old, F.old128, F.keep, F.keepOld, F.dealers, F.rounders, F.new⟩
theorem Facts.units (F : Facts t) : 256 ≤ polysPerUnit t * t.slots ∧ polysPerUnit t * t.slots < 256 + t.slots ∧ 1 ≤ attemptGroups t ∧ attemptGroups t ≤ 16 ∧
    t.attempts ≤ t.slots * attemptGroups t ∧ 4 ≤ t.audits ∧ t.candidates ≤ 40 :=
  ⟨F.c_k.1, F.c_k.2, F.T_le.1, F.T_le.2, F.T_k.1, F.cands_le.2.1, F.cands_le.1⟩

theorem Facts.rests (F : Facts t) :
    rest t false = polysPerUnit t * (width t * ceilDiv (11 * t.attempts) (width t)) ∧ 11 * t.attempts ≤ width t * ceilDiv (11 * t.attempts) (width t) ∧
    width t * ceilDiv (11 * t.attempts) (width t) ≤ 479 ∧
    rest t true = t.slots * (width t * tied t) ∧ 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t ≤ width t * tied t ∧
    width t * tied t ≤ 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t + 127 := by
  have hw := F.width_le; have hK := F.K32
  refine ⟨by simp only [rest, mixing, if_false, Bool.false_eq_true]; ring, le_per_mul _ _ (by omega), ?_,
    by simp only [rest, if_true]; ring, le_per_mul _ _ (by omega), ?_⟩
  · have := mul_per_le (11 * t.attempts) (width t); omega
  · have := mul_per_le (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (width t); unfold tied; omega

theorem Facts.prods (F : Facts t) : t.slots * (polysPerUnit t * (width t * ceilDiv (11 * t.attempts) (width t))) ≤ 318 * 479 ∧
    t.slots * polysPerVector t ≤ 11 * 32 * 318 ∧ t.slots * attemptGroups t ≤ 94 ∧ polysPerUnit t * (width t * ceilDiv (11 * t.attempts) (width t)) ≤ 128 * 479 ∧
    t.slots * (11 * polysPerUnit t * t.candidates) ≤ 11 * 318 * 40 ∧ 2816 * t.candidates ≤ t.slots * (11 * polysPerUnit t * t.candidates) := by
  obtain ⟨-, -, hR, -, -, -⟩ := F.rests
  have hck := F.c_k; have hk := F.k63; have hK := F.K32; have hC := F.cands_le.1; have hT := F.T_k
  have hX : polysPerUnit t * t.slots ≤ 318 := by omega
  refine ⟨?_, ?_, by omega, Nat.mul_le_mul F.c_le hR, ?_, ?_⟩
  · calc t.slots * (polysPerUnit t * (width t * ceilDiv (11 * t.attempts) (width t))) = (polysPerUnit t * t.slots) * (width t * ceilDiv (11 * t.attempts) (width t)) := by ring
      _ ≤ 318 * 479 := Nat.mul_le_mul hX hR
  · calc t.slots * polysPerVector t = 11 * t.attempts * (polysPerUnit t * t.slots) := by unfold polysPerVector; ring
      _ ≤ 11 * 32 * 318 := Nat.mul_le_mul (by omega) hX
  · calc t.slots * (11 * polysPerUnit t * t.candidates) = 11 * (polysPerUnit t * t.slots) * t.candidates := by ring
      _ ≤ 11 * 318 * 40 := Nat.mul_le_mul (by omega) hC
  · calc 2816 * t.candidates = 11 * 256 * t.candidates := by ring
      _ ≤ 11 * (polysPerUnit t * t.slots) * t.candidates := Nat.mul_le_mul (by omega) le_rfl
      _ = t.slots * (11 * polysPerUnit t * t.candidates) := by ring

theorem Facts.counts (F : Facts t) : t.slots * (count t false).1 ≤ 2 ^ 22 ∧ (count t true).1 ≤ 2 ^ 21 ∧
    (count t true).2 ≤ (count t true).1 ∧ (count t true).2 ≤ 2 ^ 18 ∧ (count t false).1 ≤ 2 ^ 21 ∧ coverDealings t ≤ 2 ^ 21 ∧
    ∀ b, place t b 11 ≤ 2 ^ 22 := by
  obtain ⟨rf, -, hR, rt, ht1, ht2⟩ := F.rests
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := F.prods
  have hB := F.B_le; have hT := F.T_le; have hc := F.c_le; have hK := F.K32; have hk := F.k2; have hC := F.cands_le.1
  have hw := F.width_le; have hk63 := F.k63
  obtain ⟨-, -, -, hsum⟩ := Plan.rounds_ok (plan t) F.products.1 F.products.2
  have cf : (count t false).1 = rest t false + (25 * polysPerVector t + 2693 * attemptGroups t) + 24 := by simp [count]
  have ct : (count t true).1 = rest t true + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 + t.macCount.1 := by simp [count]
  have ct2 : (count t true).2 = 2816 * t.candidates + t.macCount.2 + 32 := by simp [count]
  have hg := F.guards
  have kcf : t.slots * (count t false).1 ≤ 3205400 := by
    rw [cf, rf]
    have : t.slots * (polysPerUnit t * (width t * ceilDiv (11 * t.attempts) (width t)) + (25 * polysPerVector t + 2693 * attemptGroups t) + 24) =
      t.slots * (polysPerUnit t * (width t * ceilDiv (11 * t.attempts) (width t))) + 25 * (t.slots * polysPerVector t) + 2693 * (t.slots * attemptGroups t) + 24 * t.slots := by ring
    rw [this]; omega
  have krt : rest t true ≤ 170669 := by
    rw [rt]
    have : t.slots * (width t * tied t) ≤ t.slots * (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t + 127) := Nat.mul_le_mul_left _ ht2
    have e : t.slots * (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t + 127) = t.slots * (11 * polysPerUnit t * t.candidates) + 242 * (t.slots * attemptGroups t) + 127 * t.slots := by ring
    have := F.k63
    omega
  have krt' : t.slots * (11 * polysPerUnit t * t.candidates) ≤ rest t true := by
    rw [rt]; exact Nat.mul_le_mul_left _ (by omega)
  have cov : coverDealings t ≤ 1274768 := by
    unfold coverDealings mixing
    have h1 : ceilDiv (11 * t.attempts) (width t) ≤ 11 * t.attempts := per_le_self _ _ (by omega)
    have h2 : tied t ≤ 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t := per_le_self _ _ (by omega)
    have h3 : ceilDiv (start t 12) (width t) ≤ start t 12 := per_le_self _ _ (by omega)
    have h4 : polysPerUnit t * ceilDiv (11 * t.attempts) (width t) ≤ 128 * 352 := Nat.mul_le_mul hc (by omega)
    have h5 : 11 * polysPerUnit t * t.candidates ≤ 11 * 128 * 40 := Nat.mul_le_mul (by omega) hC
    have hs := start_12 t
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun b => ?_⟩
  cases b
  · rw [place_false_11, cf, rf]; omega
  · rw [place_true_11]; omega

theorem Facts.claims (F : Facts t) : 2 * roots t + ∑ n ∈ Icc 4 11, openedIn t n + 256 * t.attempts + t.slots ≤ 2 ^ 22 := by
  have hB := F.B_le; have hT := F.T_le; have hK := F.K32; have hk := F.k63
  rw [show Icc 4 11 = {4, 5, 6, 7, 8, 9, 10, 11} by decide]
  simp [roots]
  omega

theorem sized (h : Ok t) : Sized t := by
  have F := h.facts
  exact ⟨F.seats, F.units, F.counts, Plan.rounds_ok (plan t) F.products.1 F.products.2, F.claims⟩
end MoulinHelped.Adaptive.Packed
