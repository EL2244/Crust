import ExactSeeds.SlotBatch.Proof.RedrawNonce
/-! # Digit lines in the written draw -/
noncomputable section
namespace ExactSeeds.SlotBatch.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.SlotBatch.Batch
open Common hiding shown law
open LowerBounds.Exact (law law_bind law_pure)
open ExactSeeds.Proof.Batch (Scaled scaled_given scaled_point scaled_unif_point scaled_lines scaled_sub scaled_uses withTop_eq
  shown_range withShown_eq nonce_back digit_iff)
open scoped BigOperators ENNReal
variable {N : ℕ} {G : Program N} (s : Start G)

theorem seatOf_iff (o : Opened) {x : Use × ℕ} {z : Use × ℕ × ℕ} :
    seatOf s o x = some z ↔ digitAt G s.r o.digit z.1 z.2.1 z.2.2 = some x := by
  refine (find_iff (p := fun z : Use × ℕ × ℕ => digitAt G s.r o.digit z.1 z.2.1 z.2.2 = some x) fun a b h h' =>
    digitAt_once h h').trans (and_iff_right_of_imp fun h => ?_)
  obtain ⟨⟨P, b⟩, i, j⟩ := z
  obtain ⟨hi, hj, -⟩ := digitAt_some h
  simp only [seats, List.mem_flatMap, List.mem_product, List.mem_singleton, List.mem_range]
  exact ⟨(P, b), by cases P <;> cases b <;> simp, rfl, hi, hj⟩

variable (ξ : Residues)
/-- The number of low digits of a line that stay hidden. -/
def low (d : Use → ℕ → Fp) (u : Use) (l : ℕ) : ℕ := hiddenBits G s.r (highOf G s.r fun u l => (d u l).val + 3) (u, l)
theorem shownOf_eq (d : Use → ℕ → Fp) {u l} (hl : l < G.digits s.r u) : shownOf G s.r d u l = shown (low s d u l) ((d u l).val + 3) :=
  if_pos hl
theorem low_congr {d d' : Use → ℕ → Fp} (h : digitAt G s.r (shownOf G s.r d) = digitAt G s.r (shownOf G s.r d')) :
    low s d = low s d' := by
  rw [shownOf, shownOf, digitAt_tops, digitAt_tops] at h
  funext u l
  simp only [low, hiddenBits, h]
/-- The residue `x` shows what line `l` showed, and it gives the sum that opened at the place that the line serves. -/
def DigitOn (y : ℕ → Fq) (u : Use) (l : ℕ) (x : Fp) : Prop :=
  shown (low s ξ.digit u l) (x.val + 3) = shown (low s ξ.digit u l) ((ξ.digit u l).val + 3) ∧
    ∀ w i j, digitAt G s.r (shownOf G s.r ξ.digit) w i j = some (u, l) →
      thetaBy s ξ.nonce ξ.digit w i j = some (placeAt s (openedBy s ξ) y w i j ^^^ (x.val + 3) % 2 ^ w.bits)

theorem scaled_digit (u : Use) (l : ℕ) : ∃ c, l < G.digits s.r u → ∀ y,
    Scaled (unif Fp) (DigitOn s ξ y u l) c (law (digitLine s (openedBy s ξ) y u l)) := by
  by_cases pin : ∃ w i j, digitAt G s.r (shownOf G s.r ξ.digit) w i j = some (u, l)
  · refine ⟨(Fintype.card Fp : ℝ≥0∞)⁻¹, fun hl y => ?_⟩
    obtain ⟨w, i, j, e⟩ := pin
    have bits : low s ξ.digit u l = w.bits := hiddenBits_at ((congrFun₃ (digitAt_tops s.r _) ..).symm.trans e)
    have top := (shownOf_eq s ξ.digit hl).trans (congrArg (shown · _) bits)
    obtain ⟨h, eh⟩ := Option.ne_none_iff_exists'.1 (digitAt_some e).2.2.2
    obtain ⟨θ, eθ, hθ⟩ : ∃ θ, thetaBy s ξ.nonce ξ.digit w i j = some θ ∧ θ < 2 ^ w.bits :=
      ⟨_, by rw [thetaBy, e, Option.map_some], ExactSeeds.Proof.num_lt _ _⟩
    have hp : placeAt s (openedBy s ξ) y w i j < 2 ^ w.bits := ExactSeeds.Proof.num_lt _ _
    obtain ⟨h1, h2⟩ := shown_range (bits_le w) (top.symm.trans eh)
    have line : digitLine (Q := Empty) (R := fun _ => Unit) s (openedBy s ξ) y u l =
        pure (2 ^ w.bits * h + (θ ^^^ placeAt s (openedBy s ξ) y w i j : ℕ) - 3 : Fp) := by
      rw [digitLine, (seatOf_iff s (openedBy s ξ) (z := (w, i, j))).2 e, show (openedBy s ξ).digit u l = some h from eh]
      dsimp only
      rw [show (openedBy s ξ).theta w i j = some θ from eθ]
      rfl
    rw [line, law_pure]
    refine (scaled_unif_point _).congr fun x => ?_
    rw [digit_iff h1 h2 (Nat.xor_lt_two_pow hθ hp), DigitOn, bits, ← top, show shownOf G s.r ξ.digit u l = some h from eh]
    refine and_congr_right fun _ => ⟨fun c => ?_, fun c w' i' j' e' => ?_⟩
    · rw [Option.some.inj (eθ.symm.trans (c w i j e)), Nat.xor_comm (placeAt ..), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · cases digitAt_once e e'
      rw [c, eθ, Nat.xor_comm θ, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · refine ⟨(unif Fp).toOuterMeasure {x | shown 6 (x.val + 3) = shown 6 ((ξ.digit u l).val + 3)}, fun hl y => ?_⟩
    have bits : low s ξ.digit u l = 6 := dif_neg fun ⟨z, e⟩ => pin ⟨_, _, _, (congrFun₃ (digitAt_tops s.r _) ..).trans e⟩
    have e : digitLine (Q := Empty) (R := fun _ => Unit) s (openedBy s ξ) y u l = withShown 6 (shown 6 ((ξ.digit u l).val + 3)) := by
      rw [digitLine, Option.eq_none_iff_forall_ne_some.2 fun z c => pin ⟨_, _, _, (seatOf_iff s (openedBy s ξ)).1 c⟩,
        show (openedBy s ξ).digit u l = _ from shownOf_eq s ξ.digit hl, bits]
    rw [e, withShown_eq le_rfl]
    exact (scaled_given _ _).congr fun x => ⟨fun c => bits ▸ c.1, fun c => ⟨bits ▸ c, fun w i j h => (pin ⟨w, i, j, h⟩).elim⟩⟩
/-- With the same tops of nonce lines, residues of digit lines open the same exactly if each line fits. -/
theorem digit_event {y : ℕ → Fq} (hy : topOf G s.r y = topOf G s.r ξ.nonce) (d : Use → ℕ → Fp) :
    (shownOf G s.r d = shownOf G s.r ξ.digit ∧ thetaBy s y d = thetaBy s ξ.nonce ξ.digit) ↔
      ∀ u, ∀ l < G.digits s.r u, DigitOn s ξ y u l (d u l) := by
  have sum (a : shownOf G s.r d = shownOf G s.r ξ.digit) {w i j l} (e : digitAt G s.r (shownOf G s.r ξ.digit) w i j = some l) :
      thetaBy s y d w i j = some (placeAt s (openedBy s ξ) y w i j ^^^ ((d l.1 l.2).val + 3) % 2 ^ w.bits) := by
    rw [thetaBy, a, e, Option.map_some, num_plus _ (Nat.mod_lt _ (by positivity)), placeAt, nearAt_eq (o := openedBy s ξ) hy]
  refine ⟨fun ⟨a, b⟩ u l hl => ⟨?_, fun w i j e => b ▸ sum a e⟩, fun h => ?_⟩
  · have := congrFun₂ a u l
    rwa [shownOf_eq s d hl, shownOf_eq s _ hl, low_congr s (congrArg _ a)] at this
  · have same : low s d = low s ξ.digit := low_congr s (digitAt_congr fun u l hl => by
      rw [shownOf_eq s d hl, shownOf_eq s _ hl, ← (h u l hl).1, shown_ne, shown_ne])
    have a : shownOf G s.r d = shownOf G s.r ξ.digit := funext fun u => funext fun l => by
      by_cases hl : l < G.digits s.r u
      · rw [shownOf_eq s d hl, shownOf_eq s _ hl, same, (h u l hl).1]
      · exact (if_neg hl).trans (if_neg hl).symm
    refine ⟨a, funext fun u => funext fun i => funext fun j => ?_⟩
    cases e : digitAt G s.r (shownOf G s.r ξ.digit) u i j with
    | none => simp only [thetaBy, a, e, Option.map_none]
    | some l => exact (sum a e).trans ((h l.1 l.2 (digitAt_some e).2.2.1).2 u i j e).symm
end ExactSeeds.SlotBatch.Proof.Batch
