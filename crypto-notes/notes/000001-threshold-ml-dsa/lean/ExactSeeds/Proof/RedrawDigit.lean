import ExactSeeds.Proof.RedrawNonce
/-! # Digit lines at a spoil -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open LowerBounds.Exact (law law_pure)
open scoped BigOperators ENNReal
variable {N : ℕ} {G : Program N}

theorem digitAt_iff {r : BatchReq N} {sh : Use → ℕ → Option ℕ} {u : Use} {i j l : ℕ} : digitAt G r sh u i j = some l ↔
    i < made r u.1 ∧ j < (G.lay u.1).slots ∧ l < G.digits r u ∧ sh u l ≠ none ∧
      keptBefore (sh u · ≠ none) l = (G.lay u.1).slots * i + j := by
  unfold digitAt
  split_ifs with c
  · simp only [pick_iff, c.1, c.2, true_and]
  · exact ⟨nofun, fun h => (c ⟨h.1, h.2.1⟩).elim⟩
theorem digitAt_rank {r : BatchReq N} {sh : Use → ℕ → Option ℕ} {u : Use} {i j l : ℕ} (h : digitAt G r sh u i j = some l) :
    keptBefore (sh u · ≠ none) l / (G.lay u.1).slots = i ∧ keptBefore (sh u · ≠ none) l % (G.lay u.1).slots = j := by
  obtain ⟨-, hj, -, -, e⟩ := digitAt_iff.1 h
  rw [e, Nat.mul_add_div (G.lay u.1).pos, Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact ⟨rfl, rfl⟩

variable (s : Start G) {o : Opened} {v : Parts}
theorem digitLine_serves {Q : Type} {R : Q → Type} (y : ℕ → Fq) {u : Use} {i j l h θ : ℕ}
    (e : digitAt G s.r o.digit u i j = some l) (eh : o.digit u l = some h) (eθ : o.theta u i j = some θ) :
    (digitLine s o y u l : Prog Q R Fp) = pure (2 ^ u.bits * h + (θ ^^^ placeAt s o y u i j : ℕ) - 3 : Fp) := by
  simp only [digitLine, (digitAt_rank e).1, (digitAt_rank e).2, eh, eθ]
theorem digitLine_free {Q : Type} {R : Q → Type} (y : ℕ → Fq) {u : Use} {l : ℕ}
    (e : o.digit u l ≠ none → o.theta u (keptBefore (o.digit u · ≠ none) l / (G.lay u.1).slots)
      (keptBefore (o.digit u · ≠ none) l % (G.lay u.1).slots) = none) :
    (digitLine s o y u l : Prog Q R Fp) = withShown u.bits (o.digit u l) := by
  simp only [digitLine]
  split
  · rename_i a b
    rw [e (by rw [a]; nofun)] at b
    exact nomatch b
  · rfl

variable (ξ : Residues)
/-- The residue `x` shows what line `l` showed, and it gives the sum that opened at the slot that the line serves. -/
def DigitOn (y : ℕ → Fq) (u : Use) (l : ℕ) (x : Fp) : Prop :=
  shown u.bits (x.val + 3) = shown u.bits ((ξ.digit u l).val + 3) ∧
    ∀ i j, digitAt G s.r (shownOf G s.r ξ.digit) u i j = some l →
      thetaBy s ξ.nonce ξ.digit u i j = some (placeAt s (openedBy s ξ) y u i j ^^^ (x.val + 3) % 2 ^ u.bits)

theorem scaled_digit (u : Use) (l : ℕ) : ∃ c, l < G.digits s.r u → ∀ y,
    Scaled (unif Fp) (DigitOn s ξ y u l) c (law (digitLine s (openedBy s ξ) y u l)) := by
  have top (hl : l < G.digits s.r u) : shownOf G s.r ξ.digit u l = shown u.bits ((ξ.digit u l).val + 3) := if_pos hl
  by_cases pin : ∃ i j, digitAt G s.r (shownOf G s.r ξ.digit) u i j = some l
  · refine ⟨(Fintype.card Fp : ℝ≥0∞)⁻¹, fun hl y => ?_⟩
    obtain ⟨i, j, e⟩ := pin
    obtain ⟨h, eh⟩ := Option.ne_none_iff_exists'.1 (digitAt_some e).2.2.2
    obtain ⟨θ, eθ, hθ⟩ : ∃ θ, thetaBy s ξ.nonce ξ.digit u i j = some θ ∧ θ < 2 ^ u.bits :=
      ⟨_, by rw [thetaBy, e, Option.map_some], num_lt _ _⟩
    have hp : placeAt s (openedBy s ξ) y u i j < 2 ^ u.bits := num_lt _ _
    obtain ⟨h1, h2⟩ := shown_range (bits_le u) ((top hl).symm.trans eh)
    rw [digitLine_serves s (o := openedBy s ξ) y e eh eθ, law_pure]
    refine (scaled_unif_point _).congr fun x => ?_
    rw [digit_iff h1 h2 (Nat.xor_lt_two_pow hθ hp), DigitOn, ← top hl, eh]
    refine and_congr_right fun _ => ⟨fun c => ?_, fun c i' j' e' => ?_⟩
    · rw [Option.some.inj (eθ.symm.trans (c i j e)), Nat.xor_comm (placeAt ..), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · obtain rfl : i = i' := (digitAt_rank e).1.symm.trans (digitAt_rank e').1
      obtain rfl : j = j' := (digitAt_rank e).2.symm.trans (digitAt_rank e').2
      rw [c, eθ, Nat.xor_comm θ, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · refine ⟨(unif Fp).toOuterMeasure {x | shown u.bits (x.val + 3) = shown u.bits ((ξ.digit u l).val + 3)}, fun hl y => ?_⟩
    have e : digitLine (Q := Empty) (R := fun _ => Unit) s (openedBy s ξ) y u l =
        withShown u.bits (shown u.bits ((ξ.digit u l).val + 3)) := by
      rw [← top hl]
      refine digitLine_free s y fun h => Option.map_eq_none_iff.2 (Option.eq_none_iff_forall_ne_some.2 fun l' e' => pin ?_)
      obtain ⟨hi, hj, -⟩ := digitAt_iff.1 e'
      exact ⟨_, _, digitAt_iff.2 ⟨hi, hj, hl, h, (Nat.div_add_mod _ _).symm⟩⟩
    rw [e, withShown_eq (bits_le u)]
    exact (scaled_given _ _).congr fun x => ⟨fun c => c.1, fun c => ⟨c, fun i j h => (pin ⟨i, j, h⟩).elim⟩⟩
/-- With the same tops of nonce lines, residues of digit lines open the same exactly if each line fits. -/
theorem digit_event {y : ℕ → Fq} (hy : topOf G s.r y = topOf G s.r ξ.nonce) (d : Use → ℕ → Fp) :
    (shownOf G s.r d = shownOf G s.r ξ.digit ∧ thetaBy s y d = thetaBy s ξ.nonce ξ.digit) ↔
      ∀ u, ∀ l < G.digits s.r u, DigitOn s ξ y u l (d u l) := by
  have sum (a : shownOf G s.r d = shownOf G s.r ξ.digit) {u i j l} (e : digitAt G s.r (shownOf G s.r ξ.digit) u i j = some l) :
      thetaBy s y d u i j = some (placeAt s (openedBy s ξ) y u i j ^^^ ((d u l).val + 3) % 2 ^ u.bits) := by
    rw [thetaBy, a, e, Option.map_some, num_plus _ (Nat.mod_lt _ (by positivity)), placeAt, nearAt_eq (o := openedBy s ξ) hy]
  refine ⟨fun ⟨a, b⟩ u l hl => ⟨?_, fun i j e => b ▸ sum a e⟩, fun h => ?_⟩
  · simpa only [shownOf, if_pos hl] using congrFun (congrFun a u) l
  · have a : shownOf G s.r d = shownOf G s.r ξ.digit := funext fun u => funext fun l => by
      unfold shownOf
      split_ifs with hl
      exacts [(h u l hl).1, rfl]
    refine ⟨a, funext fun u => funext fun i => funext fun j => ?_⟩
    cases e : digitAt G s.r (shownOf G s.r ξ.digit) u i j with
    | none => simp only [thetaBy, a, e, Option.map_none]
    | some l => exact (sum a e).trans ((h u l (digitAt_some e).2.2.1).2 i j e).symm
end ExactSeeds.Proof.Batch
