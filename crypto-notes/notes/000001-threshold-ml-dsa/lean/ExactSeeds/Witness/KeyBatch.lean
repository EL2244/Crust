import ExactSeeds.Proof.KeyBatchEnough
/-! # Witnesses and controls for key generation on values -/
noncomputable section
namespace ExactSeeds.Witness
open Classical ExactSeeds.Lines ExactSeeds.KeyBatch ExactSeeds.Proof
open Finset hiding fold
open Common hiding shown
open ExactSeeds.Proof.KeyBatch
variable {c g : ℕ}

/-! ## The premises can be met -/

/-- The numbers that lie `a` times `q` and `b` times `p` above the least ones. -/
def keyNames (E : Rho → Mat) (ξ : Residues c g) (a : Fin g → Fin 127) (b : Fin (g * 5) → Fin 20) : Entries g :=
  ⟨fun j => (least E ξ).T.wide j + q * a j, fun i => (least E ξ).T.small i + 1021 * b i⟩
/-- For all residues, each line modulo `q` has 127 numbers with a true tie and each line modulo `p` has 20, within the bounds. -/
theorem keyNames_true (E : Rho → Mat) (ξ : Residues c g) (a : Fin g → Fin 127) (b : Fin (g * 5) → Fin 20) :
    ∀ F, Run.True ⟨E, ξ, keyNames E ξ a b⟩ F
  | .wide => wide_iff.2 fun j => ⟨by
      have : (least E ξ).T.wide j < 8380417 := ZMod.val_lt (packed (value ξ.drawn ·) j)
      have := (a j).2
      show ((least E ξ).T.wide j + 8380417 * a j) / 2 ^ 23 ≤ 126
      omega, by
      show (((least E ξ).T.wide j + q * a j : ℕ) : Fq) = _
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      exact (wide_iff.1 (least_true E ξ .wide) j).2⟩
  | .small => fun i => ⟨by
      have : (least E ξ).T.small i < 1021 := ZMod.val_lt (-ξ.small i)
      have := (b i).2
      show ((least E ξ).T.small i + 1021 * b i + 15) / 2 ^ 10 ≤ 19
      omega, by
      show (((least E ξ).T.small i + 1021 * b i : ℕ) : Fp) = _
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      exact (least_true E ξ .small i).2⟩
/-- Each choice among these numbers, as a function of all residues, is a rule with true ties. -/
theorem keyRules (E : Rho → Mat) (pick : Residues c g → PMF ((Fin g → Fin 127) × (Fin (g * 5) → Fin 20))) :
    Picks E fun ξ => (pick ξ).map fun y => keyNames E ξ y.1 y.2 := fun ξ T h => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact keyNames_true E ξ y.1 y.2
/-- If the counts suffice, each key that the standard can draw is the output of some run with true ties. -/
theorem everyKey (E : Rho → Mat) (hc : 10 * g ≤ c) (hg : 2816 ≤ g * 5) {s : Pair} (hs : s ∈ Stock.key.support) :
    ∃ x : Run c g, x.expandA = E ∧ (∀ F, x.True F) ∧ x.key = some (sharings s) := by
  let o : Early c g := ⟨fun _ => 1 ^ 3, 0, fun _ => shown 0 ((100 : Fp).val + 3)⟩
  have full : o.Full := ⟨by rwa [filter_true_of_mem fun _ _ => show (1 : Fq) ^ 3 ≠ 0 by decide, card_fin],
    by rwa [filter_true_of_mem fun _ _ => show shown 0 ((100 : Fp).val + 3) ≠ none by decide +kernel, card_fin]⟩
  have ho : o ∈ (openings c g).support := (PMF.mem_support_map_iff _ _ _).2
    ⟨⟨fun _ => 1, 0, fun _ => 100, 0⟩, by simp [draw, bind, pure], rfl⟩
  have m : (o.close E 0 (some s), some (sharings s)) ∈ (do
      let o ← openings c g; let rho ← unif Rho; let s ← Stock.key
      pure (o.close E rho (o.gives s), (o.gives s).map sharings) : PMF _).support := by
    simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨o, ho, 0, by simp, s, hs, by rw [Early.gives, if_pos full]; rfl⟩
  rw [← keyBatchLaw c g E (fun ξ => PMF.pure (least E ξ).T) fun ξ T h => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    exact least_true E ξ] at m
  simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨ξ, -, _, rfl, e⟩ := m
  exact ⟨_, rfl, least_true E ξ, (congrArg Prod.snd e).symm⟩

/-! ## Controls -/

/-- Control: with true ties modulo `q`, and ties modulo `p` that are off by one on lines within their bounds, a run gives a key
whose two sharings do not hold the same short integers. -/
theorem falseTieSplitsKey (E : Rho → Mat) (hc : 10 * g ≤ c) (hg : 2816 ≤ g * 5) : ∃ x : Run c g, x.expandA = E ∧ x.True .wide ∧
    (∀ i, (x.T.small i + 15) / 2 ^ 10 ≤ 19 ∧ (x.T.small i : Fp) = -x.ξ.small i + 1) ∧
    ∃ k, x.key = some k ∧ ∀ s : Pair, size s.1 ≤ 4 → k ≠ sharings s := by
  obtain ⟨s, hs⟩ := Stock.key.support_nonempty
  obtain ⟨x, rfl, h, e⟩ := everyKey E hc hg hs
  unfold Run.key at e
  split_ifs at e with full
  refine ⟨⟨x.expandA, { x.ξ with small := fun i => x.ξ.small i + 1 }, x.T⟩, rfl, h .wide,
    fun i => ⟨(h .small i).1, (h .small i).2.trans (by ring)⟩, _, if_pos full, fun s' short e' => ?_⟩
  obtain ⟨z⟩ : Nonempty (Fin (5 * 256)) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨i, kept, place⟩ := exists_rank (x.early.top · ≠ none) (k := z) (lt_of_lt_of_le (by have := z.2; omega) full.2)
  have entry (v : Fin (g * 5) → Fp) : (x.early.lay v).1 z = v i := by
    simp only [lay_eq, List.getD_eq_getElem?_getD, ← place, marked_rank (x.early.top · ≠ none) _ kept, Option.getD_some]
  obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨a', b'⟩ := Prod.mk.inj e'
  have same : s.1 z = s'.1 z := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 (congrFun (congrArg Prod.fst (a.symm.trans a')) z)
    have := size_le_iff.1 short z
    have := size_le_iff.1 (Stock.key_short hs).1 z
    simp only [q] at *
    omega
  have p : (x.ten i : Fp) - 7 + x.ξ.small i = s.1 z := (entry _).symm.trans (congrFun (congrArg Prod.fst b) z)
  have p' : (x.ten i : Fp) - 7 + (x.ξ.small i + 1) = s'.1 z := (entry _).symm.trans (congrFun (congrArg Prod.fst b') z)
  exact absurd (show (1 : Fp) = 0 by rw [← same] at p'; linear_combination p' - p) (by decide)

/-- Control: two runs on the same residues have true ties and drop all lines modulo `p`, but the ten digits of each line differ. So
the digits of a dropped line must not open. -/
theorem droppedKeyDigitsDiffer (c g : ℕ) (E : Rho → Mat) : ∃ x x' : Run c g, x.expandA = E ∧ x'.expandA = E ∧ x.ξ = x'.ξ ∧
    (∀ F, x.True F ∧ x'.True F) ∧ ∀ i, x.early.top i = none ∧ x'.early.top i = none ∧ x.ten i ≠ x'.ten i := by
  let y := least (c := c) (g := g) E ⟨0, 0, 0, 0⟩
  have wide := wide_iff.1 (least_true (c := c) (g := g) E ⟨0, 0, 0, 0⟩ .wide)
  have four (i) : y.four i < 2 ^ 4 := num_lt _ _
  have run (n : ℕ) (h : 16 ≤ n) (h' : (n + 15) / 2 ^ 10 ≤ 19) (h'' : (n : Fp) = 20) : ∃ x : Run c g, x.expandA = E ∧
      x.ξ = ⟨0, 0, fun i => y.four i - 20, 0⟩ ∧ (∀ F, x.True F) ∧ ∀ i, x.ten i = fold 10 3 n % 2 ^ 10 := by
    refine ⟨⟨E, _, y.T.wide, fun i => n - y.four i⟩, rfl, rfl, fun F => ?_, fun i => ?_⟩
    · cases F
      · exact wide_iff.2 fun j => wide j
      · simp only [Run.True, Entries.True]
        exact fun i => ⟨by omega, by rw [Nat.cast_sub (by have := four i; omega), h'', neg_sub]⟩
    · exact congrArg (fold 10 3 · % 2 ^ 10) (Nat.sub_add_cancel (show y.four i ≤ n by have := four i; omega))
  obtain ⟨x, a, b, t, e⟩ := run 1041 (by decide) (by decide) (by decide)
  obtain ⟨x', a', b', t', e'⟩ := run 7167 (by decide) (by decide) (by decide)
  refine ⟨x, x', a, a', b.trans b'.symm, fun F => ⟨t F, t' F⟩, fun i => ?_⟩
  simp only [Run.early, e, e']
  decide

/-- Control: at `Q = 127` a line modulo `q` has its true residue under a second name, and a fold modulo `p` then opens another value. -/
theorem wideKeyLineShowsName (E : Rho → Mat) : let ξ : Residues 0 1 := ⟨0, 0, fun _ => -100, 0⟩
    let x : Run 0 1 := ⟨E, ξ, fun _ => 1040385, fun _ => 100⟩; let x' : Run 0 1 := ⟨E, ξ, fun _ => 1073733761, fun _ => 100⟩
    (∀ F, x.True F) ∧ x'.True .small ∧ ((1073733761 : ℕ) : Fq) = (1040385 : ℕ) ∧ 1073733761 / 2 ^ 23 = 127 ∧
      x.early.top 0 ≠ x'.early.top 0 := by
  intro ξ x x'
  have small (i : Fin (1 * 5)) : (100 + 15) / 2 ^ 10 ≤ 19 ∧ ((100 : ℕ) : Fp) = - -100 := by decide
  refine ⟨fun F => ?_, small, by decide +kernel, by decide,
    by simp only [Run.early, Run.ten, Run.four, x, x']; decide +kernel⟩
  cases F
  · refine wide_iff.2 fun j => ⟨show 1040385 / 2 ^ 23 ≤ 126 by decide, show ((1040385 : ℕ) : Fq) = _ from ?_⟩
    simp only [packed, value, pair, marked, List.ofFn_zero, List.reduceOption_nil, List.getD_nil]
    decide +kernel
  · exact small

/-- Control: a cube that is zero shows its digit, so it must be dropped. -/
theorem zeroCubeShowsDigit (a : Fq) (h : a ^ 3 = 0) : digitOf a = 1 := by
  rw [← build_code a, h, build_zero, digitOf]
  simp
end ExactSeeds.Witness
