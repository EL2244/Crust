import ExactSeeds.Prep.Witness.TightNine
import ExactSeeds.Prep.Proof.WiredTop
/-! # A design among nine holders on the written program, for batches that mix new and carried parts

The code, the sortings and the counts of lines are those of `Witness.Full`. The straight-line program is that of `Statement.Written`,
on one plan for all matrices and corrupt sets, and the frame is that of `Witness.Tight`. One set of nodes serves all requests, so a
batch that carries parts pays for 32 new ones. Dealers, leaders and panels do not turn, and no product is joined for the check.

**Limits.** Only the plan is one for all corrupt sets. The numberings of leaves and rows and the strings for replies come by choice, on
types that hold the corrupt set. A string is an index among all messages, of up to `2^28.7` bits in each round. No request carries a
fresh part or makes a part that none of its attempts names.

**How far this is from the design** (computed, not claimed). A batch has 154 rounds in the count of Table 4 of proofs/yedoma.md,
against 153. All 3,687,075 places for bits open, of which a batch with ten new kept parts uses 117,242. A holder sends about 597 kbit
for an attempt of such a batch, against 344 in Table 3. Each answer of the chain holds `2^24.6` bits. By the bounds on terms, the nodes
of a batch read at most `2^33.7` terms. A difference is a sum of up to 6,405 residues, `2^28.2` for a batch. -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Mixed
open Classical Finset Function Batch Lines Design
open Common (Mat q)
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts chain9 chain9_forms)
open Full (most)
open scoped BigOperators

/-- A name holds the salts, the numbers of new kept parts and of gates, and for each carried part the name of its batch, its index and
the last digest of its batch. -/
abbrev Input := (Fin 9 → Digest) × ℕ × ℕ × List ((Digest × ℕ) × Digest)
variable (κ : Key)
/-- The design before its straight-line program. -/
@[reducible] def bare : Design 9 := Tight.bare κ Input
/-- The plan. It reads no matrix and no set of holders, and its counts of lines are written out. -/
def plan : Plan 9 where
  G := ⟨8191, folded, rounded 3, layouts, 4,
    fun r => if r.kept ≤ 32 ∧ r.fresh ≤ 32 then (1151 * (768 * r.kept + 512 * r.fresh) + 999) / 1000 + 456 else 2 ^ 16,
    fun r u => (1112 * ((layouts u.1).slots * made r u.1) + 999) / 1000 + 50⟩
  M := 9
  k := 3
  n := 49161
  ι := Cols
  chain l := chain9 l
  T := Sizes.schedule 3 28
  lines := most
  parts _ := 32
theorem rounds_eq : (bare κ).sortRounds = 28 := Gates.sortRounds_eq ⟨rfl, rfl, rfl⟩
theorem parts_eq (P : Part) : (bare κ).parts most P = 32 := by
  cases P <;> simp [parts, most, layouts, Part.width, Part.height, Sorter.lowLayout, Sorter.keptLayout, Sorter.freshLayout]
theorem plan_eq : (bare κ).plan most = plan := by
  rw [plan, ← rounds_eq κ, ← funext (parts_eq κ)]
  exact congrArg (fun i => @Plan.mk 9 _ _ _ _ Cols i _ _ _ _) (Subsingleton.elim ..)
@[reducible] def design : Design 9 := (bare κ).written most
instance : (design κ).setting.Chosen := ⟨κ.plus⟩
theorem times_eq : (design κ).times = Sizes.schedule 3 28 := congrArg (Sizes.schedule 3) (rounds_eq κ)

theorem whole : (bare κ).Whole most := by
  refine ⟨Full.within κ, by rw [parts_eq]; exact le_rfl, fun r h P => ?_⟩
  have a : 1536 * r.attempts.length ≤ 49152 := Full.within κ r h .round
  have b : 17 * r.kept ≤ 17 * 32 := Full.within κ r h (.mask .kept)
  have c : 15 * r.fresh ≤ 15 * 32 := Full.within κ r h (.mask .fresh)
  rw [parts_eq]
  cases P <;> simp only [made] <;> omega
theorem thin : (bare κ).Thin 9 152 11149 := ⟨fun _ => le_rfl, by decide, by decide, (by decide : ∀ P, let T := layouts P
  19 * T.block ≤ 152 ∧ 3 * Wiring.spread T + 13 ≤ 152 ∧ (2 * T.size + 24) * Wiring.spread T + 3 * 9 + 106 ≤ 11149)⟩
theorem size_le : (bare κ).size most ≤ (11446700, 39057356) := by
  rw [Gates.size_eq _ ⟨rfl, rfl, rfl⟩, Gates.sum_stock, parts_eq, parts_eq, parts_eq]
  simp only [Stock.width, carries9_large, carries9_small]
  decide +kernel
theorem built : let D := design κ
    (∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth) ∧ D.Computes ∧
      (Fintype.card D.Node ≤ 11446700 ∧ ∀ r, ∑ x, (D.prods r x).length ≤ 39057356) ∧ D.Sparse 152 11149 ∧
      plan.run.2.length ≤ 11446700 ∧ (plan.run.2.map (·.prods.length)).sum ≤ 39057356 :=
  let ⟨a, b, c, d, e⟩ := Wired.written 9 (bare κ) most 9 152 11149 (Full.narrow κ) (whole κ) (thin κ)
  ⟨a.2.2, b, ⟨c.1.trans (size_le κ).1, fun r => (c.2 r).trans (size_le κ).2⟩, d,
    plan_eq κ ▸ ⟨e.1.trans (size_le κ).1, e.2.trans (size_le κ).2⟩⟩

theorem setting_ok : (design κ).setting.Ok := Tight.setting_ok (Tight.base_ok κ Input)
theorem paired : (design κ).setting.Paired 256 := Tight.setting_paired (Tight.base_paired κ Input)
theorem design_ok : (design κ).Ok :=
  ⟨setting_ok κ, κ.design_ok.rows, fun _ => @ExactSeeds.Witness.circulant_part 9 1 _ _ _ _ _ (_), Full.narrow κ,
    ExactSeeds.Witness.layouts_cover, times_eq κ ▸ Full.times_ok, (built κ).2.1⟩
theorem fit : Tight.Fit (design κ) :=
  ⟨setting_ok κ, (by decide : 2 * 4 + 1 ≤ Fintype.card (Fin 9)), times_eq κ ▸ ⟨Full.times_ok, (by decide : 49 + 4 ≤ 141)⟩, (built κ).1,
    (Tight.lines_le rfl (by decide : Fintype.card Cols = 18) (built κ).2.2.1.1 (Fintype.card_fin 9) rfl).trans_eq
      (Tight.base_pairs κ Input).symm, Tight.base_forms κ Input⟩
end ExactSeeds.Prep.Witness.Mixed
