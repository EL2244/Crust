import ExactSeeds.Prep.Witness.KeyPlays
import ExactSeeds.Prep.Witness.Carries
import ExactSeeds.Prep.Proof.KeyGatesTop
/-! # Key generation among nine holders, on circuits of small size

The straight-line program is shown to exist. Its wiring is not written, and the work for it has no bound. It has at most 253,260 nodes
in 70 rounds, where the script of the design counts 215,635. Trees have 19 layers and the check takes seven levels (14 and six by the
script). Ties modulo 1021 take the long form, with quotients of 43 bits. `Witness.KeyWritten` has the written program, each corrupt set
and a smaller frame. -/
noncomputable section
namespace ExactSeeds.Prep.Key.Nine
open Classical Finset Common Key.Design
open SeedEngine.Setting (Call Counts real bound)
open scoped BigOperators

theorem size_bare (expandA : Rho → Mat) : (bare expandA 6308 630).size = 253260 := by
  have : ∑ F, ((bare expandA 6308 630).count F + 9 - 1) / 9 * Sizes.carries ExactSeeds.Witness.chain9 (width F) =
      70 * Sizes.carries ExactSeeds.Witness.chain9 23 + 350 * Sizes.carries ExactSeeds.Witness.chain9 10 :=
    (sum_pair (a := KeyBatch.Family.wide) (b := .small) (by decide)).trans (by simp [Design.count, width])
  exact (congrArg (· + 20 * 630 + 29 * (630 * 5)) this).trans (by rw [Witness.carries9_large, Witness.carries9_small])
theorem gated (expandA : Rho → Mat) : ∃ (D : Design) (π : _) (X : _) (y : _) (p : _),
    Among D π X y p ∧ D.expandA = expandA ∧ D.c = 6308 ∧ D.g = 630 ∧ Fintype.card D.base.H = 9 ∧ D.base.f = 4 ∧
    #D.base.corrupt = 4 ∧ D.base.deep = 19 ∧ D.times.depth = 70 ∧ D.base.top = 7 ∧
    Fintype.card D.Node ≤ 253260 ∧ ∑ x, (D.prods x).length ≤ 253260 := by
  obtain ⟨Node, _, round, prods, lin, opens, times, late, rounds, computes, nodes, products⟩ :=
    Gated.sized (bare expandA 6308 630) fun i =>
      (Nat.div_le_div_right (Nat.add_le_add_left (by decide : 15 ≤ 1024) _)).trans (ExactSeeds.Witness.chain9_forms i).2.2
  rw [size_bare] at nodes products
  obtain ⟨a, π, X, y, p, h⟩ := nine (top := 7) le_rfl times late rounds computes
    ((Nat.add_le_add_right (Nat.add_le_add nodes products) _).trans_lt (by decide))
  exact ⟨_, π, X, y, p, h, rfl, rfl, rfl, Fintype.card_fin 9, rfl, (by decide : #({0, 1, 2, 3} : Finset (Fin 9)) = 4), rfl, rfl, rfl,
    nodes, products⟩

/-- **Key generation on these circuits lies inside the bound.** For each function in place of ExpandA, a design among nine holders with
four corrupt meets the premises of the claims on the engine. A run has at most 78 rounds before Verdict. With up to `2^100` steps the bound
and the distance are under `2^-120`. A plan with five honest targets fits, and it gives no key with chance at most `2^-68`, on the
engine and on the ideal step. The design has one set of four corrupt holders. The statement leaves out the sizes of rings, their
numbers of residues and the 70 rounds of the program. -/
theorem sized_met (expandA : Rho → Mat) : ∃ (D : Design) (π : D.Picker) (X : D.setting.Profile) (p : D.setting.Plan),
    D.Ok ∧ π.Serves X ∧ D.expandA = expandA ∧ D.c = 6308 ∧ D.g = 630 ∧ Fintype.card D.base.H = 9 ∧ D.base.f = 4 ∧
    #D.base.corrupt = 4 ∧ Fintype.card D.Node ≤ 253260 ∧ ∑ x, (D.prods x).length ≤ 253260 ∧
    (∀ x z, X.parse x = some z → z.prog.last ≤ 78) ∧
    (∀ c : Counts, c.hashes ≤ 2 ^ 127 → c.steps ≤ 2 ^ 100 → c.salts ≤ 2 ^ 128 → c.tests ≤ 2 ^ 80 → c.names ≤ 2 ^ 64 →
      bound X c (q ^ 11) 1 < 1 / 2 ^ 120 ∧ ∀ (α : Type) (E : Prog D.setting.Call (Call.Ans _) α), c.Bound E →
        statDist ((real X).law E) ((π.world X).law E) < 1 / 2 ^ 120) ∧
    p.Fits X ∧ #{j | p.Honest j} = 5 ∧
    misses X p (real X) ≤ 1 / 2 ^ 68 ∧ misses X p (π.world X) ≤ 1 / 2 ^ 68 := by
  obtain ⟨D, π, X, y, p, h, a, c, g, nine, f, bad, deep, depth, top, nodes, products⟩ := gated expandA
  refine ⟨D, π, X, p, h.ok, h.serves, a, c, g, nine, f, bad, nodes, products, fun x z e => h.only x z e ▸ h.last.trans (by omega),
    fun n hashes steps salts tests names => ?_, h.fits, ?_, h.plays (by omega) nine deep c g⟩
  · have calls : n.calls D.setting = n.hashes + 1902 * n.steps := by
      change _ + (2 + (Fintype.card D.base.H + 1) * SeedEngine.parts D.base.deep) * _ = _
      rw [nine, deep]
      rfl
    have cap : n.Capped X := ⟨by omega, names, tests, salts, h.width.trans_le (by decide)⟩
    exact ⟨SeedEngine.Proof.whole_paired h.paired (SeedEngine.Proof.rings_mono h.serves.rowed h.rings) cap, fun α E b =>
      Proof.keyAtSize D π X h.ok h.serves _ h.paired h.rings α E n b cap⟩
  · rw [show ({j | p.Honest j} : Finset _) = D.base.corruptᶜ from Finset.ext fun j => by simp [h.honest], card_compl, nine, bad]
end ExactSeeds.Prep.Key.Nine
