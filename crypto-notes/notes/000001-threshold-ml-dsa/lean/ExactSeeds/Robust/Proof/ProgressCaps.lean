import ExactSeeds.Robust.Proof.ProgressCapsSize
import ExactSeeds.Robust.Proof.ProgressCapsFew
import ExactSeeds.Robust.Witness.EngineRows
/-! Progress: an engine at the design's sizes whose caps admit the accounts of the coordinator. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open Shares (Rg Seat Place)
open Shares.Witness (products_two products_short sum_part)
open Robust.Witness

namespace Caps
variable {Γ : Profile}
theorem seats (h : Γ.σ = design) (φ : Part → ℕ) : ∑ s : Seat Γ.σ, φ s.1 = 26 * φ .low + 17 * φ .kept + 15 * φ .fresh := by
  rw [Fintype.sum_sigma, sum_part]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h]
  rfl
/-- The places, inner places and products of one attempt at the design's test slots. -/
theorem sums (h : Γ.σ = design) : ∀ c, ∑ x : Place Γ.σ c, (1 + tall c x) ≤ 6202 ∧ ∑ x : Place Γ.σ c, Seen.count c x ≤ 61944 ∧
    ∑ x : Place Γ.σ c, tall c x ≤ 1272
  | .two => by
    let g : (Fin (6 * 256) × Fin 4) ⊕ Seat Γ.σ → Place Γ.σ .two | .inl y => .top y.1 y.2 | .inr s => .mark s
    have onto : Surjective g := fun | .top k i => ⟨.inl (k, i), rfl⟩ | .mark s => ⟨.inr s, rfl⟩
    have one := seats h fun _ => 1
    have three := seats h fun _ => 3
    refine ⟨(sum_onto g onto _).trans ?_, (sum_onto g onto _).trans ?_, (sum_onto g onto _).trans ?_⟩ <;>
      simp only [Fintype.sum_sum_type, g, tall, Seen.count, Nat.add_zero, one, three, sum_const_zero] <;> simp
  | .short => by
    let g : ((s : Seat Γ.σ) × Fin s.1.height) ⊕ Seat Γ.σ → Place Γ.σ .short | .inl y => .fetch y.1 y.2 | .inr s => .shift s
    have onto : Surjective g := fun | .fetch s i => ⟨.inl ⟨s, i⟩, rfl⟩ | .shift s => ⟨.inr s, rfl⟩
    have a := seats h fun P => P.height * 1
    have a' := seats h fun P => 1 + P.height
    have b := seats h fun P => P.height * P.width
    have b' := seats h fun P => P.height
    refine ⟨(sum_onto g onto _).trans ?_, (sum_onto g onto _).trans ?_, (sum_onto g onto _).trans ?_⟩ <;>
      rw [Fintype.sum_sum_type, Fintype.sum_sigma] <;>
      simp only [g, tall, Seen.count, Nat.add_zero, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, a, a', b, b', Nat.mul_zero,
        Nat.zero_add] <;> decide
  | .long => by
    let g : Fin (6 * 256) ⊕ Fin (6 * 256) ⊕ Fin (5 * 256) → Place Γ.σ .long
      | .inl k => .low k | .inr (.inl k) => .band k | .inr (.inr i) => .release i
    have onto : Surjective g := fun | .low k => ⟨.inl k, rfl⟩ | .band k => ⟨.inr (.inl k), rfl⟩ | .release i => ⟨.inr (.inr i), rfl⟩
    refine ⟨(sum_onto g onto _).trans ?_, (sum_onto g onto _).trans ?_, (sum_onto g onto _).trans ?_⟩ <;> simp [tall, Seen.count]
theorem blocks_le (mode c k) : ((Witness.blocks mode c).drop (k + 1)).prod ≤ 6 ^ (4 - k) := by
  rcases k with _ | _ | _ | _ | k
  iterate 4 cases mode <;> cases c <;> decide
  rw [List.drop_of_length_le (le_trans (by cases mode <;> cases c <;> decide) (Nat.le_add_left 5 k))]
  exact Nat.one_le_pow _ _ (by decide)
/-- A statement within the caps on rows and products is admitted. -/
theorem capped {G : Engine Γ} (V : G.Valid) (wide : G.cap ≤ G.inputs) {ρ : Rule} (A : Mat) (t : Vec 6 Fq) (m : G.Mem ρ) (j)
    (l : G.Items ℕ) (h : ∀ c, (m.claim A t j l c).all.length ≤ G.cap ∧ (m.claim A t j l c).products.length ≤ G.span) :
    Capped (m.claim A t j l) := by
  have e (c) : (m.claim A t j l c).blocks = if (m.claim A t j l c).Plain then [] else G.cuts (m.claim A t j l c).products.length := rfl
  refine ⟨fun c => ⟨(h c).1, ?_⟩, Finset.sup_le fun c _ => ?_, fun c => le_trans ?_ ((h c).1.trans wide)⟩
  · rw [e]
    split_ifs
    exacts [rfl, ⟨(V.cuts _ (h c).2).1, (V.cuts _ (h c).2).2.1⟩]
  · rw [e]
    split_ifs
    exacts [Nat.zero_le _, (V.cuts _ (h c).2).2.2]
  · rw [all_length]
    exact Nat.le_add_right ..
/-- The caps `2^13` on rows and `2^20` on products admit all statements on items that the coordinator forms. -/
theorem serves {G : Engine Γ} (V : G.Valid) (slots : Γ.σ = design) (few : Γ.f ≤ 12) (deep : G.deep = 5) (cap : G.cap = 2 ^ 13)
    (wide : G.inputs = 2 ^ 13) (span : G.span = 2 ^ 20) (cut : ∀ T, G.blocks T = Witness.blocks) (n : ℕ) : G.Serves n := by
  intro ρ A t m j l F
  refine capped V (by rw [cap, wide]) A t m j l fun c => ?_
  obtain ⟨rows, prods⟩ := claim_le A t c (b := fun k => 6 ^ (4 - k)) (fun T mode k => cut T ▸ blocks_le mode c k) F
  obtain ⟨s₁, s₂, s₃⟩ := sums slots c
  have levels : ∑ i : Fin G.deep, 6 ^ (4 - i.val) = 1555 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 6 ^ (4 - k)), deep]
    decide
  have wide : (Γ.f + 2) * (Γ.f + 1) ≤ 14 * 13 := Nat.mul_le_mul (by omega) (by omega)
  rw [cap, span]
  refine ⟨rows.trans ?_, prods.trans ?_⟩
  · simp only [Fintype.sum_sum_type, rowsAt, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul, deep]
    omega
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, prodsAt, sum_const, card_univ, Fintype.card_fin, Fintype.card_bool, smul_eq_mul,
      sum_add_distrib, ← mul_sum, levels]
    omega
variable (X : Recipe Γ) (C : Finset (Fin Γ.N)) (plus : SeedEngine.Sets (Fin Γ.N) Γ.f)
/-- The engine of a recipe, whose block counts for accounts stop growing at the cap on products. -/
def cut : Engine Γ := { X.engine C plus with cuts := fun n => Witness.cuts (min n X.span) }
theorem cut_valid (h : X.Good) : (cut X C plus).Valid :=
  let v := X.valid C plus h
  { nodes := v.nodes, weights := v.weights, joined := v.joined, folds := v.folds, coords := v.coords, pos := v.pos, line := v.line
    pairs := v.pairs, embeds := v.embeds
    cuts := fun n l => by
      rw [show (cut X C plus).cuts n = Witness.cuts n from congrArg Witness.cuts (min_eq_left l)]
      exact v.cuts n l }
theorem depth_eq (span : X.span = 2 ^ 20) : (cut X C plus).depth = 7 := by
  change (Witness.cuts X.span).length = 7
  rw [Witness.cuts, List.length_replicate, span]
  norm_num
end Caps

theorem capsMet : CapsMet := fun Γ most V slots few _ small => by
  let X : Recipe Γ :=
    { m := 8, deg := dvd_rfl, fit := by have := V.holders; omega, most, deep := 5, cap := 2 ^ 13, span := 2 ^ 20
      blocks := Witness.blocks, levels := Witness.levels }
  have good : X.Good := fun mode c hc => by
    rw [slots]
    dsimp only [X]
    cases c
    · rw [products_two]; cases mode <;> decide
    · rw [products_short]; cases mode <;> decide
    · exact absurd rfl hc
  obtain ⟨U, -⟩ := X.fits ∅ V good (by simp)
  have z := X.sized ∅ U small
  refine ⟨Caps.cut X ∅ U, ⟨z.two, z.short, z.long, z.dg, z.salt, z.most⟩, rfl, fun _ => trivial, ⟨rfl, rfl, rfl, Caps.depth_eq X ∅ U rfl⟩,
    fun n => length_cuts (min_le_right n X.span), fun _ mode => (by cases mode <;> decide : Witness.levels mode ≤ 5), fun C h => ?_⟩
  obtain ⟨plus, fits⟩ := X.fits C V good h
  have valid := Caps.cut_valid X C plus good
  exact ⟨plus, ⟨V, valid, fits.corrupt⟩, fun _ => Caps.serves (G := Caps.cut X C plus) valid slots few rfl rfl rfl rfl (fun _ => rfl) _⟩
end ExactSeeds.Robust.Proof
