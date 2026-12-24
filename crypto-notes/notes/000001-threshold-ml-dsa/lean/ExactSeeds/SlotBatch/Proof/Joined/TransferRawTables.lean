import SeedEngine.Setup.Witness.Passes
/-! # Uniform functions give uniform streams -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer.Raw
open Finset Classical Function
open Common hiding shown
open SeedEngine.Setup SeedEngine.Setup.Setting SeedEngine.Setup.Proof SeedEngine.Setup.Proof.Feed SeedEngine.Setup.Proof.Stored
  SeedEngine.Setup.Proof.Net SeedEngine.Setup.Witness.Serving SeedEngine.Setup.Witness.Gating SeedEngine.Setup.Witness.Passing
open SeedEngine.Setting (Has asks give engine Real.first)
open GyreHelped.Links (Key)
open GyreHelped.Links.Kem (Seeds seeds)
open SeedEngine.Keyed.Proof
open scoped ENNReal BigOperators

section Tables
variable {Y Z : Type} {V : Z → Type} {V' : Y → Type} [Fintype Z] [Fintype Y] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
  [∀ y, Fintype (V' y)] [∀ y, Nonempty (V' y)]
/-- The entries of a uniform table at distinct points are uniform. -/
theorem mean_pick {ι : Y → Z} (hι : Injective ι) (e : ∀ y, V (ι y) ≃ V' y) (ψ : ((y : Y) → V' y) → ℝ≥0∞) (i j i' j') :
    mean (@unif ((z : Z) → V z) i j) (fun u => ψ fun y => e y (u (ι y))) = mean (@unif ((y : Y) → V' y) i' j') ψ := by
  rw [unif_tables, unif_tables, join_tables (fun y => (e y).symm) hι]
  refine mean_congr _ fun w _ => (mean_congr _ fun u _ => congrArg ψ (funext fun y => ?_)).trans (mean_const _ _)
  rw [join_on ι _ hι, Equiv.apply_symm_apply]
/-- Two uniform tables, each on a part of the points, make a uniform table. -/
theorem mean_merge (L : Z → Prop) (ψ : ((z : Z) → V z) → ℝ≥0∞) [i : Fintype ((z : Z) → V z)] :
    mean (unif ((z : Z) → V z)) (fun w => mean (unif ((z : Z) → V z)) fun w' => ψ (merge L w w')) = mean (unif ((z : Z) → V z)) ψ := by
  let f (x : ((z : Z) → V z) × ((z : Z) → V z)) := (merge L x.1 x.2, merge L x.2 x.1)
  have inv : Involutive f := fun x => Prod.ext (funext fun z => by by_cases c : L z <;> simp [f, merge, c])
    (funext fun z => by by_cases c : L z <;> simp [f, merge, c])
  have := mean_unif_equiv inv.toPerm fun x => ψ x.1
  simp only [mean_unif_prod, mean_const] at this
  exact this
end Tables
theorem expect_toReal {α : Type} [Fintype α] [Nonempty α] (x : α → ℝ≥0∞) (h : ∀ a, x a ≤ 1) :
    𝔼 a, (x a).toReal = (mean (unif α) x).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top (h a),
    expect_eq_sum_div_card, card_univ, ENNReal.toReal_natCast]
theorem expect_twice {α β : Type} (i : Fintype α) (j : Fintype β) [Nonempty α] [Nonempty β] (x : α → β → ℝ≥0∞) (h : ∀ a b, x a b ≤ 1)
    {y : α → β → ℝ} (e : ∀ a b, y a b = (x a b).toReal) :
    𝔼 a, 𝔼 b, y a b = (mean (unif α) fun a => mean (unif β) (x a)).toReal := by
  rw [← expect_toReal _ fun a => mean_le _ fun b _ => h a b]
  exact expect_congr rfl fun a _ => (expect_congr rfl fun b _ => e a b).trans (expect_toReal _ (h a))

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P)
/-- The label names the key of a pair. -/
def Paired (l : K.Label) : Prop := ∃ a, K.keyOf l = .inr (.inl a)
def pairOf (j : E.H) (l : K.Label) : Sym2 E.H :=
  match K.keyOf l with
  | .inr (.inl a) => a
  | _ => s(j, j)
/-- The streams under the name `n`, the keys `o` of pairs and the keys `κ` of sets. -/
def streamsOf (j : E.H) (n : P.Dg) (o : Sym2 E.H → P.K) (κ : E.KeyName → K.Key) (F : P.Dg → K.Fn) (F' : P.K → P.Known) : K.Streams :=
  merge Paired (fun l => F n (κ (K.keyOf l)) l)
    fun l => T.answer l (F' (o (pairOf j l)) (n, (pairOf j l).map T.same, .inr (T.label l)))
theorem mean_streams (j : E.H) (n : P.Dg) (o : Sym2 E.H → P.K) (κ : (P.K → P.Known) → E.KeyName → K.Key) (Ψ : K.Streams → ℝ≥0∞)
    (i i' k k') : mean (@unif (P.K → P.Known) i i') (fun F' => mean (@unif (P.Dg → K.Fn) k k') fun F =>
      Ψ (streamsOf T j n o (κ F') F F')) = mean (unif K.Streams) Ψ := by
  have sets (κ : E.KeyName → K.Key) (ψ : K.Streams → ℝ≥0∞) :
      mean (@unif (P.Dg → K.Fn) k k') (fun F => ψ fun l => F n (κ (K.keyOf l)) l) = mean (unif K.Streams) ψ := by
    let e : ((z : P.Dg × K.Key × K.Label) → K.Ans z.2.2) ≃ (P.Dg → K.Fn) :=
      ⟨fun u a b c => u (a, b, c), fun F z => F z.1 z.2.1 z.2.2, fun _ => rfl, fun _ => rfl⟩
    rw [← mean_unif_congr e]
    exact mean_pick (V := fun z : P.Dg × K.Key × K.Label => K.Ans z.2.2) (ι := fun l => (n, κ (K.keyOf l), l))
      (fun _ _ h => congrArg (·.2.2) h) (fun _ => .refl _) ψ ..
  have pairs (ψ : K.Streams → ℝ≥0∞) : mean (@unif (P.K → P.Known) i i') (fun F' => ψ
      fun l => T.answer l (F' (o (pairOf j l)) (n, (pairOf j l).map T.same, .inr (T.label l)))) = mean (unif K.Streams) ψ := by
    let e : ((z : P.K × P.Label) → Label.Ans P z.2) ≃ (P.K → P.Known) :=
      ⟨fun u a b => u (a, b), fun F z => F z.1 z.2, fun _ => rfl, fun _ => rfl⟩
    rw [← mean_unif_congr e]
    exact mean_pick (V := fun z : P.K × P.Label => Label.Ans P z.2)
      (ι := fun l => (o (pairOf j l), n, (pairOf j l).map T.same, .inr (T.label l)))
      (fun _ _ h => T.label.injective (Sum.inr.inj (congrArg (·.2.2.2) h))) T.answer ψ ..
  refine (mean_congr _ fun F' _ => sets (κ F') fun w => Ψ (merge Paired w _)).trans ((mean_comm ..).trans ?_)
  exact (mean_congr _ fun w _ => pairs fun w' => Ψ (merge Paired w w')).trans (mean_merge _ Ψ)
end ExactSeeds.SlotBatch.Joined.Proof.Transfer.Raw
