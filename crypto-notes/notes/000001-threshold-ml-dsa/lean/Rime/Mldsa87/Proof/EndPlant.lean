import Rime.Mldsa87.Proof.EndPlantLead
import Rime.Mldsa87.Proof.EndPlantMidVal
import Rime.Mldsa87.Proof.EndPlantOne
import Rime.Mldsa87.Proof.EndPlantTurn
import Rime.Mldsa87.Proof.EndSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Kit
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

theorem deep_eq {p p' : Y ρ T Cn Bool} (h : ∀ g, fixed g p true = fixed g p' true) :
    (lazy (Deep.law O) p (fun _ => none) true).toReal = (lazy (Deep.law O) p' (fun _ => none) true).toReal := by
  have a := lazy_le (Deep.law O) p p' (pure false) 1 0 fun g => by rw [h]; simp
  have b := lazy_le (Deep.law O) p' p (pure false) 1 0 fun g => by rw [h]; simp
  simp only [lazy_pure, one_mul, add_zero] at a b
  exact congrArg _ (le_antisymm (by simpa using a) (by simpa using b))
theorem marks_congr {Q : Type} {P : (Q → Bool) → Prop} {o o' : Q → Bool} (e : ∀ c, o c = o' c) (h : P o) : P o' :=
  funext e ▸ h
variable (G : Given) (hT : T ≤ 2 ^ 72) (real : Bool) (w : Win) (B : Caller ρ T)
def underPlant (new : Bool) : ℝ := (Plant.game (Prod.fst : Pt ρ → Dig) Out (Tag ρ T) (Fin ρ.K) new (ρ.K / 2 ^ 535)).chance
  ((toPlant T O real true w).run B)
def underEntries (b : Bool) : ℝ := (entries (entLaw O b)).chance ((toEntries T O real true w).run B)
include G hT
theorem plain_eq : (world T O real true .plain w).chance B = underPlant O real w B false := by
  obtain ⟨Q, e, v⟩ := plant_value O G hT false real true w B
  rw [chance_world O G.kit.wholes, underPlant, e]
  exact deep_eq O fun g => (fixed_deepWorld O real true .plain w B g).trans
    ((worth_same O (same_plain O g) (fun _ k l _ _ => k.1 l) real w B).trans (v g).symm)
theorem middle_eq : underPlant O real w B true = underEntries O real w B true := by
  obtain ⟨Q, e, v⟩ := plant_value O G hT true real true w B
  have a : underPlant O real w B true = (mid T O false real true w).chance B := by
    rw [underPlant, e, chance_mid]
    exact deep_eq O fun g => (v g).trans
      ((worth_same O (same_mid O g) (fun _ _ _ _ _ => trivial) real w B).trans (fixed_mid O g false real true w B).symm)
  rw [a, mid_draws O G, chance_mid, underEntries, chance_entGame]
  exact deep_eq O fun g => (fixed_mid O g true real true w B).trans
    ((worth_lead O g hT real w B).trans (fixed_entGame O g true real true w B).symm)
omit hT in
theorem planted_eq : underEntries O real w B false = (world T O real true .planted w).chance B := by
  rw [chance_world O G.kit.wholes, underEntries, chance_entGame]
  exact deep_eq O fun g => (fixed_entGame O g false real true w B).trans
    ((worth_same O (same_planted O g) (fun _ _ _ _ _ => trivial) real w B).trans (fixed_deepWorld O real true .planted w B g).symm)
omit hT in
theorem tv_entLaws (hφ : 0 ≤ O.φ ∧ O.φ ≤ 1) (a : Place ρ T) :
    tv (entLaw O true a) (entLaw O false a) ≤ .ofReal (ρ.K * O.farSum) := by
  unfold entLaw
  rw [if_neg (show ¬ (false = true ∧ Fit O a.2.1) from fun e => Bool.false_ne_true e.1)]
  split_ifs with h
  · exact tv_entLaw O G hφ a h.2
  · rw [tv_self]; exact zero_le
omit hT
theorem plants : Plants := by
  intro ρ T Cn _ _ O B fine hT φ₀ φ₁ v g N hv plus hg hN real w
  have hK : 1 ≤ ρ.K := fine.1.2.2.2.1
  have hε : (0 : ℝ) ≤ ρ.K / 2 ^ 535 := by positivity
  have hδ : (0 : ℝ) ≤ ρ.K * O.farSum := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  obtain ⟨p₁, p₂⟩ := plant_gains O G hK real true w B v N hv hN
  obtain ⟨e₁, e₂⟩ := entries_gains O G hK real true w B v g N hv hg hN
  obtain ⟨hx, he, -, -⟩ := plus 2 (mine ρ N) T _ hδ
  obtain ⟨-, -, fx, fe⟩ := plus 2 (mine ρ N) T _ hε
  obtain ⟨bx, be, -⟩ := (hg 2 (mine ρ N)).2 _ hδ
  have fp (new : Bool) : Near (underPlant O real w B new) (underPlant O real w B !new)
      (v.freshX 2 (mine ρ N) T (ρ.K / 2 ^ 535)) (v.freshE 2 (mine ρ N) T (ρ.K / 2 ^ 535)) := by
    have := G.kit.plants (Tag ρ T) (Pt ρ) Dig (Ent ρ) (Fin ρ.K) Out Prod.fst ((toPlant T O real true w).run B)
      (v.under (· + 1) (mine ρ N)) T _ new hε (marks_congr (P := fun o => Gains.Bounds _ o _) (fun c => by cases c <;> rfl) p₁)
      (marks_congr (P := fun o => Law.Calls o _ T) (fun c => by cases c <;> rfl) p₂)
    simp only [Gains.under, zero_add, one_mul] at this
    exact this
  have et (b : Bool) : Near (underEntries O real w B b) (underEntries O real w B !b)
      (v.hideX 2 (mine ρ N) (ρ.K * O.farSum) + g.backX 2 (mine ρ N) (ρ.K * O.farSum))
      (v.hideE 2 (mine ρ N) (ρ.K * O.farSum) + g.backE 2 (mine ρ N) (ρ.K * O.farSum)) := by
    have := G.kit.entries _ _ (entLaw O) _ _ _ _ b hδ (tv_entLaws O G ⟨φ₀, φ₁⟩) e₁
      (by simp only [Gains.under, zero_add, one_mul]; exact he) e₂
    simp only [Gains.under, More.under, zero_add, one_mul] at this
    exact this
  have m := middle_eq O G hT real w B
  have n₁ (b) : 0 ≤ underPlant O real w B b := chance_nonneg ..
  have n₂ (b) : 0 ≤ underEntries O real w B b := chance_nonneg ..
  rw [plain_eq O G hT, ← planted_eq O G]
  have fp₀ := fp false; have fp₁ := fp true; have et₀ := et false; have et₁ := et true
  rw [Bool.not_false] at fp₀ et₀; rw [Bool.not_true] at fp₁ et₁
  rw [← m] at et₁; rw [m] at fp₁
  have one := chains.2.1 _ _ _ _ _ _ _ (n₁ true) (add_nonneg (n₂ false) (add_nonneg he be)) fe (add_nonneg hx bx) fp₀ et₁
  have two := chains.2.1 _ _ _ _ _ _ _ (n₂ true) (add_nonneg (n₁ false) fe) (add_nonneg he be) fx et₀ fp₁
  exact ⟨chains.2.2.1 _ _ _ _ _ _ _ (by unfold eP; dsimp only; linarith) (by unfold xP; dsimp only; linarith) one,
    chains.2.2.1 _ _ _ _ _ _ _ (by unfold eP; dsimp only; linarith) (by unfold xP; dsimp only; linarith) two⟩
end Rime.Mldsa87.Ideal
