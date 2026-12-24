import Nesting.Honest
import Nesting.Anchors
/-! The Keccak instance over fixed fields, and a true tree of anchors. -/
open Module
set_option linter.unusedSectionVars false
namespace TapeTheorems.Nesting
open NodeRounds CompiledLine
namespace Fmt
variable {B K' K J I1 I2 A2 E σ Q : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [Algebra B K'] [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype J]
  [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2] [Fintype A2] [Fintype E] [Fintype σ] [Fintype Q] {k1 k2 : ℕ}
  {S : NodeRounds.Sys F2 B K J (I1 × I2) (Fin (k1 + 1)) A2 (Fin (k2 + 1)) E σ Q} (F : Fmt K' S) (lv : ℕ → F.Hash)
/-- Node i of level l in the binary tree over the leaves lv. -/
noncomputable def node : ℕ → ℕ → F.Hash
  | 0, i => lv i
  | l + 1, i => F.circ (F.h (F.pair 1 (node l (2 * i), node l (2 * i + 1))))
/-- The tree over the first 2^(da+1) leaves: its nonzero leaves, its nodes by level, and its hashed pairs. -/
def olds (v : F.Hash) : Prop := v ≠ 0 ∧ ∃ i < 2 ^ (F.da + 1), v = lv i
def nodes (l : ℕ) (v : F.Hash) : Prop := ∃ i, (i + 1) * 2 ^ l ≤ 2 ^ (F.da + 1) ∧ v = F.node lv l i
def pairs (x : F.Hash × F.Hash) : Prop :=
  ∃ l i, (i + 1) * 2 ^ (l + 1) ≤ 2 ^ (F.da + 1) ∧ x = (F.node lv l (2 * i), F.node lv l (2 * i + 1))
theorem trueTree : F.TrueTree (F.olds lv) (F.nodes lv) (F.pairs lv) where
  leaf := fun v ⟨i, h, e⟩ => (Classical.em (v = 0)).imp_right fun n => ⟨n, i, by simpa using h, e⟩
  node := fun l v ⟨i, h, e⟩ => by
    have := Nat.zero_le (2 ^ l)
    have g := h
    rw [pow_succ 2 l] at g
    exact .inr ⟨_, ⟨l, i, h, rfl⟩, ⟨_, by nlinarith, rfl⟩, ⟨_, by nlinarith, rfl⟩, e⟩
/-- The path from leaf i. -/
noncomputable def path (i j : ℕ) : F.Pr :=
  ((F.node lv j (2 * (i / 2 ^ (j + 1))), F.node lv j (2 * (i / 2 ^ (j + 1)) + 1)), if i / 2 ^ j % 2 = 0 then 0 else 1)
theorem pick_path (i j : ℕ) : F.pick (F.path lv i j) = F.node lv j (i / 2 ^ j) := by
  have e : i / 2 ^ (j + 1) = i / 2 ^ j / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  by_cases h : i / 2 ^ j % 2 = 0
  · simp only [pick, path, h, if_true]; congr 1; omega
  · simp only [pick, path, h, if_false, one_ne_zero]; congr 1; omega
/-- Every leaf of a tree of anchors lifts to the anchor over its root. -/
theorem lifts (a : ℕ → F.Hash) (i : Fin (2 ^ (F.da + 1))) (st : F.Hash) : ∃ s, F.Anchors (F.circ (a i))
    (F.circ (F.h (F.pair 2 (st, F.node (fun k => F.circ (a k)) (F.da + 1) 0)))) s := by
  have := F.lift (y' := F.circ (a i)) (F.circ_circ _).symm (fun j => F.path (fun k => F.circ (a k)) i j)
    (by rw [pick_path]; simp [node]) (fun j => by rw [pick_path]; rfl) st
  rwa [← Nat.div_eq_of_lt i.2]
end Fmt

namespace Fixed
/-- The fields with 2^16, 2^64 and 2^128 elements. -/
abbrev B := GaloisField 2 16
abbrev K' := FiniteField.Extension B 2 4
instance : CharP K' 2 := charP_of_injective_algebraMap (algebraMap B K').injective 2
abbrev K := FiniteField.Extension K' 2 2
noncomputable instance : Algebra B K := ((algebraMap K' K).comp (algebraMap B K')).toAlgebra
instance : IsScalarTower B K' K := .of_algebraMap_eq fun _ => rfl
instance : IsScalarTower F2 B K := .of_algebraMap_eq' (RingHom.ext_zmod _ _)
noncomputable instance : Fintype B := .ofFinite _
noncomputable instance : Fintype K' := .ofFinite _
noncomputable instance : Fintype K := .ofFinite _
noncomputable def tow : Tow B K' K :=
  have r : finrank B K' = 4 := FiniteField.finrank_extension B 2 4
  ⟨finBasisOfFinrankEq F2 B (GaloisField.finrank 2 (by norm_num)), finBasisOfFinrankEq B K' r, finBasisOfFinrankEq B K (by
    rw [← finrank_mul_finrank B K' K, r, FiniteField.finrank_extension K' 2 2])⟩
/-- The format and the kit of Appendix A, and the numbers of Setting 1 with both work factors at 2^255. -/
noncomputable abbrev fmt : Fmt K' (tow.S tow.lo) := tow.F tow.lo
noncomputable def kit : Kit (tow.S tow.lo) fmt := tow.kit
theorem num_ok : (tow.num (2 ^ 255) (2 ^ 255)).OK 63 311 1621 135 2025 := tow.num_ok (by positivity) (by positivity)
/-- types_meet and weights_meet, for links of 256 bits. -/
theorem types_meet : (kit.sys (Fin 256 → Bool) (tow.num (2 ^ 255) (2 ^ 255))).OK ∧
    (kit.sys (Fin 256 → Bool) (tow.num (2 ^ 255) (2 ^ 255))).Weights fun _ => Kit.Ψ (tow.num (2 ^ 255) (2 ^ 255)) :=
  ⟨kit.sys_ok num_ok, kit.weights num_ok⟩
/-- All hypotheses of setting_one, at T = 2^116 and κ = 0: an honest prover shows one leaf. -/
theorem setting_one_premises : Fintype.card (Fin 256 → Bool) = 2 ^ 256 ∧ (2 ^ 255 : ℝ) ≤ 2 ^ 255 ∧ (2 ^ 248 / √2 : ℝ) ≤ 2 ^ 255 ∧
    (∃ P : Prover (tow.sys (Fin 256 → Bool) (2 ^ 255) (2 ^ 255)), (∃ H, P.M.tops H ≠ []) ∧
      MainStatementsModel.Hyp P.M 6 (2 ^ 116) 0 (2 * 6 : ℕ)) ∧
    ((2 * 6 : ℕ) : ℝ) ≤ (2 ^ 116 : ℕ) ∧ ((2 ^ 116 : ℕ) : ℝ) ≤ 1.15 * 2 ^ 116 := by
  obtain ⟨x, y, w, h, -⟩ := fmt.spend_exists
  obtain ⟨P, -, g⟩ := tow.honest (Lk := Fin 256 → Bool) (W := 2 ^ 255) (W' := 2 ^ 255) (by positivity) ⟨x, 0, 0, 0, 0⟩ h
    (t := 2 ^ 116) (by norm_num)
  have a : (tow.sys (Fin 256 → Bool) (2 ^ 255) (2 ^ 255)).Ans := (0, default)
  exact ⟨by simp, le_rfl, (div_le_self (by positivity) (Real.one_le_sqrt.mpr one_le_two)).trans (by norm_num),
    ⟨P, ⟨.inr ⟨a, .inr ⟨a, .inr ⟨a, .inr ⟨a, .inr ⟨a, .inr ⟨a, ()⟩⟩⟩⟩⟩⟩, List.cons_ne_nil _ _⟩, g⟩, by norm_num, by norm_num⟩
/-- any_depth, for an oracle G all of whose answers pass: a chain of 64 merges has records and a passing body at its top. -/
theorem chain_built (G : (fmt.car (Fin 256 → Bool)).Qry → (Fin 256 → Bool) × fmt.Chal) :
    ∃ r b, kit.Built (tow.num (2 ^ 255) (2 ^ 255)) (fun q a => G q = a) (Tow.chain 64) r ∧
      (tow.sys (Fin 256 → Bool) (2 ^ 255) (2 ^ 255)).Check r b :=
  (tow.shapes ⟨fun _ _ _ _ _ => ⟨0, _, rfl⟩, fun _ => ⟨_, rfl⟩⟩).1
/-- All hypotheses of anchors_sound: a tree of 2^14 anchors, and the lift of any one of them to the anchor over the root. -/
theorem anchors_premises (a : ℕ → fmt.Hash) (i : Fin (2 ^ 14)) (st : fmt.Hash) :
    let lv := fun k => fmt.circ (a k)
    let z := (st, fmt.node lv 14 0)
    fmt.one ≠ 0 ∧ fmt.TrueTree (fmt.olds lv) (fmt.nodes lv) (fmt.pairs lv) ∧
      (∃ s, fmt.Anchors (lv i) (fmt.circ (fmt.h (fmt.pair 2 z))) s) ∧ fmt.nodes lv (fmt.da + 1) z.2 :=
  ⟨tow.β.ne_zero 0, fmt.trueTree _, fmt.lifts a i st, 0, by simp, rfl⟩
end Fixed
end TapeTheorems.Nesting
#print axioms TapeTheorems.Nesting.Fixed.types_meet
#print axioms TapeTheorems.Nesting.Fixed.setting_one_premises
#print axioms TapeTheorems.Nesting.Fixed.chain_built
#print axioms TapeTheorems.Nesting.Fixed.anchors_premises
