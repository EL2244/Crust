import Rime.OpenForm.Proof.Plan
import Rime.Proof.Game.MassMark
/-! # A zero output of the hash lies in a rare set of its cell -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Shared.Games Shared.GamesRime Common Common.Hop Rime.Encoding Rime.Model
section
variable {G : Setting} {T : Signer G} (C : Whole.Coding T) (pre : C.w.pre = "rime/open-65/")
include pre
theorem reads (z : Ora T) : (∀ r, ¬ Zero z r) ∨
    ∃ x, z = .h x ∧ ∀ o : B C.L, Zero z (C.reading (Whole.stream o) z) → o ∈ rareAt G C.L (C.code z) := by
  rcases z with x | _ | _ | _
  · cases x
    case pad p =>
      refine .inr ⟨_, rfl, fun o ⟨k, a, b⟩ => ?_⟩
      rw [rareAt, if_neg (by simp [Whole.Coding.code, input, frame, ascii, le64_length]; decide)]
      refine head_of (m := 32) (fun i _ => ?_) le_rfl
      simpa [Whole.Coding.reading, Encoding.read, a] using congrFun b i
    case dealDraw a x =>
      cases x <;> try exact .inl fun _ => id
      refine .inr ⟨_, rfl, fun o b => ?_⟩
      rw [rareAt, if_neg (by simp [Whole.Coding.code, input, frame, ascii, le64_length, dealParts, pre]; decide)]
      exact head_of (m := 48) (fun i _ => congrFun b i) (by omega)
    case image V i si =>
      refine .inr ⟨_, rfl, fun o ⟨k, b⟩ => ?_⟩
      rw [rareAt, if_pos (by simp [Whole.Coding.code, input, frame, ascii, le64_length, le16, pre]; decide)]
      exact ⟨⟨k, k.2.trans_le (List.length_filter_le ..)⟩, b⟩
    case box a b =>
      refine .inr ⟨_, rfl, fun o ⟨a, b⟩ => ?_⟩
      rw [rareAt, if_neg (by simp [Whole.Coding.code, input, frame, ascii, le64_length]; decide)]
      exact head_of b (by omega)
    all_goals exact .inl fun _ => id
  all_goals exact .inl fun _ => id
theorem both_marks (h : (pieceSets G).length ≤ 256) (l : 64 + 4416 * (pieceSets G).length ≤ C.L) :
    (both C).Marks (fun | .inr (.o _) => true | _ => false) fun | .inr (.o y) => rareAt G C.L y | _ => ∅ where
  mass | .inr (.o y), _ => rareAt_mass h l y | .inr (.a _), e => nomatch e | .inl _, e => nomatch e
  count z := by
    cases z
    case a rho =>
      exact calls_le (m := 0) (calls_each (n := 5 * 0) fun _ => calls_each fun _ => ⟨le_rfl, fun _ => trivial⟩)
        (fun _ => trivial) (by omega)
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  link z := (reads C pre z).imp_right fun ⟨x, e, u⟩ => by
    subst e; exact ⟨.inr (.o (C.code (.h x))), fun o => C.reading (Whole.stream o) (.h x), rfl, rfl, u⟩
end
theorem lines_parties : ∀ ℓ ∈ lines, ℓ.n ≤ 8 := by decide
theorem marked {ℓ : Line} (hℓ : ℓ ∈ lines) {W : World ℓ.n} (w : Wire (Open.setting ℓ W)) (hw : Whole.Wired w "rime/open-65/") :
    ∃ watch rare, (shakes w).Marks watch rare := by
  have h : (pieceSets (Open.setting ℓ W)).length ≤ 256 := (List.length_filterMap_le ..).trans (by
    rw [List.length_range]; exact Nat.pow_le_pow_right (n := 2) (j := 8) (by omega) (lines_parties ℓ hℓ))
  have l : 64 + 4416 * (pieceSets (Open.setting ℓ W)).length ≤ (Whole.codeOpen w).L := by
    show _ ≤ 100 + 4416 * (pieceSets (Open.setting ℓ W)).length + _ + _; omega
  exact ⟨_, _, both_marks _ hw.2.2 h l⟩
end Rime.Tie.OpenTie.Outer
