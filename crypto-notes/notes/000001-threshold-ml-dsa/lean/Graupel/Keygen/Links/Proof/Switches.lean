import Graupel.Keygen.Links.Proof.Plan
import Graupel.Keygen.Links.Proof.Both
import MoulinUnaided.Proof.EngineWire.Tags
/-! # Tags, commitments, pads and G become ideal, one part at a time -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common Whole
open MoulinUnaided (Bits)
open scoped ENNReal
variable {Λ : Tools} (N : ℕ) (C : Finset Party)

/-- The tests of tags, or else the calls for commitments and of G. -/
def mark (b : Bool) : Piece Λ → Bool
  | .inr (.inl (.test ..)) => b
  | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr (.inl (.G _))))) => !b
  | _ => false
theorem calls_answer (b late : Bool) (x : (Oracle ⊕ Stream) ⊕ Prim Λ) (w : Lay Λ) :
    (Lay.answer N C late x w).Calls (mark b) (1 * (cond b (isTest Λ) (isVow Λ) x).toNat) := by
  have st (i j y o n) : (w.stream C i j y o).Calls (mark b) n := .ite trivial ⟨Nat.zero_le _, fun _ => trivial⟩
  have pd (y n) : (padding (Λ := Λ) y).Calls (mark b) n := ⟨Nat.zero_le _, fun _ => trivial⟩
  have vw (y) : (vowing (Λ := Λ) y).Calls (mark b) (1 * (!b).toNat) := ⟨(one_mul _).ge, fun _ => trivial⟩
  rcases x with z | x
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  cases x with
  | link => trivial
  | pad => exact (pd _ 0).bind_le (fun _ => (pd _ 0).map) (Nat.zero_le _)
  | tag => exact .map (.ite trivial ⟨Nat.zero_le _, fun _ => trivial⟩)
  | test i j e h t =>
    refine .map (.ite (.map ?_) ⟨by cases b <;> exact le_rfl, fun _ => trivial⟩)
    cases e
    exacts [trivial, ⟨Nat.zero_le _, fun _ => trivial⟩, trivial, trivial]
  | point => exact .map (.ite (st ..) (st ..))
  | encrypt | decrypt | stored => exact .map (st ..)
  | masks | errors | coinKey => exact .map ⟨Nat.zero_le _, fun _ => trivial⟩
  | vow i h x =>
    refine .mono (a := 1 * (!b).toNat) (.ite (vw _).map ?_) (by cases b <;> exact le_rfl)
    refine (pd _ 0).bind_le (fun _ => ?_) (zero_add _).le
    cases late
    · exact (pd _ 0).map.bind_le (fun _ => (vw _).map) (zero_add _).le
    · exact (vw _).map
  | reveal i =>
    refine .mono (a := 1 * (!b).toNat) ?_ (by cases b <;> exact le_rfl)
    rw [Lay.answer]; split
    exacts [trivial, (pd _ 0).bind_le (fun _ => (vw _).map) (zero_add _).le]
  | G x => exact .mono (a := 1 * (!b).toNat) (.map (.ite ⟨(one_mul _).ge, fun _ => trivial⟩ (vw _))) (by cases b <;> exact le_rfl)
/-- The program over the parts has a form with few marked calls on every path. -/
theorem laid_calls (b late : Bool) {Z : Steps Λ Prop} {n : ℕ} (hZ : Law.Calls (cond b (isTest Λ) (isVow Λ)) Z n) :
    ∃ P : Pieces Λ Prop, P.Calls (mark b) n ∧ (laid N C late Z).Same P := by
  obtain ⟨Z', c, e⟩ := prune hZ
  refine ⟨laid N C late Z', ?_, (e.serve _ _).left _⟩
  exact (c.serve (calls_answer N C b late) _).bind_le (b := 0) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (by omega)
theorem worth_same {σ₁ σ₂ σ₃ : Type} {tags vows pads prints reads} {a : σ₁} {b : σ₂} {c : σ₃} {P P' : Pieces Λ Prop} (e : P.Same P') :
    worth tags vows pads prints reads a b c P = worth tags vows pads prints reads a b c P' := by
  rw [worth, worth, Channels.win, e]; rfl
theorem card_Key : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card Key = 256 ^ 32 := by simp [Key, ByteString]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

theorem hides (h : Vows.Claim) : Hides := fun Λ N C Z n t hn ht => by
  obtain ⟨P, c, e⟩ := laid_calls N C true false hn
  obtain ⟨P', c', e'⟩ := laid_calls N C false false ht
  have tags : realParts N C true true false Z ≤ realParts N C false true false Z + n / 2 ^ 256 := by
    simp only [realParts, worth_same e]
    refine Gap.right _ _ (Gap.left _ _ fun A hA => ?_) P c
    rw [← card_Key, div_eq_mul_inv]
    exact MoulinUnaided.EngineWire.Tags.win_le A (hA.of_le fun x => by cases x <;> exact id) _
  have vows : realParts N C false true false Z ≤ realParts N C false false false Z + 2 * t ^ 2 / 2 ^ 512 := by
    simp only [realParts, worth_same e']
    refine Gap.right _ _ (Gap.right _ _ (Gap.right _ _ (Gap.left _ _ fun A hA => ?_))) P' c'
    rw [← card_Dig]
    exact h _ _ _ _ _ A t hA
  exact tags.trans ((add_le_add_left vows _).trans_eq (by ring))

theorem plants (h₁ : Named.Claim) (h₂ : Prints.Claim) (h₃ : Plant.Claim) : Plants := fun Λ N C Z t ht => by
  obtain ⟨P, c, e⟩ := laid_calls N C false true ht
  simp only [realParts, idealParts, worth_same e]
  refine (Gap.right _ _ (Gap.right _ _ (Gap.left (ε := 0) _ _ fun A _ => (h₁ _ _ _ _ A).trans_eq (add_zero _).symm)) P c).trans ?_
  rw [add_zero]
  refine (Gap.right _ _ (Gap.right _ _ (Gap.right _ _ (Gap.right _ _ (Gap.left _ _ fun A hA =>
    h₂ _ _ _ _ _ A t (hA.of_le fun x => by cases x <;> exact id))))) P c).trans ?_
  rw [card_Dig]
  exact add_le_add_left (Mix.right _ _ (Mix.right _ _ (Mix.right _ _ (Mix.right _ _ (Mix.right _ _ (h₃ _ _ _ _))))) P).le _
end Graupel.Keygen.Links
