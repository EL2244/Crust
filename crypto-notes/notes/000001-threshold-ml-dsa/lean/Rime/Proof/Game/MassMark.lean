import Rime.Proof.Game.MassMarkBase
import Rime.Proof.Game.RarePlan
open Common.Hop Rime.Encoding
noncomputable section
namespace Rime.Model
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G}
theorem typed_marks (h : (pieceSets G).length ≤ 256) : (typed T).Marks (fun _ => true) fun z => {r | Zero z r} where
  mass z _ := by
    rcases z with x | _ | _ | _
    · cases x
      case pad => exact pad_mass
      case dealDraw a x => cases x <;> first | exact seed_mass | simp [Zero]
      case image V i si => exact image_mass ((List.length_filter_le ..).trans h)
      case box =>
        by_cases e : 0 < G.width
        · exact le_trans (MeasureTheory.measure_mono fun o ho => ho.2) (head_mass (L := 32 * G.width) (by omega))
        · simp [Zero, e]
      all_goals simp [Zero]
    all_goals simp [Zero]
  count z := calls_one _
  link z := .inr ⟨z, id, rfl, rfl, fun _ h => h⟩
def rareAt (G : Setting) (L : ℕ) (y : Bytes) : Set (B L) :=
  if y.length = 202 then {o | ∃ k : Fin (pieceSets G).length, (Whole.stream o).wide (64 + 4416 * k) = 0}
  else {o | ∀ k, k.val < 32 → o k = 0}
theorem rareAt_mass {L : ℕ} (h : (pieceSets G).length ≤ 256) (l : 64 + 4416 * (pieceSets G).length ≤ L) (y : Bytes) :
    (unif (B L)).toOuterMeasure (rareAt G L y) ≤ .ofReal (1 / 2 ^ 256) := by
  unfold rareAt; split_ifs
  exacts [wide_mass h l, head_mass (by omega)]
theorem head_of {L m : ℕ} {o : B L} (h : ∀ i : Fin m, i.val < 32 → (Whole.stream o).cut 0 m i = 0) (l : 32 ≤ m) (k : Fin L)
    (hk : k.val < 32) : o k = 0 := by
  simpa [Stream.cut, Whole.stream] using h ⟨k, by omega⟩ hk
theorem reads (C : Whole.Coding T) (pre : MaskedForm C.w.pre) (z : Ora T) : (∀ r, ¬ Zero z r) ∨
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
      rw [rareAt, if_neg (by
        rcases pre with pre | pre <;> (simp [Whole.Coding.code, input, frame, ascii, le64_length, dealParts, pre]; decide))]
      exact head_of (m := 48) (fun i _ => congrFun b i) (by omega)
    case image V i si =>
      refine .inr ⟨_, rfl, fun o ⟨k, b⟩ => ?_⟩
      rw [rareAt, if_pos (by
        rcases pre with pre | pre <;> (simp [Whole.Coding.code, input, frame, ascii, le64_length, le16, pre]; decide))]
      exact ⟨⟨k, k.2.trans_le (List.length_filter_le ..)⟩, b⟩
    case box a b =>
      refine .inr ⟨_, rfl, fun o ⟨a, b⟩ => ?_⟩
      rw [rareAt, if_neg (by simp [Whole.Coding.code, input, frame, ascii, le64_length]; decide)]
      exact head_of b (by omega)
    all_goals exact .inl fun _ => id
  all_goals exact .inl fun _ => id
section
variable (C : Whole.Coding T) (pre : MaskedForm C.w.pre) (h : (pieceSets G).length ≤ 256) (l : 64 + 4416 * (pieceSets G).length ≤ C.L)
include pre h l
theorem bytes_marks (whole : Bool) : (bytes C whole).Marks (fun | .o _ => true | .a _ => false)
    fun | .o y => rareAt G C.L y | .a _ => ∅ where
  mass | .o y, _ => rareAt_mass h l y | .a _, e => nomatch e
  count z := by cases z <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  link z := (reads C pre z).imp_right fun ⟨x, e, u⟩ => by
    subst e; exact ⟨.o (C.code (.h x)), fun o => C.reading (Whole.stream o) (.h x), rfl, rfl, u⟩
theorem both_marks : (both C).Marks (fun | .inr (.o _) => true | _ => false)
    fun | .inr (.o y) => rareAt G C.L y | _ => ∅ where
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
theorem rows_parties : ∀ ρ ∈ allowed, ρ.n ≤ 8 := by decide +kernel
theorem marked : Marked := fun ρ hρ W => by
  have h : (pieceSets (setting ρ W)).length ≤ 256 := (List.length_filterMap_le ..).trans (by
    rw [List.length_range]; exact Nat.pow_le_pow_right (n := 2) (j := 8) (by omega) (rows_parties ρ hρ))
  refine ⟨⟨_, _, typed_marks h⟩, fun w hw => ?_⟩
  have l : 64 + 4416 * (pieceSets (setting ρ W)).length ≤ (code w).L := by
    show _ ≤ 100 + 4416 * (pieceSets (setting ρ W)).length + _ + _; omega
  exact ⟨fun whole => ⟨_, _, bytes_marks _ hw.2.2 h l whole⟩, _, _, both_marks _ hw.2.2 h l⟩
end Rime.Model
