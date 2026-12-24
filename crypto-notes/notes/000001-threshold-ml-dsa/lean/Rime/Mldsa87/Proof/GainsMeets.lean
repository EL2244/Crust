import Common.Hops.Proof.PassMeets
import Rime.Mldsa87.Proof.Gains
import Rime.Proof.Lemmas.All
open Common Common.Hop.Pass
noncomputable section
namespace Rime.More
open Classical Function Common

theorem pairs_nonneg (N : ℕ) : (0 : ℝ) ≤ N * (N - 1) := by
  rcases Nat.eq_zero_or_pos N with z | z
  · simp [z]
  · have : (1 : ℝ) ≤ N := by exact_mod_cast z
    exact mul_nonneg (by linarith) (by linarith)
theorem back_counted {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {q : ℕ} (h : Law.Calls o p q) (k n : ℕ) (μ : ℝ) :
    BackBy o p k n μ 0 ((k * q + n) * μ) := fun Q' X R' Y W fits Z V C out ok _ hid => by
  have := Hide.countedHidden _ _ _ _ _ _ _ C (W.run p) out (k * q + n) μ ok hid (relayed.1 _ _ _ _ _ _ _ _ _ _ _ _ _ fits h)
  push_cast at this
  exact chains.1 _ _ _ (by linarith [(abs_le.1 this).1])
theorem meets : Meets := by
  intro I Q α R o
  refine ⟨fun A q h => ?_, fun A q d h hA => ?_⟩
  · have c := relayed.2 _ _ _ _ A o q h
    refine ⟨fun k n => ⟨fun M hM => ⟨le_rfl, ?_, (Common.counted.2.2 _ _ _ _ q k n 0 M 0 c).2 hM⟩,
      fun μ hμ => ⟨le_rfl, by unfold counted; positivity, back_counted c k n μ⟩⟩, fun rule k n => rule _ _ _ _ q k n c⟩
    have := pairs_nonneg (k * q + n)
    push_cast at this
    exact div_nonneg (div_nonneg this zero_le_two) (Nat.cast_nonneg _)
  · obtain ⟨⟨-, -, -, -, fr, -⟩, -, -, ⟨-, -, -, deep⟩, -⟩ := Quantum.allClaims'''
    obtain ⟨e, caps⟩ := fr _ _ _ _ A o 1 q d h
    replace caps := caps hA
    refine ⟨fun k n => ⟨fun M hM => ⟨by unfold quantum; positivity, le_rfl, ?_⟩,
      fun μ hμ => ⟨by unfold quantum; positivity, by unfold quantum; positivity, ?_⟩⟩, fun rule k n => ?_⟩
    all_goals rw [← e]
    · simpa [quantum] using deep _ _ _ _ 1 q d h caps k n M hM
    · intro Q' X R' Y W fit
      simpa [quantum] using Quantum.Hiding.returnsBy _ _ _ _ _ 1 q d h k n μ caps Q' X R' Y W fit
    · exact rule _ _ _ _ q d h k n caps

variable {I Q : Type} {R : Q → Type}
def handing (R : Q → Type) (i : I) : Relay (Frame.Reply (α := Bool) R I) R :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
    | .start, s => .ret (i, s)
    | .call x, s => .ask (.inl x) fun r => .ret (r, s)
    | .finish b, s => .ret (b, s)⟩
theorem run_handing (B : I → Prog Q R Bool) (i : I) : (handing R i).run (framed B) = B i := by
  have all (p : Prog Q R Bool) : ∀ T, (handing R i).go (inFrame p) () T = p := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw p k ih => exact fun T => congrArg _ (funext fun b => ih b T)
    | ask x k ih => exact fun T => congrArg _ (funext fun r => ih r T)
  exact ((handing R i).run_eq _).trans (all _ _)
theorem fits_handing (B : I → Prog Q R Bool) (i : I) :
    (handing R i).Fits (Frame.mark fun _ => true) (fun _ => true) (fun _ => true) (framed B) 1 0 := by
  have all (p : Prog Q R Bool) : ∀ T, (handing R i).Mine (Frame.mark fun _ => true) (fun _ => true) (inFrame p) () T 0 := by
    induction p with
    | ret a => exact fun _ => trivial
    | draw p k ih => exact fun T b _ => ih b T
    | ask x k ih => exact fun T => ⟨le_rfl, fun r => ih r T⟩
  refine ⟨?_, (handing R i).mine_iff.2 (all _ _)⟩
  rintro (_ | x | b) s hx
  · exact absurd hx (by simp [Frame.mark])
  · exact ⟨.ask (.inl x) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · exact absurd hx (by simp [Frame.mark])
theorem marked : Marked := fun I E _ B w h i => by
  have := h 1 0 E (handing _ i) (fits_handing B i) fun
    | .start, _, _ => trivial
    | .call _, _, _ => ⟨le_rfl, fun _ => trivial⟩
    | .finish _, _, _ => trivial
  rwa [run_handing] at this
end Rime.More
