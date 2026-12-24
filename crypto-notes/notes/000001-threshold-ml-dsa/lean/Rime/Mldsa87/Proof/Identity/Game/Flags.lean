import Rime.Mldsa87.Proof.Flags.Top
import Rime.Mldsa87.Proof.Identity.Game.Top
import Rime.Mldsa87.Statement.IdentityFlags
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.Identity
variable {ρ : Row} {W : World ρ.n}
theorem three {E : Premise → Prop} (mono : ∀ P P' : Premise, (∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) →
    E P → E P') (h : E fun o A v => Pos v ∧ v.Bounds o A) : Three E :=
  ⟨h, mono _ _ (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) h,
    mono _ _ (by
      rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩
      exact ⟨pos_looks meetsLooks q d h, (meetsLooks.2.1 _ _ _ _ _ F q d h c).1⟩) h⟩
theorem flags_of (H : Identity.Hop) : FlagsClaims := by
  refine ⟨three (fun P P' h E ρ hρ W C' ld y f oy δ d x k weak v N u ok un => have b := E ρ hρ W C' ld y f oy δ d x k weak v N u ok un
      ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw whole A p => b.2 w hw whole A (h _ _ _ _ _ _ _ p)⟩)
      fun ρ hρ W C' ld y f oy δ d x k weak v N u ok un => ?_,
    fun ρ hρ W C' ld y f oy δ d x k weak N u ok un w hw whole A out m =>
      (Flags.printed_eq ((steadies ρ W).2 w hw.masked whole) ..).trans_le
      (printed_of H ρ hρ W C' ld y f oy δ d x k weak N u ok un w hw.masked whole _ out ((Flags.passes ρ W _ _ A).2.1 N m))⟩
  obtain ⟨a, b⟩ := bound_of H ρ hρ W C' ld y f oy δ d x k weak v N u ok un
  have s := steadies ρ W
  have n (Φ A) := (Flags.passes ρ W Φ (Output ρ W) A).2.1 N
  have g (Φ A) := (Flags.passes ρ W Φ (Output ρ W) A).1 v
  refine ⟨fun A p m => ?_, fun w hw whole A p m => ?_⟩
  · exact (Flags.chance_eq s.1 ..).trans_le (a _ ⟨p.1, g _ A p.2⟩ (n _ A m))
  · have c := b w hw.masked whole _ ⟨p.1, g _ A p.2⟩ (n _ A m)
    exact ⟨(Flags.chance_eq (s.2 w hw.masked whole) ..).trans_le c.1, (Flags.chance_eq (s.2 w hw.masked whole) ..).trans_le c.2⟩
end Rime.Mldsa87.MaskedForm.Model.Identity
