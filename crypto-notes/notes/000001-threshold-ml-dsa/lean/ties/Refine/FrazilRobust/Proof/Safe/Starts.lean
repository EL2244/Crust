import Refine.FrazilRobust.Proof.Safe.Served.Dense
import Refine.FrazilRobust.Proof.Holder
import Refine.FrazilRobust.Proof.Certificate
import Refine.Frazil.Proof.Joined
import Refine.Frazil.Proof.Joined.Holds
import Refine.SeedEngine.Proof.Sealed.Setup
/-! # A set-up, a key generation and a judge return -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical

theorem startsReturn [X : Ext] : StartsReturn := by
  intro aes out H seed fresh few
  have W := out.1.words
  obtain ⟨a, b, -⟩ := starts_holds W H seed fresh few
  refine ⟨fun κ t j kems kem hκ _ l1 l2 => ?_, fun k hk => ?_, fun g t v hg ht => ?_⟩
  · rw [a t j kems kem (digestOf (claimsDigest H)) (bytes_digestOf (by simp [claimsDigest, digest]))]
    split
    · exact (spec_imp_exists (SeedEngine.Proof.Sealed.beginsFirm_holds.2 W κ hκ t j kems _ kem fresh l1 l2)).imp fun _ => And.left
    · exact ⟨_, rfl⟩
  · rw [b k]
    split
    swap; · exact ⟨_, rfl⟩
    have S := (Keygen.Proof.startsOn_holds W).2.1 none k fresh (.inr ⟨rfl, hk.either⟩)
    by_cases c : ∃ p, Tabled p ∧ p.firm ∧ p.f = k.terms.f
    swap; · exact ⟨_, S.1 c⟩
    obtain ⟨p, x, y, z⟩ := c
    obtain ⟨_, e, -⟩ := spec_imp_exists (Joined.keyPlansOn Joined.engine W p k.terms fun _ => Joined.firm_onAllSets x y)
    exact (spec_imp_exists (S.2 p _ x y z e)).imp fun _ => And.left
  · have J := (judges_holds aes out.1 g t v hg ht).2 H few
    split at J
    · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (Served.named_some out.2.2.1 g t (boardOf g H) (bytes v.val))
      exact (spec_imp_exists (J x e)).imp fun _ => And.left
    · exact (spec_imp_exists J).imp fun _ => And.left

end Refine.FrazilRobust.Proof
