import Graupel.Flat.Tamper.Main
import Graupel.Flat.Tamper.Seeds.Proof.Game
import Graupel.Flat.Tamper.Seeds.Proof.Hashes
/-! # The top theorems on flat Graupel after the ideal key generation with a tied seed -/
namespace Graupel.Flat
open _root_.Graupel.Flat.Tamper _root_.Graupel.Flat.Tamper.Seeds in
theorem unforgeable_with_tied_seeds : Seeds.Unforgeable := fun f E F T N C ε A qH M tn most few pos blind right b win m => by
  obtain ⟨one, two, counts⟩ := exchanges f Tamper.ideal E F T N C A blind
  have top := unforgeable_after_ideal_keygen E (rehashed f F) T N C ε _ qH M tn most few pos right (counts qH M b)
  have below : Seeds.chance (fun ρ => .pure (f ρ)) Tamper.ideal F T N C win A ≤
      Keygen.forge Tamper.ideal (rehashed f F) T N C (reseeded f Tamper.ideal F T N A) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    exacts [one.le, two.trans_le ((public_counts_after_change E _ T N C _ List.mem_cons_self).2 ..)]
  intro F' B
  have h := (hashes f E F).2 Tamper.ideal T N C B
  have up (n m c : ℝ) : bound n ε (Tamper.outer F' T N C B) m c ≤ bound n ε (advantage (prf F)
      ((Tamper.toPrf Tamper.ideal F' T N C).run B ()) + collision F ((Tamper.toCollision Tamper.ideal F' T N C).run B ())) m c := by
    unfold bound Tamper.outer
    exact add_le_add_left (add_le_add_left (add_le_add_right h _) _) _
  exact ⟨(below.trans top.1).trans (up ..), (below.trans top.2).trans (up ..)⟩
theorem unforgeable_with_shown_coin : Tamper.Seeds.Coin := fun _ _ _ g E F T N C ε A qH M tn most few pos blind right b win m =>
  have one r := unforgeable_with_tied_seeds (g r) E F T N C ε (A r) qH M tn most few pos blind right (b r) win m
  ⟨Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (one r).1 ENNReal.toReal_nonneg,
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (one r).2 ENNReal.toReal_nonneg⟩
theorem tied_seeds_exchanged : Tamper.Seeds.Exchanges ∧ Tamper.Seeds.Laws ∧ Tamper.Seeds.Hashes :=
  ⟨Tamper.Seeds.exchanges, Tamper.Seeds.laws', Tamper.Seeds.hashes⟩
end Graupel.Flat
