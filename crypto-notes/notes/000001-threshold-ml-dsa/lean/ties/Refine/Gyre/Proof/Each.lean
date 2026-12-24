import Refine.Gyre.Statement.Each
import Refine.Gyre.Proof.ManyPlayed
import Refine.Gyre.Proof.Raw
import Gyre.Party.Many.Proof.Each
/-! # The bounds under a cap for each process hold on the code -/
noncomputable section
namespace Refine.Gyre.Each
open Classical Common gyre
open _root_.Gyre _root_.Gyre.Party.Many

theorem unforgeable_of (h : Party.Many.Each.Unforgeable) : Unforgeable := fun w p κ K X enc₀ 𝒜 NG N Q a F G L k x =>
  ⟨fun pre => (Many.played w p κ K X false NG N 𝒜 k x).trans_le ((h p κ K _ _ _ _ enc₀ 𝒜 NG N Q a F G L).1 pre),
    fun pre => (Many.played w p κ K X true NG N 𝒜 k x).trans_le ((h p κ K _ _ _ _ enc₀ 𝒜 NG N Q a F G L).2 pre)⟩
theorem highBits_of (h : Party.Many.Each.HighBits) : HighBits := fun w p κ K X enc₀ 𝒜 wide NG N Q a F G L n pre R k x ok =>
  have h := h p κ K _ _ _ _ enc₀ 𝒜 wide NG N Q a F G L n pre R ok
  ⟨(Many.played w p κ K X wide NG N 𝒜 k x).trans_le h.1, h.2⟩
theorem toStandard_of (hE : Expands) (hU : Party.Many.Each.Unforgeable) : ToStandard := by
  intro w p κ K X enc₀ 𝒜 wide NG N Q a F G n pre R k x ok B
  have step g := Standard.toStandard (X := Fips204.real) (b := Mldsa.used) (by decide) pre R n N false (B g) (Party.Many.asks p κ K H E Ends enc₀ _ wide N _ g)
  refine ⟨(Party.Many.onBytes_le (E := E) _ 𝒜 fun rho t _ _ v => accepted_of hE rho t v).trans ((Many.played w p κ K X wide NG N _ k x).trans_le
    ((hU.either ok).trans (add_le_add_left ?_ _))), fun g => (step g).2⟩
  have all := Finset.sum_le_sum fun g (_ : g ∈ Finset.range NG) =>
    (swap_euf H _ _ overrun (same_matrix hE) Mldsa.used.tries (B g)).trans (add_le_add_left (step g).1 _)
  rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at all
theorem rawSpread : RawSpread := fun _ _ h k n => Raw.go_calls (fun _ => rfl) (fun _ _ => rfl) (h k n)
end Refine.Gyre.Each
