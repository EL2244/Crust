import Refine.Glaze.Witness.Crate
import Refine.Glaze.Witness.Chunks
import Glaze.Game.Heavy.Main
/-! # A game under the premises of the joined bound that three calls win -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function glaze
open Common (Bytes Prog Out call)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
set_option maxRecDepth 8000

def hash₈ {Y : Setup} (x : Bytes) : Prog (Asked₈ Y) (Shown₈ Y) Out :=
  call (R := Shown₈ Y) (.inl ⟨.inl (.inl ⟨.inl (.inl x), rfl, rfl⟩), fun _ => nofun⟩)
def forge₈ (Y : Setup) : Chunker Y := fun x => do
  let mu ← Common.digest hash₈ x.1.1.pk []
  let o ← hash₈ (mu ++ Common.w1Encode fun _ => Common.useHint false 0)
  pure ([], Fips204.encodeSig ⟨Common.take 48 o, 0, fun _ => false⟩)
theorem wide₈ (Y : Setup) : (forge₈ Y).wide = forgeBytes Y := rfl

theorem wonUnder : WonUnder := by
  intro ρ h
  obtain ⟨a, b, -, U, -, -, -, sh, -, -⟩ := crateMet ρ h
  let Δ : Dealer ρ := ⟨fun _ _ _ => 0, fun _ => 0, fun d => d.secret = 0, fun _ => False⟩
  let p := (deal ρ).toOuterMeasure {d | Δ.pass d}
  have p0 : p ≠ 0 := by
    rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    exact fun d => d (zero_all ρ) (by show Deal.secret _ = 0; simp [Deal.secret])
  have p1 : p ≤ 1 := (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))
  have t0 : 0 < p.toReal := ENNReal.toReal_pos p0 (ne_top_of_le_ne_top ENNReal.one_ne_top p1)
  have t1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top p1
  have r1 : 1 ≤ p.toReal⁻¹ := one_le_inv_iff₀.2 ⟨t0, t1⟩
  have cap : (Numbers.proved 0 0 3 0).total ≤ 2 ^ 180 := by norm_num [Numbers.total, Numbers.proved]
  obtain ⟨r₀, -, -, sp⟩ := written_specified h (fun _ => True) (Qa := 0) (Qs := 0) (Nat.zero_le _) (Nat.zero_le _) cap
  let n : Numbers := { Numbers.proved 0 0 3 0 with R := p.toReal⁻¹ }
  let Y : Setup := ⟨ρ, Δ, .spec ρ.T ρ.dev₂, Heavy.sampler ρ (2 ^ 19),
    fun x κ => (.ofFn (Spec.shape ρ a b x κ).1, .ofFn (Spec.shape ρ a b x κ).2), 2 ^ 40, U.1, n, 0⟩
  have sound : Δ.Sound n.R := ⟨fun _ _ _ _ f => f.elim, mul_inv_cancel₀ t0.ne'⟩
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := sp.caps.counts
  have spec : Y.G.Specified Y.n := Heavy.specifies ρ h Δ _ (2 ^ 19) n le_rfl sound ⟨sp.caps.figures, c1, c2, c3, c4, c5, r1⟩ le_rfl
  obtain ⟨K⟩ := readable Y h
  refine ⟨Y, K, forge₈ Y, U, rfl, spec, subset_rfl, sh, rfl, fun _ => ⟨⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, le_rfl, cap, ?_⟩
  rw [wide₈]
  exact chance_one rfl _

end Refine.Glaze.Play
