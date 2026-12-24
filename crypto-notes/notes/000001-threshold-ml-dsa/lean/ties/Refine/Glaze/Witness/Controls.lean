import Refine.Glaze.Statement.CarriedMore
import Refine.Glaze.Statement.Untailed
import Refine.Glaze.Witness.Carried
import Glaze.Game.Fixed.Series
import Glaze.Game.Proof.Closed
import Refine.Glaze.Witness.World
import Fips204.Proof.Derived.Ideal
/-! # The carried game can be won, and the premises of the join to the code hold -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

theorem canWin : CanWin := fun Y K => by
  have ne (z : Y.Point) : ∃ v, v ∈ (Streams.oracles Y.N z).support := (Streams.oracles Y.N z).support_nonempty
  choose g₀ hg using ne
  let g : Y.Tables := fun | .inl (.inl _) => (fun _ => 0 : Out) | z => g₀ z
  have hd : Y.Drawn g := fun z => by
    rcases z with (x | z) | z
    · exact (show (fun _ => 0 : Out) ∈ (Common.unif Out).support from by simp [Common.unif])
    · exact hg _
    · exact hg _
  let s : Common.Sig := ⟨Common.take 48 fun _ => 0, 0, fun _ => false⟩
  have v : Fips204.Derived.Valid s := ⟨by show ((List.ofFn _).take 48).length = 48; rw [List.length_take, List.length_ofFn]; rfl, by
    have : Common.size (Common.centred s.z) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)
      simp [s, Common.centred]
    omega, by simp [s, Common.weight]⟩
  have w (k : Public) : Wins g k ([], Fips204.encodeSig s) {} := by
    refine .inr ⟨?_, nofun⟩
    rw [Fips204.Derived.decode_encode v]
    show PMF.pure ((Common.size (Common.centred s.z) < 524288 - 196 ∧ s.ct = Common.take 48 (fun _ => 0)) ∧ Common.weight s.h ≤ 55) = _
    exact congrArg PMF.pure (eq_true ⟨⟨v.2.1, Eq.refl (Common.take 48 fun _ => 0)⟩, v.2.2⟩)
  refine ⟨g, hd, ⟨fun _ => .ret ([], Fips204.encodeSig s), ?_⟩, fun _ => .ret ([], Fips204.encodeSig s), ?_⟩ <;> [unfold wins; unfold winsTold] <;>
    simp only [lawWith, PMF.pure_map, eq_true (w _), PMF.bind_const, PMF.pure_apply_self]

theorem ownMet : OwnMet := by
  intro a ea r hr
  have row : IsRow r := .inl ⟨a, ea, hr⟩
  obtain ⟨g, A, K, w⟩ := Witness.world r row Argument.level192 (by simp [Argument.levels])
  let _ := Witness.zeros
  obtain ⟨d, ed, D, S⟩ := Aeneas.Std.WP.spec_imp_exists (rowsHold.1 r row)
  have m := w.made
  have pb : g.row.per_block.val ≤ 2 ^ 10 := by rw [w.row.1]; have := S.sizes.2.2.1; omega
  exact ⟨Witness.zeros, { g with per_block := g.row.per_block }, A, K, Witness.prover, w.row.1,
    ⟨m.row, m.derived, ⟨⟨m.key.1.format, m.key.1.pk, m.key.1.matrix, m.key.1.t1, m.key.1.tr, m.key.1.centre, m.key.1.rho⟩, m.key.2⟩, m.steering,
      m.samplers, m.proof, pb, m.plain⟩, rfl, w.fits⟩
theorem canWinWhole : CanWinWhole := fun Y K => by
  have ne (z : Y.Point) : ∃ v, v ∈ (Streams.oracles Y.N z).support := (Streams.oracles Y.N z).support_nonempty
  choose g₀ hg using ne
  let g : Y.Tables := fun | .inl (.inl _) => (fun _ => 0 : Out) | z => g₀ z
  have hd : Y.Drawn g := fun z => by
    rcases z with (x | z) | z
    · exact (show (fun _ => 0 : Out) ∈ (Common.unif Out).support from by simp [Common.unif])
    · exact hg _
    · exact hg _
  let s : Common.Sig := ⟨Common.take 48 fun _ => 0, 0, fun _ => false⟩
  have v : Fips204.Derived.Valid s := ⟨by show ((List.ofFn _).take 48).length = 48; rw [List.length_take, List.length_ofFn]; rfl, by
    have : Common.size (Common.centred s.z) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)
      simp [s, Common.centred]
    omega, by simp [s, Common.weight]⟩
  refine ⟨g, fun _ => .ret ([], Fips204.encodeSig s), hd, fun h => ?_⟩
  have w (k : Public) : Wins g k ([], Fips204.encodeSig s) {} := by
    refine .inr ⟨?_, nofun⟩
    rw [Fips204.Derived.decode_encode v]
    show PMF.pure ((Common.size (Common.centred s.z) < 524288 - 196 ∧ s.ct = Common.take 48 (fun _ => 0)) ∧ Common.weight s.h ≤ 55) = _
    exact congrArg PMF.pure (eq_true ⟨⟨v.2.1, Eq.refl (Common.take 48 fun _ => 0)⟩, v.2.2⟩)
  unfold winsWhole
  simp only [lawWith, PMF.pure_map, eq_true (w _), PMF.bind_const, PMF.pure_apply_self]

end Refine.Glaze.Play
