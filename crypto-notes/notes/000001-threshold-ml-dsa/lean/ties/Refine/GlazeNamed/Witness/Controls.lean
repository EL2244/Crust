import Refine.GlazeNamed.Proof.InBytes
import Glaze.Centred.Proof.Check.Listing
import Glaze.Centred.Game.Fixed.Series
import Fips204.Proof.Derived.Ideal
/-! # The carried game can be won, and its premises hold at the caps -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

theorem canWin : CanWin := fun Y K => by
  have ne (z : Y.Point) : ∃ v, v ∈ (Streams.laws₈ Y.N z).support := (Streams.laws₈ Y.N z).support_nonempty
  choose g₀ hg using ne
  let g : Y.Tables := fun | .inl (.inl (.inl _)) => (fun _ => 0 : Out) | z => g₀ z
  have hd : Y.Drawn g := fun z => by
    rcases z with ((x | z) | z) | z
    · exact (show (fun _ => 0 : Out) ∈ (Common.unif Out).support from by simp [Common.unif])
    · exact hg _
    · exact hg _
    · exact hg _
  let s : Common.Sig := ⟨Common.take 48 fun _ => 0, 0, fun _ => false⟩
  have v : Fips204.Derived.Valid s := ⟨by show ((List.ofFn _).take 48).length = 48; rw [List.length_take, List.length_ofFn]; rfl, by
    have : Common.size (Common.centred s.z) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)
      simp [s, Common.centred]
    omega, by simp [s, Common.weight]⟩
  refine ⟨g, fun _ => .ret ([], Fips204.encodeSig s), hd, ?_⟩
  have w (k : Public) : Wins g k ([], Fips204.encodeSig s) {} := by
    refine .inr ⟨?_, nofun⟩
    rw [Fips204.Derived.decode_encode v]
    show PMF.pure ((Common.size (Common.centred s.z) < 524288 - 196 ∧ s.ct = Common.take 48 (fun _ => 0)) ∧ Common.weight s.h ≤ 55) = _
    exact congrArg PMF.pure (eq_true ⟨⟨v.2.1, Eq.refl (Common.take 48 fun _ => 0)⟩, v.2.2⟩)
  unfold wins
  simp only [lawWith, PMF.pure_map, eq_true (w _), PMF.bind_const, PMF.pure_apply_self]

theorem closedMet : ClosedMet := by
  intro ρ h
  obtain ⟨a, b, st⟩ := Fixed.Main.startsExist
  have f : ∀ ρ ∈ rows, 0 < ρ.T ∧ ρ.T ≤ ρ.T' ∧ ρ.T' ≤ ρ.N := by decide +kernel
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Party ρ))) (n := ρ.T - 1) (by have := f ρ h; simp; omega)
  obtain ⟨L, ⟨c1, c2, ⟨r, hr, z, hz, c3⟩, -⟩, -⟩ := Centred.tableFits.2.2.2 ρ h
  let l : Listing ρ := ⟨L.numbers, []⟩
  obtain ⟨onRows, -, sound⟩ := Centred.listSound ρ h l fun _ _ _ => 0
  obtain ⟨R, sound⟩ := sound fun _ _ => rfl
  have size : (l.dealer fun _ _ _ => 0).size r = z := by show (ρ.find r).getD _ = z; rw [hz]; rfl
  have sized : ρ.T ≤ z.T' ∧ z.T' ≤ ρ.N := size ▸ (f _ (onRows r)).2
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Party ρ))) (n := z.T') (by simpa using sized.2)
  obtain ⟨i, hi, out⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := U) (t := S) (by have := (f ρ h).1; omega)
  refine ⟨a, b, st, l, ⟨c1, c2, ⟨r, hr, z, hz, c3⟩, .nil, nofun⟩, fun _ _ _ => 0, R, ⟨U, hU⟩, sound.rate, cratedMet _ h onRows, ?_,
    ⟨i, S, (r, 0), out, hi, r, rfl, hS.trans (congrArg Size.T' size.symm), ⟨hr, .inl rfl⟩, ⟨fun _ => ?_, fun _ => rfl⟩, hr, .inl rfl⟩,
    fun _ => .ret ([], []), fun _ => ⟨trivial, trivial⟩⟩
  · show (Numbers.proved R (2 ^ 72) (2 ^ 64) (2 ^ 127 + 2 ^ 17 * 2 ^ 99) (2 * 2 ^ 99)).unnamed.total ≤ 2 ^ 128
    norm_num [Numbers.total, Numbers.unnamed, Numbers.proved]
  · exact fun e => c3 ((congrArg Size.dev₀ size.symm).trans e)

end Refine.Glaze.Play
