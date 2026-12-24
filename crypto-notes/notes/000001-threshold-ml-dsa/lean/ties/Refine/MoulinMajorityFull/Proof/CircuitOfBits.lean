import Refine.MoulinMajorityFull.Proof.CircuitCoinParts
open Moulin
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {c : Program} {m : Prog}

structure BitsAt (x : circuit.Coin) (B : ℕ) : Prop where
  numbers : ∀ i < 12, wv x.numbers.val[i]! = Wv.run (B + 46 * i) 46
  noise : wv x.noise = Wv.run (B + 552) 124
  candidates : ∀ k < 2, wv x.candidates.val[k]! = Wv.run (B + 676 + 44 * k) 44
  pairs : x.pairs.val = []
  comparisons : segsOf x.comparisons = []
  bounds : x.bounds.val = Usize.max
  sets : ∀ k < 2, ∀ s < 128, setWire x.sets.val[k]! s = missing

theorem coin_of_bits_spec (c : Program) {v : program.Wires} {B : ℕ} (hv : wv v = Wv.run B 764) (hB : B + 764 < 2 ^ 32) :
    circuit.Coin.of_bits v ⦃ x => BitsAt x B ⦄ := by
  unfold circuit.Coin.of_bits NUMBERS NUMBER_BITS NOISE_BITS CANDIDATE_BITS
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with parts_spec c 12#usize hv 0#usize 46#usize (by simp) (by omega) as ⟨a1, ha1⟩
  step with slice_run c hv as ⟨z, hz⟩
  step with parts_spec c 2#usize hv i3 44#usize (by simp; omega) (by omega) as ⟨a2, ha2⟩
  step as ⟨k, hk⟩
  refine ⟨by simpa using ha1, by simpa [h1, h2, h3] using hz, by simpa [h2, h3] using ha2, by simp, hk, by simp, fun k hk s hs => ?_⟩
  have one : setWire (Array.repeat 128#usize circuit.MISSING) s = missing := by
    rw [setWire, Array.repeat_val, getElem!_pos _ s (by simpa using hs), List.getElem_replicate, missing_val]
  interval_cases k <;> exact one

theorem CoinBits.of_at {x : circuit.Coin} {B : ℕ} {b : ℕ → Fp} (hx : BitsAt x B) (has : m.Has (Wv.run B 764) 764 fun _ => b)
    (ready : ¬ m.Waits (Wv.run B 764)) : CoinBits m x B b :=
  ⟨hx.numbers, hx.noise, hx.candidates, has, ready⟩

theorem good_in_spec (s : Slice U64) {n : ℕ} {y : ℕ → Fp} (fs : Fps s.val n y) :
    circuit.Coin.good_in s ⦃ r => if ∀ k < n, y k = 0 ∨ y k = 1 then ∃ o, r = .Ok o ∧ o.map (·.val) = (List.range n).find? (y · = 1)
      else r = .Err (.Failed .SquareOrBit) ⦄ := by
  unfold circuit.Coin.good_in
  step with are_bits_spec s n _ fs as ⟨b, hb⟩
  step as ⟨r, hr⟩
  subst hr
  split
  · next q =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with first_one_spec s n _ fs as ⟨o, ho⟩
    rw [if_pos (hb.1 q)]; exact ⟨o, rfl, ho⟩
  · next q =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    simp only [core.convert.FromSame.from, spec_ok]
    rw [if_neg (mt hb.2 q)]; trivial

end Refine.MoulinMajorityFull.Circ
