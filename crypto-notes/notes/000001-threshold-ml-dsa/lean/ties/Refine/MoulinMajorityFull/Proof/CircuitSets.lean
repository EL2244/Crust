import Refine.MoulinMajorityFull.Proof.CircuitSetsTail
open Moulin MoulinMajority
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

attribute [local irreducible] setsOf
variable {x : circuit.Coin} {B Q : ℕ} {b : ℕ → Fp} {p : Ys → ℕ → Fp} {s : ℕ → Ys → ℕ → Fp}
theorem first_loop_spec (h : Is c m) (hb : CoinBits m x B b) (hp : CoinPairs m x Q p) :
    circuit.Coin.joins_loop0 ⟨0#usize, CANDIDATES⟩ x c ⦃ x' => x' = { x with sets := x'.sets } ∧ ∀ k < 2, ∀ y ∈ made0,
      setWire x'.sets.val[k]! y = singleWire (B + 676 + 44 * k) (Q + 276 + 22 * k) y ⦄ := by
  unfold circuit.Coin.joins_loop0
  have := big
  have len : x.pairs.val.length = 14 := by simpa using congrArg List.length hp.parts
  refine span_loop _ (fun j (x' : circuit.Coin) => x' = { x with sets := x'.sets } ∧ ∀ k < j, ∀ y ∈ made0,
    setWire x'.sets.val[k]! y = singleWire (B + 676 + 44 * k) (Q + 276 + 22 * k) y) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' u _ hi e ⟨h1, h2⟩
    have hi : i.val < 2 := two ▸ hi
    have c1 : u.candidates = x.candidates := by rw [h1]
    have c2 : u.pairs = x.pairs := by rw [h1]
    unfold circuit.Coin.joins_loop0.body NUMBERS
    simp only [e, bind_tc_ok, c1, c2]
    step as ⟨w, hw⟩
    have hw : wv w = Wv.run (B + 676 + 44 * i.val) 44 := by rw [hw, ← getElem!_pos x.candidates.val i.val]; exact hb.candidates _ hi
    step as ⟨j, hj⟩
    step as ⟨v, hv⟩
    have hv : wv v = Wv.run (Q + 276 + 22 * i.val) 22 := by
      have := congrArg (·[j.val]?) hp.parts
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show j.val < x.pairs.val.length by omega),
        List.getElem?_range (show j.val < 14 by omega), Option.map_some, Option.some.injEq] at this
      rw [hv, this, pairAt, numWidth, if_neg (by omega), if_neg (by omega), show j.val - 12 = i.val by omega, add_assoc]
    step as ⟨a, back, ha, hk⟩
    step with first_sets_spec h hw hv
      (fun t ht => by have := hb.has.made (676 + 44 * i.val + t) (by simp only [Wv.run] at ht ⊢; omega); simpa only [get_run, add_assoc] using this)
      (fun t ht => by have := hp.has.made (276 + 22 * i.val + t) (by simp only [Wv.run] at ht ⊢; omega); simpa only [get_run, add_assoc] using this)
      a as ⟨a', e1⟩
    refine ⟨_, rfl, by rw [h1], fun k hk' y hy => ?_⟩
    subst hk
    refine (congrArg (setWire · y) (get_set u.sets i a' k (by simpa using hi))).trans ?_
    by_cases q : k = i.val
    · subst q
      rw [if_pos rfl, e1 y hy]
    · rw [if_neg q, h2 k (by omega) y hy]
  · rintro it it' u e ⟨h1, h2⟩
    unfold circuit.Coin.joins_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun k hk => h2 k (two ▸ hk)⟩
theorem joins1_spec (h : Is c m) (f : m.Fine pts) (hb : CoinBits m x B b) (hp : CoinPairs m x Q p) (w : ¬ m.Waits (Wv.run Q 320))
    (t : m.PreTake false 24) (fit : m.Fits 96) (hc : m.Spare 24) :
    circuit.Coin.joins x c 1#usize ⦃ x' c' => ∃ m' s, Went pts c m c' m' 96 ∧ m.Takes m' 24 ∧ x' = { x with sets := x'.sets } ∧
      CoinSets m' x' made1 s ∧ ∀ ys, Steps pts ys m m' [(coinGate b (p ys) 0).oneHot, (coinGate b (p ys) 1).oneHot]
        [hotAfter (s 0 ys), hotAfter (s 1 ys)] ⦄ := by
  unfold circuit.Coin.joins
  step with stage1_spec as ⟨st, hst⟩
  rw [if_pos trivial]
  step with first_loop_spec h hb hp as ⟨x1, e1, e2⟩
  have one (k) (hk : k < 2) := single_sets (p := p) hk hb.has hb.ready hp.has w
  refine spec_mono (tail_spec (x := x1) (s := fun k ys => (coinGate b (p ys) k).single) h f hst reads1.1 reads1.2 (by omega)
    (fun k hk => (one k hk).1.congr (e2 k hk)) (fun k hk y hy => by rw [e2 k hk y hy]; exact (one k hk).2 y hy) t fit hc) ?_
  rintro ⟨x', c'⟩ ⟨m', s', a1, a2, a3, a4, a5⟩
  exact ⟨m', s', a1, a2, by rw [a3, e1], a4, fun ys => (a5 ys).hot1⟩
theorem joins2_spec (h : Is c m) (f : m.Fine pts) (hs : CoinSets m x made1 s) (w : CoinSetsFree m x made1)
    (t : m.PreTake false 210) (fit : m.Fits 840) (hc : m.Spare 210) :
    circuit.Coin.joins x c 2#usize ⦃ x' c' => ∃ m' s', Went pts c m c' m' 840 ∧ m.Takes m' 210 ∧ x' = { x with sets := x'.sets } ∧
      CoinSets m' x' made2 s' ∧ ∀ ys, Steps pts ys m m' [hotAfter (s 0 ys), hotAfter (s 1 ys)]
        [.done (hotEnd (s' 0 ys)), .done (hotEnd (s' 1 ys))] ⦄ := by
  unfold circuit.Coin.joins
  step with stage2_spec as ⟨st, hst⟩
  rw [if_neg (by simp)]
  refine spec_mono (tail_spec (x := x) h f hst reads2.1 reads2.2 le_rfl hs w t fit hc) ?_
  rintro ⟨x', c'⟩ ⟨m', s', a1, a2, a3, a4, a5⟩
  exact ⟨m', s', a1, a2, a3, a4, fun ys => (a5 ys).hot2⟩
theorem hot_spec (h : Is c m) (f : m.Fine pts) (hs : CoinSets m x made2 s) (w : CoinSetsFree m x made2) (k : Usize) (hk : k.val < 2)
    (fit : m.Fits 256) :
    circuit.Coin.hot x c k ⦃ r c' => ∃ m', Added pts c m c' m' 256 ∧ Holds m' r 120 fun ys => hotEnd (s k.val ys) ⦄ :=
  hot_spec' h f hs w k hk fit
end Refine.MoulinMajorityFull.Circ
