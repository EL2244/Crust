import Refine.MoulinMajorityFull.Proof.CircuitCoinParts
import Refine.MoulinMajorityFull.Proof.CircuitLess
open Moulin MoulinMajority
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

variable {x : circuit.Coin} {B Q : ℕ} {b : ℕ → Fp} {p : Ys → ℕ → Fp}
theorem num_facts : ∀ i < 14, coinNumAt i + numWidth i ≤ 764 ∧ numWidth i = 2 * (numWidth i / 2) ∧ 0 < numWidth i / 2 ∧
    pairAt i + numWidth i / 2 ≤ 320 ∧ (i < 13 → pairAt (i + 1) = pairAt i + numWidth i / 2) := by decide
theorem halves_loop (c : program.Program) (hb : CoinBits m x B b) (top : B + 764 < 2 ^ 32) (n : Usize) (hn : n.val = 14) :
    circuit.Coin.impl.pairs_loop0 ⟨0#usize, n⟩ x (alloc.vec.Vec.new program.Wires) (alloc.vec.Vec.new program.Wires) ⦃ u v =>
      u.val.map wv = (List.range 14).map (halfBits B 1) ∧ v.val.map wv = (List.range 14).map (halfBits B 0) ⦄ := by
  unfold circuit.Coin.impl.pairs_loop0
  refine span_loop _ (fun k (s : alloc.vec.Vec program.Wires × alloc.vec.Vec program.Wires) =>
    s.1.val.map wv = (List.range k).map (halfBits B 1) ∧ s.2.val.map wv = (List.range k).map (halfBits B 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨u, v⟩ _ hi q ⟨h1, h2⟩
    have hi : i.val < 14 := hn ▸ hi
    have lu : u.val.length = i.val := by simpa using congrArg List.length h1
    have lv : v.val.length = i.val := by simpa using congrArg List.length h2
    obtain ⟨f1, f2, f3, -⟩ := num_facts _ hi
    unfold circuit.Coin.impl.pairs_loop0.body
    simp only [q, bind_tc_ok]
    step with coin_number_spec hb i hi as ⟨w, hw⟩
    step with Wires.len_spec (isW_run c hw) as ⟨l, hl⟩
    have hl : l.val = numWidth i.val := hl
    step with slice_run c hw ⟨1#usize, l⟩ (by simp; omega) (by simp [hl]) (by omega) as ⟨w1, hw1⟩
    step with Wires.every_spec (isW_run c hw1) rfl 2#usize (by simp) (by simp) (by simp [Wv.run]) as ⟨w2, hw2⟩
    step as ⟨u', hu⟩
    step with Wires.every_spec (isW_run c hw) rfl 2#usize (by simp) (by simp) (by simp [Wv.run]) as ⟨w3, hw3⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [hu, hv, List.map_append, h1, h2, List.range_succ, List.map_singleton, ← hw2.1, ← hw3.1] <;>
      simp [Wv.every, Wv.run, halfBits, hl] <;> omega
  · rintro it it' ⟨u, v⟩ q hs
    unfold circuit.Coin.impl.pairs_loop0.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hs⟩
theorem cuts_loop (c : program.Program) (hb : CoinBits m x B b) (e : x.pairs.val = []) {w : program.Wires} (hw : wv w = Wv.run Q 320)
    (top : Q + 320 < 2 ^ 32) (n : Usize) (hn : n.val = 14) :
    circuit.Coin.impl.pairs_loop1 ⟨0#usize, n⟩ x w 0#usize ⦃ x' => x' = { x with pairs := x'.pairs } ∧
      x'.pairs.val.map wv = (List.range 14).map fun i => Wv.run (Q + pairAt i) (numWidth i / 2) ⦄ := by
  unfold circuit.Coin.impl.pairs_loop1
  refine span_loop _ (fun k (s : circuit.Coin × Usize) => s.1 = { x with pairs := s.1.pairs } ∧ (k < 14 → s.2.val = pairAt k) ∧
    s.1.pairs.val.map wv = (List.range k).map fun i => Wv.run (Q + pairAt i) (numWidth i / 2)) _ _ _ _ (by simp) (by simp [e, pairAt]) ?_ ?_
  · rintro i it it' ⟨y, a⟩ _ hi q ⟨h1, h2, h3⟩
    have hi : i.val < 14 := hn ▸ hi
    have h2 : a.val = pairAt i.val := h2 hi
    have ly : y.pairs.val.length = i.val := by simpa using congrArg List.length h3
    obtain ⟨-, -, -, f4, f5⟩ := num_facts _ hi
    have hy : CoinBits m y B b := by rw [show y = _ from h1]; exact { hb with }
    unfold circuit.Coin.impl.pairs_loop1.body
    simp only [q, bind_tc_ok]
    step with coin_number_spec hy i hi as ⟨v, hv⟩
    step with Wires.len_spec (isW_run c hv) as ⟨l, hl⟩
    have hl : l.val = numWidth i.val := hl
    step as ⟨k, hk⟩
    rw [hl] at hk
    step as ⟨j, hj⟩
    step with slice_run c hw ⟨a, j⟩ (by simp; omega) (by simp; omega) top as ⟨w1, hw1⟩
    step as ⟨u, hu⟩
    step as ⟨a', ha⟩
    refine ⟨_, rfl, by rw [show y = _ from h1], fun g => by rw [f5 (by omega)]; dsimp only; omega, ?_⟩
    simp only [hu, List.map_append, List.range_succ, List.map_singleton, hw1]
    exact congrArg₂ _ h3 (by simp [hj, h2, hk])
  · rintro it it' ⟨y, a⟩ q ⟨h1, -, h3⟩
    unfold circuit.Coin.impl.pairs_loop1.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, hn ▸ h3⟩
theorem halves_pre (hb : CoinBits m x B b) {o : ℕ} (ho : o < 2) (c : program.Program) {u : List program.Wires}
    (hu : u.map wv = (List.range 14).map (halfBits B o)) :
    List.Forall₂ (IsW c) u ((List.range 14).map (halfBits B o)) ∧ ∀ v ∈ (List.range 14).map (halfBits B o), m.Made v := by
  refine ⟨?_, fun v hv => ?_⟩
  · have all : ∀ w ∈ u, (wv w).listed = 0 := fun w hw => by
      obtain ⟨i, -, e⟩ := List.mem_map.1 (hu ▸ List.mem_map_of_mem (f := wv) hw); rw [← e]; rfl
    rw [← hu, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun w hw => isW_plain c rfl (all w hw)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    obtain ⟨f1, f2, -⟩ := num_facts _ (List.mem_range.1 hi)
    intro j (hj : j < numWidth i / 2)
    have := (hb.has.val (coinNumAt i + o + 2 * j) (by omega)).1
    rw [get_run] at this
    simpa [halfBits, Wv.get, add_assoc] using this
theorem coin_pairs (h : Is c m) (f : m.Fine pts) (hb : CoinBits m x B b) (e : x.pairs.val = []) (t : m.PreTake false 320)
    (fit : m.Fits 1280) (hc : m.Spare 320) :
    circuit.Coin.impl.pairs x c ⦃ x' c' => ∃ m' p, Went pts c m c' m' 1280 ∧ m.Takes m' 320 ∧ x' = { x with pairs := x'.pairs } ∧
      CoinPairs m' x' m.wires p ∧ ∀ ys, Steps pts ys m m' [MoulinMajority.paired 320 fun j => b (pastNoise j)] [.done (p ys)] ⦄ := by
  have top : B + 763 < m.wires := by simpa [get_run] using (hb.has.val 763 (by omega)).1
  have room := fit
  unfold Fits at room
  have pre (m : Prog) (o) (ho : o < 2) (r : m.lists.length + 320 < 2 ^ 32) :
      m.PreList (((List.range 14).map (halfBits B o)).flatMap (·.all m.lists)) := by
    have := congrArg (·.1.len) (concat_halves m B ho)
    simp only [concat, Prog.list, List.length_map, List.length_range] at this
    rw [PreList, this]; exact r
  unfold circuit.Coin.impl.pairs NUMBERS CANDIDATES
  step as ⟨i, hi⟩
  step with halves_loop c hb (by omega) i hi as ⟨u, v, hu, hv⟩
  rw [← deref_val] at hu hv
  step with concat_spec h _ _ (halves_pre hb (by omega) c hu).1 (halves_pre hb (by omega) c hu).2 (pre m 1 (by omega) (by omega))
    as ⟨w1, c1, is1, w1v, ex1⟩
  rw [concat_halves m B (by omega)] at is1 w1v
  obtain ⟨x1, r1⟩ := halves_has hb.has hb.ready (o := 1) (by omega)
  have a1 := list_adds f ((List.range 320).map fun i => B + pastNoise (2 * i + 1))
  have hb1 := hb.grows a1.grows
  have l1 := a1.grows.lists.2
  simp only [List.length_map, List.length_range] at l1
  step with concat_spec is1 _ _ (halves_pre hb1 (by omega) c1 hv).1 (halves_pre hb1 (by omega) c1 hv).2 (pre _ 0 (by omega) (by omega))
    as ⟨w2, c2, is2, w2v, ex2⟩
  rw [concat_halves _ B (by omega)] at is2 w2v
  obtain ⟨x2, r2⟩ := halves_has hb1.has hb1.ready (o := 0) (by omega)
  have a2 := list_adds a1.fine ((List.range 320).map fun i => B + pastNoise (2 * i + 0))
  have x1' := x1.grows a2.grows
  step with times_spec is2 (w1v.ext ex2) w2v (by rw [x1.len]; exact t) (by rw [x1.len]; exact fresh a2.fine t) (x1.len.trans x2.len.symm)
    ⟨x1'.made, x2.made, (none_ready _).1, x1.ready a2.grows r1, r2, (none_ready _).2⟩ (by rw [x1.len]; show m.wires + 320 < _; omega)
    (by have := hc.1; show m.count < _; omega)
    (by rw [x1.len]; exact ⟨by have := hc.1; show m.count + 320 < _; omega, hc.2⟩) as ⟨w3, c3, is3, w3v, ex3⟩
  obtain ⟨g3, f3, h3, s3⟩ := times_calls a2.fine (n := 320) t x1' x2
  have e3 : wv w3 = Wv.run m.wires 320 := by rw [← w3v.1, times_base, x1.len]; rfl
  rw [times_base, x1.len] at h3
  step as ⟨j, hj⟩
  refine spec_bind (cuts_loop c hb e e3 (by omega) j hj) fun x' ⟨e', parts⟩ => (spec_ok _).2 ?_
  exact ⟨_, _, ⟨is3, (ex1.trans ex2).trans ex3, ((a1.grows.trans a2.grows).trans g3).mono (by simp), f3⟩,
    (x1.len ▸ times_takes ..).before (a1.trans a2).quiet, e', ⟨parts, h3⟩,
    fun ys => (s3 ys).before ((a1.trans a2).boards f ys)⟩
def coinLengths (k : ℕ) : List ℕ := (List.range k).map fun u => if u < 13 then 23 else 22
def Compared (pts : Bool → ℕ → Fp) (c : program.Program) (m : Prog) (x : circuit.Coin) (b : ℕ → Fp) (p : Ys → ℕ → Fp) (k n : ℕ)
    (x' : circuit.Coin) (c' : program.Program) : Prop :=
  ∃ m', Added pts c m c' m' n ∧ x' = { x with comparisons := x'.comparisons } ∧ (segsOf x'.comparisons).map (·.length) = coinLengths k ∧
    m'.SegsFree (segsOf x'.comparisons) ∧ ∀ ys, m'.SegsAt ys (segsOf x'.comparisons) ((List.range k).map (coinSeg b (p ys)))
theorem Compared.push (h : Is c m) (hb : CoinBits m x B b) (hp : CoinPairs m x Q p) (w : ¬ m.Waits (Wv.run Q 320))
    {u n i : ℕ} {y : circuit.Coin} {d : program.Program} (hy : Compared pts c m x b p u n y d) (hu : u < 15) (hi : i < 14) {v q : program.Wires}
    (hv : wv v = Wv.run (B + coinNumAt i) (numWidth i)) (hq : q = y.pairs.val[i]!) (k : U64) (fit : m.Fits (n + numWidth i))
    (hk : k.val < 4 ^ (numWidth i / 2)) (len : numWidth i / 2 = if u < 13 then 23 else 22) (seg : ∀ ys, coinSeg b (p ys) u =
      (⟨numWidth i / 2, after (coinNumAt i) b, after (pairAt i) (p ys)⟩ : MoulinMajority.Num Fp).segments k.val) :
    circuit.Comparisons.push y.comparisons d v q k ⦃ _ z d' =>
      Compared pts c m x b p (u + 1) (n + numWidth i) { y with comparisons := z } d' ⦄ := by
  obtain ⟨m1, ad, e, ln, fr, sg⟩ := hy
  obtain ⟨f1, f2, f3, f4, -⟩ := num_facts i hi
  have g := ad.adds.grows
  have hq : wv q = Wv.run (Q + pairAt i) (numWidth i / 2) := by
    have l : x.pairs.val.length = 14 := by simpa using congrArg List.length hp.parts
    have := congrArg (·[i]?) hp.parts
    rw [hq, e, getElem!_pos x.pairs.val i (by omega)]
    simpa [l, hi] using this
  have cut {A n a k : ℕ} {f} (h : m.Has (Wv.run A n) n f) (r : ¬ m.Waits (Wv.run A n)) (le : a + k ≤ n) :
      m1.Has (Wv.run (A + a) k) k (fun ys => after a (f ys)) ∧ ¬ m1.Waits (Wv.run (A + a) k) := by
    have := (h.grows g).slice (a := a) (b := a + k) (by omega) le
    have r := ready_slice (h.ready g r) (a := a) (b := a + k) le
    simp only [Wv.slice, Wv.run, add_tsub_cancel_left, ne_eq, not_true, if_false, one_mul] at this r
    exact ⟨this, r⟩
  obtain ⟨b1, b2⟩ := cut hb.has hb.ready f1
  obtain ⟨p1, p2⟩ := cut hp.has w f4
  have lu : (segsOf y.comparisons).length = u := by simpa [coinLengths] using congrArg List.length ln
  refine spec_mono (push_spec ad.is ad.adds.fine y.comparisons k (isW_run d hv) (isW_run d hq) (by rw [← f2]; exact b1) b2 p1 p2 (by split at len <;> omega) hk
    (by rw [← f2]; exact fit.after g) (by omega)) ?_
  rintro ⟨_, z, d'⟩ ⟨m2, l, ad2, -, ez, ll, fl, sl⟩
  refine ⟨m2, (ad.trans ad2).mono (by omega), by rw [e], ?_, ?_, fun ys => ?_⟩ <;> dsimp only <;> rw [ez]
  · rw [List.map_append, ln, List.map_singleton, ll, len, coinLengths, coinLengths, List.range_succ, List.map_append]; rfl
  · exact List.forall_mem_append.2 ⟨fr.grows ad2.adds.grows, by simpa using fl⟩
  · rw [List.range_succ, List.map_append, List.map_singleton, seg]
    exact List.rel_append ((sg ys).grows ad2.adds.grows) (.cons (sl ys) .nil)
theorem compare_spec (h : Is c m) (f : m.Fine pts) (hb : CoinBits m x B b) (hp : CoinPairs m x Q p) (w : ¬ m.Waits (Wv.run Q 320))
    (e : segsOf x.comparisons = []) (fit : m.Fits 686) :
    circuit.Coin.compare x c ⦃ x' c' => ∃ m', Added pts c m c' m' 686 ∧ x' = { x with comparisons := x'.comparisons } ∧
      (segsOf x'.comparisons).map (·.length) = coinLengths 15 ∧
      m'.SegsFree (segsOf x'.comparisons) ∧ ∀ ys, m'.SegsAt ys (segsOf x'.comparisons) ((List.range 15).map (coinSeg b (p ys))) ⦄ := by
  have l : x.pairs.val.length = 14 := by simpa using congrArg List.length hp.parts
  have first : circuit.Coin.compare_loop0 ⟨0#usize, circuit.ROWS⟩ x c THRESHOLDS ⦃ y d => Compared pts c m x b p 13 598 y d ⦄ := by
    unfold circuit.Coin.compare_loop0 circuit.ROWS
    refine span_loop _ (fun k (s : circuit.Coin × program.Program) => Compared pts c m x b p k (46 * k) s.1 s.2) _ _ _ _ (by simp)
      ⟨m, .refl h f _, rfl, by simp [e, coinLengths], by simp [e, SegsFree], by simp [e, SegsAt]⟩ ?_ ?_
    · rintro u it it' ⟨y, d⟩ _ hu q hy
      have hu : u.val < 13 := hu
      have ey : y = _ := hy.choose_spec.2.1
      unfold circuit.Coin.compare_loop0.body
      simp only [q, bind_tc_ok]
      step with threshold_spec u hu as ⟨i, _, _, hi, _, _⟩
      step with threshold_spec u hu as ⟨_, t, _, hi2, ht, _⟩
      have i12 : i.val < 12 := by omega
      have ly : y.pairs.val.length = 14 := by rw [ey]; exact l
      have en : y.numbers = x.numbers := by rw [ey]
      rw [show Array.index_usize y.numbers i = Array.index_usize x.numbers i by rw [en]]
      step as ⟨v, hv⟩
      step as ⟨z, hz⟩
      have wd : numWidth i.val = 46 := if_pos i12
      step with Compared.push h hb hp w hy (by omega) (i := i.val) (by omega) (v := v) (q := z)
        (by rw [wd, coinNumAt, if_pos i12, ← hb.numbers _ i12, hv, getElem!_pos]) (by rw [hz, getElem!_pos]) t
        (fit.mono (by omega)) (by rw [wd, ht]; exact (by decide : ∀ i, th i < 4 ^ 23) _) (by rw [wd, if_pos hu])
        (fun ys => by rw [coinSeg, if_pos hu, wd, coinNumAt, pairAt, if_pos i12, if_pos i12, ht, hi]; rfl) as ⟨_, z', d', hd⟩
      rw [wd] at hd
      exact ⟨_, rfl, hd⟩
    · rintro it it' ⟨y, d⟩ q hy
      unfold circuit.Coin.compare_loop0.body
      simp only [q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hy⟩
  unfold circuit.Coin.compare
  step with first as ⟨y0, d0, h0⟩
  unfold circuit.Coin.compare_loop1 CANDIDATES
  refine span_loop _ (fun k (s : circuit.Coin × program.Program) => Compared pts c m x b p (13 + k) (598 + 44 * k) s.1 s.2) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro u it it' ⟨y, d⟩ _ hu q hy
    have hu : u.val < 2 := hu
    have ey : y = _ := hy.choose_spec.2.1
    have ly : y.pairs.val.length = 14 := by rw [ey]; exact l
    unfold circuit.Coin.compare_loop1.body NUMBERS
    have en : y.candidates = x.candidates := by rw [ey]
    simp only [q, bind_tc_ok]
    step as ⟨v, hv⟩
    simp only [en] at hv
    step as ⟨i, hi⟩
    step as ⟨z, hz⟩
    step as ⟨t, ht⟩
    have ht : t.val = P := ht
    have i12 : ¬ i.val < 12 := by omega
    have iu : i.val - 12 = u.val := by omega
    have wd : numWidth i.val = 44 := if_neg i12
    step with Compared.push h hb hp w hy (by omega) (i := i.val) (by omega) (v := v) (q := z)
      (by rw [wd, coinNumAt, if_neg i12, iu, ← add_assoc, ← hb.candidates _ hu, hv, getElem!_pos]) (by rw [hz, getElem!_pos]) t
      (fit.mono (by omega)) (by rw [wd, ht]; decide) (by rw [wd, if_neg (by omega)])
      (fun ys => by rw [coinSeg, if_neg (by omega), wd, coinNumAt, pairAt, if_neg i12, if_neg i12, ht, iu, add_tsub_cancel_left]; rfl)
      as ⟨_, z', d', hd⟩
    rw [wd] at hd
    exact ⟨_, rfl, hd⟩
  · rintro it it' ⟨y, d⟩ q hy
    unfold circuit.Coin.compare_loop1.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
end Refine.MoulinMajorityFull.Circ
