import Refine.MoulinMajorityFull.Proof.CircuitBlockSigns
import Refine.MoulinMajorityFull.Proof.CircuitCoinPairs
import Refine.MoulinMajorityFull.Proof.CircuitOfBits
open Moulin MoulinMajority
open _root_.Rust moulin_majority_full.circuit moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

variable {x : circuit.Coin} {B Q : ℕ} {b : ℕ → Fp} {p : Ys → ℕ → Fp} {K : Ys → List (List (Fp × Fp))}
theorem coin_new_spec (h : Is c m) (f : m.Fine pts) (r : m.Rooted) {w : program.Wires} {a : ℕ} (hw : wv w = Wv.run a 764)
    (ha : a + 764 ≤ m.signs) (fit : m.Fits 764) :
    circuit.Coin.new c w ⦃ x c' => ∃ m', Added pts c m c' m' 764 ∧ CoinBits m' x m.wires (fun j => bit (m.sign pts (a + j))) ∧
      x.pairs.val = [] ∧ segsOf x.comparisons = [] ∧ x.bounds.val = Usize.max ∧ ∀ k < 2, ∀ s < 128, setWire x.sets.val[k]! s = missing ⦄ := by
  unfold circuit.Coin.new
  step with signs_new_spec h r hw ha as ⟨s, _, hs⟩
  step with bits_spec h f r hs ha (by omega) fit as ⟨v, c', m', ad, hv, hd, _⟩
  have room := fit.1
  step with coin_of_bits_spec c' hv (by omega) as ⟨x, hx⟩
  exact ⟨m', ad, CoinBits.of_at hx (hv ▸ hd.has) (hv ▸ hd.ready), hx.pairs, hx.comparisons, hx.bounds, hx.sets⟩
theorem coin_pairs_spec (h : Is c m) (f : m.Fine pts) (hb : CoinBits m x B b) (e : x.pairs.val = []) (t : m.PreTake false 320)
    (fit : m.Fits 1280) (hc : m.Spare 320) :
    circuit.Coin.impl.pairs x c ⦃ x' c' => ∃ m' p, Went pts c m c' m' 1280 ∧ m.Takes m' 320 ∧ x' = { x with pairs := x'.pairs } ∧
      CoinPairs m' x' m.wires p ∧ ∀ ys, Steps pts ys m m' [MoulinMajority.paired 320 fun j => b (pastNoise j)] [.done (p ys)] ⦄ := coin_pairs h f hb e t fit hc
theorem coin_round1_spec (h : Is c m) (f : m.Fine pts) (hb : CoinBits m x B b) (hp : CoinPairs m x Q p) (w : ¬ m.Waits (Wv.run Q 320))
    (e : segsOf x.comparisons = []) (t : m.PreTake false 328) (fit : m.Fits 2163) (hc : m.Spare 328) :
    Coin.level x c 1#usize ⦃ x' c' => ∃ m', Went pts c m c' m' 2163 ∧ m.Takes m' 328 ∧ x' = { x with comparisons := x'.comparisons } ∧
      (segsOf x'.comparisons).map (·.length) = List.replicate 13 12 ++ List.replicate 2 11 ∧
      ∃ K' : Ys → List (List (Fp × Fp)), ∀ ys, m'.SegsAt ys (segsOf x'.comparisons) (K' ys) ∧
        ∀ n, Steps pts ys m m' (((List.range 15).map (coinSeg b (p ys))).map (mergeRounds (n + 1))) ((K' ys).map (mergeRounds n)) ⦄ := by
  unfold Coin.level
  simp only [if_true]
  step with compare_spec h f hb hp w e (fit.mono (by omega)) as ⟨x1, c1, m1, ad, e1, len, fr, sg⟩
  have rs : roundSize (segsOf x1.comparisons) = 328 := by
    rw [roundSize, show (fun l : List (ℕ × ℕ) => joinCount l.length) = joinCount ∘ (·.length) from rfl, ← List.map_map, len]; decide
  have rr : roundRoom (segsOf x1.comparisons) = 1477 := by
    rw [roundRoom, rs, show (fun l : List (ℕ × ℕ) => l.length / 2) = (· / 2) ∘ (·.length) from rfl, ← List.map_map, len]; decide
  step with round_spec ad.is ad.adds.fine x1.comparisons sg fr (by rw [rs, PreTake, ad.adds.quiet.2, ad.adds.grows.same.2.2.1]; exact t)
    (rr ▸ Fits.after (n := 686) fit ad.adds.grows) (rs ▸ hc.quiet ad.adds.quiet) as ⟨k, c2, m2, wt, tk, ln, K', hK⟩
  refine ⟨m2, (ad.went.trans wt).mono (by omega), (rs ▸ tk).before ad.adds.quiet, by rw [e1], ?_, K',
    fun ys => ⟨(hK ys).1, fun n => ((hK ys).2 n).before (ad.adds.boards f ys)⟩⟩
  rw [ln, show (fun l : List (ℕ × ℕ) => (l.length + 1) / 2) = (fun n => (n + 1) / 2) ∘ (·.length) from rfl, ← List.map_map, len]; decide
theorem coin_round_spec (h : Is c m) (f : m.Fine pts) (r : Usize) (hr : r.val ≠ 1) (hK : ∀ ys, m.SegsAt ys (segsOf x.comparisons) (K ys))
    (w : m.SegsFree (segsOf x.comparisons)) (t : m.PreTake false (roundSize (segsOf x.comparisons)))
    (fit : m.Fits (roundRoom (segsOf x.comparisons))) (hc : m.Spare (roundSize (segsOf x.comparisons))) :
    Coin.level x c r ⦃ x' c' => ∃ m', Went pts c m c' m' (roundRoom (segsOf x.comparisons)) ∧
      m.Takes m' (roundSize (segsOf x.comparisons)) ∧ x' = { x with comparisons := x'.comparisons } ∧
      (segsOf x'.comparisons).map (·.length) = (segsOf x.comparisons).map (fun l => (l.length + 1) / 2) ∧
      ∃ K' : Ys → List (List (Fp × Fp)), ∀ ys, m'.SegsAt ys (segsOf x'.comparisons) (K' ys) ∧
        ∀ n, Steps pts ys m m' ((K ys).map (mergeRounds (n + 1))) ((K' ys).map (mergeRounds n)) ⦄ := by
  unfold Coin.level
  rw [if_neg (by scalar_tac)]
  simp only [bind_tc_ok]
  step with round_spec h f x.comparisons hK w t fit hc as ⟨k, c2, m2, wt, tk, ln, K', hK⟩
  exact ⟨m2, wt, tk, ln, K', hK⟩
theorem single {L : List (List (ℕ × ℕ))} (e : L.map (·.length) = List.replicate 15 1) {u : ℕ} (hu : u < 15) : (L.getD u []).length = 1 := by
  have n : L.length = 15 := by simpa using congrArg List.length e
  have := congrArg (·[u]?) e
  simp only [List.getElem?_map, List.getElem?_replicate, if_pos hu, List.getElem?_eq_getElem (n ▸ hu : u < L.length)] at this
  rw [List.getD_eq_getElem _ _ (n ▸ hu)]; simpa using this
theorem bounds_spec (h : Is c m) (f : m.Fine pts) (hK : ∀ ys, m.SegsAt ys (segsOf x.comparisons) (K ys))
    (w : m.SegsFree (segsOf x.comparisons)) (e : (segsOf x.comparisons).map (·.length) = List.replicate 15 1) (fit : m.Fits 2)
    (hc : m.Spare 2) :
    circuit.Coin.impl.bounds x c ⦃ x' c' => ∃ m', Went pts c m c' m' 2 ∧ m'.taken = m.taken ∧ m'.count = m.count + 2 ∧
      m'.products = m.products ∧      x' = { x with bounds := x'.bounds } ∧ x'.bounds.val = m.count ∧
      ∀ ys, Boards pts ys m m' (lanesOf none 2 0 0 0 fun k => resultOf (K ys) (13 + k)) ⦄ := by
  let r (u : ℕ) := (((segsOf x.comparisons).getD u []).headD 0).1
  have lp : circuit.Coin.impl.bounds_loop ⟨0#usize, CANDIDATES⟩ x (alloc.vec.Vec.with_capacity program.Wire CANDIDATES)
      ⦃ x' v => x' = x ∧ nats v.val = (List.range 2).map fun k => r (13 + k) ⦄ := by
    unfold circuit.Coin.impl.bounds_loop CANDIDATES
    refine span_loop _ (fun k (s : alloc.vec.Vec U32) => nats s.val = (List.range k).map fun k => r (13 + k)) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
    · intro i it it' s _ hi q hs
      have hi : i.val < 2 := hi
      have len : s.val.length = i.val := by simpa using congrArg List.length hs
      unfold circuit.Coin.impl.bounds_loop.body circuit.ROWS
      simp only [q, bind_tc_ok]
      step as ⟨j, hj⟩
      step with result_spec _ j (single e (by scalar_tac)) as ⟨z, hz⟩
      step as ⟨s', hs'⟩
      exact ⟨_, rfl, by rw [hs', nats_append, hs, List.range_succ, List.map_append]; simp [nats, hz, r, hj]⟩
    · intro it it' s q hs
      unfold circuit.Coin.impl.bounds_loop.body
      simp only [q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
  unfold circuit.Coin.impl.bounds
  step with lp as ⟨x1, v, e1, hv⟩
  have hv : (alloc.vec.Vec.deref v).val.map (·.val) = (List.range 2).map fun k => r (13 + k) := by rw [deref_val]; exact hv
  step with list_spec h (alloc.vec.Vec.deref v) (by rw [hv]; exact fit.2) as ⟨w1, c1, is1, w1v, ex1⟩
  rw [hv] at is1 w1v
  have a := list_adds f ((List.range 2).map fun k => r (13 + k))
  have has := list_has (m := m) (l := (List.range 2).map fun k => r (13 + k)) (n := 2) (f := fun ys k => resultOf (K ys) (13 + k)) rfl
    fun i hi => by
      rw [show ((List.range 2).map fun k => r (13 + k)).getD i 0 = r (13 + i) by simp [hi]]
      exact ⟨((hK 0).result (single e (by omega))).1, fun ys => ((hK ys).result (single e (by omega))).2⟩
  have rd := list_ready (m := m) (l := (List.range 2).map fun k => r (13 + k)) fun z hz => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    exact w.result (single e (by have := List.mem_range.1 hk; omega))
  step with show_spec is1 w1v ⟨(none_ready _).1, (none_ready _).1, has.made, (none_ready _).2, (none_ready _).2, rd⟩
    ⟨by have := hc.1; show m.count + 2 < _; omega, by have := hc.2; show m.products + 0 < _; omega⟩ as ⟨pl, c2, is2, hp, ex2⟩
  obtain ⟨g, f2, e2, bd⟩ := shows_calls a.fine has
  have bd (ys) := (a.boards f ys).trans (bd ys)
  refine ⟨_, ⟨is2, ex1.trans ex2, a.grows.trans g, f2⟩, rfl, (bd 0).count, by simp [shows, claim, products, Prog.list, Function.comp_def],
    by rw [e1], hp.1, bd⟩
theorem good_spec (h : Is c m) (hb : x.bounds.val + 2 ≤ m.values.length) :
    circuit.Coin.good x c ⦃ r => let y (k : ℕ) := m.values.getD (x.bounds.val + k) 0
      if ∀ k < 2, y k = 0 ∨ y k = 1 then ∃ o, r = .Ok o ∧ o.map (·.val) = (List.range 2).find? (y · = 1) else r = .Err (.Failed .SquareOrBit) ⦄ := by
  have n : c.values.val.length = m.values.length := by simpa using congrArg List.length h.values.1
  unfold circuit.Coin.good CANDIDATES
  step
  step as ⟨i, hi⟩
  step with shown_spec h ⟨x.bounds, i⟩ (by simp [hi]) (by simp [hi, hb]) as ⟨s, hs, ok⟩
  have fs : Fps s.val 2 fun k => m.values.getD (x.bounds.val + k) 0 := by
    have l : s.val.length = 2 := by have := congrArg List.length hs; simp [hi] at this; omega
    refine ⟨l, fun k hk => ?_⟩
    have := congrArg (·.getD k 0) hs
    rw [getElem!_pos s.val k (by omega)]
    exact ⟨ok _ (List.getElem_mem _), by simpa [hi, hk, l, fpOf] using this⟩
  exact good_in_spec s fs
theorem gn_gr_spec (h : Is c m) (f : m.Fine pts) (hb : CoinBits m x B b) (p : ℕ → Fp) (k : Usize) (hk : k.val < 2)
    (hK : ∀ ys, m.SegsAt ys (segsOf x.comparisons) (K ys)) (w : m.SegsFree (segsOf x.comparisons))
    (e : (segsOf x.comparisons).map (·.length) = List.replicate 15 1) (fit : m.Fits 1) :
    circuit.Coin.gn_gr x c k ⦃ r c' => ∃ m', Added pts c m c' m' 1 ∧ m'.wait r.val = false ∧
      m'.Val r.val fun ys => coinGn b (resultOf (K ys)) + (coinGate b p k.val).val ⦄ := by
  let r (u : ℕ) := (((segsOf x.comparisons).getD u []).headD 0).1
  have lp (v : alloc.vec.Vec program.Term) (hv : v.val = []) : circuit.Coin.gn_gr_loop ⟨0#usize, circuit.ROWS⟩ x THRESHOLDS v
      ⦃ x' v => x' = x ∧ TermsAre v.val ((List.range 13).map fun u => (r u, (2 : Fp) ^ (31 + min u 11))) ⦄ := by
    unfold circuit.Coin.gn_gr_loop circuit.ROWS
    refine span_loop _ (fun k (s : alloc.vec.Vec program.Term) => TermsAre s.val ((List.range k).map fun u => (r u, (2 : Fp) ^ (31 + min u 11))))
      _ _ _ _ (by simp) (by simp [hv, TermsAre]) ?_ ?_
    · intro i it it' s _ hi q hs
      have hi : i.val < 13 := hi
      have len : s.val.length = i.val := by simpa using congrArg List.length hs.1
      unfold circuit.Coin.gn_gr_loop.body
      simp only [q, bind_tc_ok]
      step with result_spec _ i (single e (by omega)) as ⟨z, hz⟩
      step with threshold_spec i hi as ⟨_, _, j, _, _, hj⟩
      step as ⟨j', hj'⟩
      have hj' : j'.val = 31 + min i.val 11 := by rw [hj', U32.cast_Usize_val_eq, hj]
      step as ⟨y, hy⟩
      step with alloc.vec.Vec.push_spec s ((z, y) : program.Term) (by scalar_tac) as ⟨s', hs'⟩
      exact ⟨_, rfl, by rw [hs', List.range_succ, List.map_append, List.map_singleton, ← hj']; exact (show z.val = r i.val from hz) ▸ hs.push hy⟩
    · intro it it' s q hs
      unfold circuit.Coin.gn_gr_loop.body
      simp only [q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
  have top : B + 763 < m.wires := by simpa [get_run] using (hb.has.val 763 (by omega)).1
  unfold circuit.Coin.gn_gr NOISE_BITS CANDIDATE_BITS NOISE_PERIOD
  have : circuit.ROWS.val = 13 := by unfold circuit.ROWS; rfl
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with lp (alloc.vec.Vec.with_capacity program.Term i1) (by simp [alloc.vec.Vec.with_capacity]) as ⟨x1, v1, e1, t1⟩
  subst e1
  step with add_bits_spec h hb.noise (by omega) 124#usize 31#usize v1 rfl (by simp) t1 (by simp) as ⟨v2, t2⟩
  step as ⟨w1, hw1⟩
  have hw1 : wv w1 = Wv.run (B + 676 + 44 * k.val) 44 := by rw [← hb.candidates _ hk, hw1, getElem!_pos]
  step with add_bits_spec h hw1 (by omega) 44#usize 44#usize v2 rfl (by simp) t2 (by simp [bitTerms]) as ⟨v3, t3⟩
  obtain ⟨a1, a2, a3, a4⟩ := gn_gr_calls (w := r) (lt := fun ys => resultOf (K ys)) p f hk hb.has hb.ready fun u hu =>
    ⟨⟨((hK 0).result (single e (by omega))).1, fun ys => ((hK ys).result (single e (by omega))).2⟩, w.result (single e (by omega))⟩
  rw [← deref_val] at t3
  refine spec_mono (sum_spec h _ (by rw [← List.length_map termOf, t3.1]; simp [bitTerms]) t3.2 (t3.1 ▸ ⟨fit.1, a1⟩)) ?_
  rintro ⟨z, c'⟩ ⟨is, hz, ex⟩
  rw [t3.1] at is hz
  exact ⟨_, ⟨is, ex, a2⟩, hz ▸ a3, hz ▸ a4⟩
end Refine.MoulinMajorityFull.Circ
