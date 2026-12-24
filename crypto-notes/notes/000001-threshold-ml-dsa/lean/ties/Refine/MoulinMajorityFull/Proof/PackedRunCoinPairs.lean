import Refine.MoulinMajorityFull.Proof.PackedRunCoinRound
open Moulin MoulinMajority moulin_majority_full.program
open moulin_majority_full.dist moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} {x : circuit.Coin} {B : ℕ} {b : ℕ → Fp}

theorem pairs_kept (h : Is c m) (f : m.Fine pts) (hb : CoinBits m x B b) (e : x.pairs.val = []) (t : m.PreTake false 320)
    (fit : m.Fits 1280) (hc : m.Spare 320) : circuit.Coin.impl.pairs x c ⦃ z => z.2.kept.val.map fpOf = m.kept ⦄ := by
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
  step with Circ.halves_loop c hb (by omega) i hi as ⟨u, v, hu, hv⟩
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
  step with times_spec is2 (w1v.ext ex2) w2v (by rw [x1.len]; exact t) (by rw [x1.len]; exact Circ.fresh a2.fine t) (x1.len.trans x2.len.symm)
    ⟨x1'.made, x2.made, (none_ready _).1, x1.ready a2.grows r1, r2, (none_ready _).2⟩ (by rw [x1.len]; show m.wires + 320 < _; omega)
    (by have := hc.1; show m.count < _; omega)
    (by rw [x1.len]; exact ⟨by have := hc.1; show m.count + 320 < _; omega, hc.2⟩) as ⟨w3, c3, is3, w3v, ex3⟩
  obtain ⟨g3, f3, h3, s3⟩ := times_calls a2.fine (n := 320) t x1' x2
  have e3 : wv w3 = Wv.run m.wires 320 := by rw [← w3v.1, times_base, x1.len]; rfl
  rw [times_base, x1.len] at h3
  step as ⟨j, hj⟩
  refine spec_bind (cuts_loop c hb e e3 (by omega) j hj) fun x' ⟨e', parts⟩ => (spec_ok _).2 ?_
  exact is3.kept.1
theorem of_bits_spec (c : program.Program) {w : program.Wires} (hw : wv w = Wv.run B 764) (has : m.Has (Wv.run B 764) 764 fun _ => b)
    (ready : ¬ m.Waits (Wv.run B 764)) (top : B + 764 < 2 ^ 32) :
    circuit.Coin.of_bits w ⦃ x => CoinBits m x B b ∧ x.pairs.val = [] ∧ segsOf x.comparisons = [] ⦄ := by
  unfold circuit.Coin.of_bits NUMBERS NUMBER_BITS NOISE_BITS CANDIDATE_BITS
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with parts_spec c 12#usize hw 0#usize 46#usize (by simp) (by omega) as ⟨a1, ha1⟩
  step with slice_run c hw as ⟨z, hz⟩
  step with parts_spec c 2#usize hw i3 44#usize (by simp; omega) (by omega) as ⟨a2, ha2⟩
  step as ⟨k, hk⟩
  exact ⟨⟨by simpa using ha1, by simpa [h1, h2, h3] using hz, by simpa [h2, h3] using ha2, has, ready⟩, by simp, hk⟩
theorem all_done {α : Type} [Zero α] {n : ℕ} (v : ℕ → α) :
    all n (fun i => (Program.done (v i) : MoulinMajority.Program Fp α)) = .done fun i => if i < n then v i else 0 := by
  rw [show all n (fun i => (Program.done (v i) : MoulinMajority.Program Fp α)) = sideBySide ((List.range n).map (Program.done ∘ v)) from rfl, ← List.map_map, side_done]
  refine congrArg _ (funext fun i => ?_)
  by_cases h : i < n <;> simp [h]

theorem pairs_core {p : packed.program.Packed} (h : Is p.wide m) (f : m.Fine pts) {K : ℕ} {bits : program.Wires} (hB : wv bits = Wv.run B (764 * K))
    {g : ℕ → Fp} (has : m.Has (Wv.run B (764 * K)) (764 * K) fun _ => g) (ready : ¬ m.Waits (Wv.run B (764 * K))) {groups : Usize}
    (hg : groups.val = K) (hK : 1 ≤ K ∧ K ≤ 16) {cs : alloc.vec.Vec circuit.Coin} (hc : cs.val = []) (t : m.PreTake false (320 * K))
    (fit : m.Fits (2 ^ 20)) (sp : m.Spare (2 ^ 20)) :
    block_rounds_loop1 ⟨0#usize, groups⟩ p bits cs ⦃ z => z.1 = { p with wide := z.1.wide } ∧ ∃ m', ∃ pr : ℕ → Ys → ℕ → Fp,
      Went pts p.wide m z.1.wide m' (2 ^ 20) ∧ m.Takes m' (320 * K) ∧ m'.kept = m.kept ∧ z.2.val.length = K ∧
      (∀ i (hi : i < z.2.val.length), CoinDue 6 m' z.2.val[i] (fun j => g (764 * i + j)) (pr i) (fun _ => []) fun _ _ _ => 0) ∧
      ∀ ys, Blind (noiseAndMasks K fun i j => g (764 * i + j)) ∧ Steps pts ys m m' [noiseAndMasks K fun i j => g (764 * i + j)]
        [coinsLeft K 6 (fun i j => g (764 * i + j)) (pr · ys) (fun _ => []) fun _ _ _ => 0] ⦄ := by
  have top : B + 764 * K < 2 ^ 32 := by
    have := (has.val (764 * K - 1) (by omega)).1
    have := fit.1
    rw [get_run] at *; omega
  unfold block_rounds_loop1
  refine Fips.range_loop _ K (fun k (z : packed.program.Packed × alloc.vec.Vec circuit.Coin) => z.1 = { p with wide := z.1.wide } ∧
      ∃ m', ∃ pr : ℕ → Ys → ℕ → Fp, Went pts p.wide m z.1.wide m' (1280 * k) ∧ Moves m m' (320 * k) (320 * k) (320 * k) ∧ m'.kept = m.kept ∧
      z.2.val.length = k ∧ (∀ i (hi : i < z.2.val.length), CoinDue 6 m' z.2.val[i] (fun j => g (764 * i + j)) (pr i) (fun _ => []) fun _ _ _ => 0) ∧
      ∀ ys, Steps pts ys m m' (rowsOf k fun i => [MoulinMajority.paired 320 fun j => g (764 * i + pastNoise j)]) (rowsOf k fun i => [.done (pr i ys)]))
    _ _ _ hg (by simp) ⟨rfl, m, fun _ _ _ => 0, ⟨h, .refl _, .refl m _, f⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp [hc],
      fun i hi => by simp [hc] at hi, fun ys => ((Quiet.refl m).boards f (.refl m 0) (ys := ys)).steps_nil⟩ ?_ ?_
  · rintro k it it' ⟨p1, cs1⟩ hk en ⟨e1, m1, pr, w1, mv, kp, l1, d1, st1⟩
    dsimp only at e1 w1 l1 d1
    unfold block_rounds_loop1.body packed.prepare.COIN_SIGNS
    simp only [en, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi : i.val = 764 * k.val := by simpa using hi
    have hi2 : i2.val = 764 * k.val + 764 := by rw [hi2, hi1]; ring
    step with slice_run p.wide hB as ⟨w, hw⟩
    have hw : wv w = Wv.run (B + 764 * k.val) 764 := by rw [hw, hi, hi2, Nat.add_sub_cancel_left]
    have g1 := w1.grows
    have e : Wv.run (B + 764 * k.val) 764 = (Wv.run B (764 * K)).slice (764 * k.val) (764 * k.val + 764) := by simp [Wv.slice, Wv.run]
    have hs : m1.Has (Wv.run (B + 764 * k.val) 764) 764 fun _ j => g (764 * k.val + j) := by
      have := (has.grows g1).slice (Nat.le_add_right (764 * k.val) 764) (by omega)
      rwa [← e, Nat.add_sub_cancel_left] at this
    step with of_bits_spec p.wide hw hs (e ▸ ready_slice (has.ready g1 ready) (by show _ ≤ 764 * K; omega)) (by omega) as ⟨x, hx, hp, hsg⟩
    step as ⟨cs2, e2⟩
    step as ⟨x1, back, ex, eback⟩
    have ex : x1 = x := by rw [ex]; simp [e2, ← l1]
    subst ex
    have t1 : m1.PreTake false 320 := by unfold PreTake at t ⊢; rw [mv.1, g1.same.2.2.1]; omega
    have f1 : m1.Fits 1280 := Fits.after (fit.mono (by omega)) g1
    have s1 : m1.Spare 320 := ⟨by have := sp.1; rw [mv.2.2.1]; omega, by have := sp.2; rw [mv.2.2.2]; omega⟩
    obtain ⟨⟨x', c2⟩, ez, m2, q, w2, tk2, ex', hq, st2⟩ := spec_imp_exists (coin_pairs_spec w1.is w1.fine hx hp t1 f1 s1)
    have k2 := pairs_kept w1.is w1.fine hx hp t1 f1 s1
    rw [ez] at k2 ⊢
    have k2 : c2.kept.val.map fpOf = m1.kept := (spec_ok (x', c2)).1 k2
    have v2 : (back x').val = cs1.val ++ [x'] := by rw [eback]; simp [e2, ← l1]
    simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [e1], m2, fun i => if i = k.val then q else pr i, (w1.trans w2).mono (by omega),
      ⟨by rw [tk2.1, mv.1]; ring, tk2.2.1.trans mv.2.1, by rw [tk2.2.2.1, mv.2.2.1]; ring, by rw [tk2.2.2.2, mv.2.2.2]; ring⟩,
      by rw [← w2.is.kept.1, k2, kp], by simp [v2, l1], fun i hi' => ?_, fun ys => ?_⟩
    · simp only [v2] at hi' ⊢
      by_cases c : i = k.val
      · subst c
        have b2 := hx.grows w2.grows
        rw [if_pos rfl, List.getElem_append_right (by omega)]
        simp only [l1, Nat.sub_self, List.getElem_cons_zero]
        exact ⟨⟨_, by rw [ex']; exact ⟨b2.numbers, b2.noise, b2.candidates, b2.has, b2.ready⟩⟩, ⟨_, hq⟩, by rw [if_pos rfl, ex']; exact hsg,
          fun h => absurd rfl h⟩
      · have : i < cs1.val.length := by simp at hi'; omega
        obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, a3, -⟩ := d1 i this
        rw [if_neg c, List.getElem_append_left this]
        exact ⟨⟨_, a1.grows w2.grows⟩, ⟨_, a2.grows w2.grows⟩, a3, fun h => absurd rfl h⟩
    · rw [rowsOf_succ, rowsOf_succ]
      simp only [if_true]
      rw [rowsOf_congr (f := fun i => [Program.done ((if i = k.val then q else pr i) ys)]) (g := fun i => [.done (pr i ys)]) fun i hi => by
        rw [if_neg (by omega)]]
      exact (st1 ys).append (st2 ys)
  · rintro it ⟨p1, cs1⟩ en ⟨e1, m1, pr, w1, mv, kp, l1, d1, st1⟩
    unfold block_rounds_loop1.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, e1, m1, pr, w1.mono (by omega), mv, kp, l1, d1, fun ys => ?_⟩
    have fl : (all K fun i => (MoulinMajority.paired 320 fun j => g (764 * i + pastNoise j) : MoulinMajority.Program Fp (ℕ → Fp))).Flies :=
      side_sends (fun q hq => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq; trivial) ⟨_, List.mem_map_of_mem (List.mem_range.2 hK.1), trivial⟩
    have row {α : Type} (u : ℕ → α) : (rowsOf K fun i => [u i]) = (List.range K).map u := by
      rw [rowsOf, List.map_eq_flatMap]
    have st := st1 ys
    rw [row, row] at st
    have st := (steps_side st).bind fl fun q => coinsOn K (fun i j => g (764 * i + j)) q 5 (coinTests K (fun i j => g (764 * i + j)) q)
      (coinHots K (fun i j => g (764 * i + j)) q)
    rw [show sideBySide ((List.range K).map fun i => (Program.done (pr i ys) : MoulinMajority.Program Fp (ℕ → Fp))) = all K fun i => .done (pr i ys) from rfl,
      all_done, Program.bind_done', first_congr (b' := fun i j => g (764 * i + j)) (p' := (pr · ys)) fun i hi => ⟨fun _ _ => rfl, if_pos hi⟩] at st
    rw [Circ.coins_eq]
    exact ⟨(blind_side fun q hq => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq; exact blind_times _ _ _).sends fl _, st⟩
end Refine.MoulinMajorityFull.PackedRun
