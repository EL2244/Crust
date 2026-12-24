import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.CircuitSets
open Moulin moulin_majority_full.program
open moulin_majority_full.batch
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

theorem flatMap_range_congr {β : Type} (k : ℕ) (f g : ℕ → List β) (h : ∀ i < k, f i = g i) :
    (List.range k).flatMap f = (List.range k).flatMap g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, ih fun i hi => h i (by omega), List.flatMap_singleton,
      List.flatMap_singleton, h k (by omega)]

theorem round1_loop_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (cs : alloc.vec.Vec circuit.Coin)
    (B Q : ℕ → ℕ) (bits : ℕ → ℕ → Fp) (p : ℕ → Ys → ℕ → Fp)
    (hb : ∀ i (hi : i < cs.val.length), CoinBits m cs.val[i] (B i) (bits i) ∧ CoinPairs m cs.val[i] (Q i) (p i) ∧
      ¬ m.Waits (Wv.run (Q i) 320) ∧ segsOf cs.val[i].comparisons = [])
    (t : m.PreTake false (328 * cs.val.length)) (fit : m.Fits (2163 * cs.val.length)) (hc : m.Spare (328 * cs.val.length)) :
    Circuit.level_loop0 ⟨0#usize, alloc.vec.Vec.len cs⟩ cs c 1#usize ⦃ z => ∃ m', ∃ K' : ℕ → Ys → List (List (Fp × Fp)),
      Went pts c m z.2 m' (2163 * cs.val.length) ∧ m.Takes m' (328 * cs.val.length) ∧ z.1.val.length = cs.val.length ∧
      (∀ i (hi : i < z.1.val.length), CoinBits m' z.1.val[i] (B i) (bits i) ∧ CoinPairs m' z.1.val[i] (Q i) (p i) ∧
        (segsOf z.1.val[i].comparisons).map (·.length) = List.replicate 13 12 ++ List.replicate 2 11 ∧
        ∀ ys, m'.SegsAt ys (segsOf z.1.val[i].comparisons) (K' i ys)) ∧
      ∀ ys n, Steps pts ys m m'
        ((List.range cs.val.length).flatMap fun i => ((List.range 15).map (coinSeg (bits i) (p i ys))).map (mergeRounds (n + 1)))
        ((List.range cs.val.length).flatMap fun i => (K' i ys).map (mergeRounds n)) ⦄ := by
  unfold Circuit.level_loop0
  refine Fips.range_loop _ cs.val.length (fun k (z : alloc.vec.Vec circuit.Coin × program.Program) => ∃ m',
      ∃ K' : ℕ → Ys → List (List (Fp × Fp)), Went pts c m z.2 m' (2163 * k) ∧ m.Takes m' (328 * k) ∧
      z.1.val.length = cs.val.length ∧ (∀ i, k ≤ i → z.1.val[i]? = cs.val[i]?) ∧
      (∀ i (hi : i < z.1.val.length), i < k → CoinBits m' z.1.val[i] (B i) (bits i) ∧ CoinPairs m' z.1.val[i] (Q i) (p i) ∧
        (segsOf z.1.val[i].comparisons).map (·.length) = List.replicate 13 12 ++ List.replicate 2 11 ∧
        ∀ ys, m'.SegsAt ys (segsOf z.1.val[i].comparisons) (K' i ys)) ∧
      ∀ ys n, Steps pts ys m m'
        ((List.range k).flatMap fun i => ((List.range 15).map (coinSeg (bits i) (p i ys))).map (mergeRounds (n + 1)))
        ((List.range k).flatMap fun i => (K' i ys).map (mergeRounds n))) _ _ _
    (by simp) (by simp) ⟨m, fun _ _ => [], ⟨h, .refl c, .refl m _, f⟩, takes_refl m, rfl, fun _ _ => rfl,
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun ys n => by simpa using ((Quiet.refl m).boards f (.refl m 0) (ys := ys)).steps_nil⟩ ?_ ?_
  · rintro k it it' ⟨cs1, c1⟩ hk e ⟨m1, K1, w1, tk1, l1, same1, done1, st1⟩
    simp only at w1 l1 same1 done1 st1
    unfold Circuit.level_loop0.body
    simp only [e, bind_tc_ok]
    have hk1 : k.val < cs1.val.length := by omega
    step as ⟨x, back, ex, eback⟩
    have e0 : cs1.val[k.val]? = cs.val[k.val]? := same1 k.val le_rfl
    have hx : x = cs.val[k.val]'(by omega) := by
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem (by omega)] at e0
      simp only [Option.some.injEq] at e0; rw [← e0]; simpa using ex
    obtain ⟨hbits, hpairs, hready, hseg⟩ := hb k.val (by omega)
    have g1 := w1.grows
    have hx1 : CoinBits m1 x (B k.val) (bits k.val) := hx ▸ hbits.grows g1
    have hx2 : CoinPairs m1 x (Q k.val) (p k.val) := hx ▸ hpairs.grows g1
    have hx3 : ¬ m1.Waits (Wv.run (Q k.val) 320) := hpairs.has.ready g1 hready
    have t1 : m1.PreTake false 328 := by
      unfold PreTake at t ⊢; rw [tk1.1, g1.same.2.2.1]; nlinarith
    refine spec_bind (coin_round1_spec w1.is w1.fine hx1 hx2 hx3 (hx ▸ hseg) t1
      (Fits.after (fit.mono (show 2163 * k.val + 2163 ≤ 2163 * cs.val.length by nlinarith)) g1)
      (Spare.after (hc.mono (show 328 * k.val + 328 ≤ 328 * cs.val.length by nlinarith)) tk1)) fun z hz => ?_
    obtain ⟨x', c2⟩ := z
    obtain ⟨m2, w2, tk2, ex', hlen', K2, hK2⟩ := hz
    refine (spec_ok _).2 ⟨_, rfl, m2, fun i => if i = k.val then K2 else K1 i, (w1.trans w2).mono (by ring_nf; omega),
      (by have := takes_trans tk1 tk2; rwa [show 328 * (k.val + 1) = 328 * k.val + 328 by ring]), ?_, ?_, ?_, ?_⟩
    · simp [eback, l1]
    · intro i hi'
      simp only [eback, alloc.vec.Vec.set_val_eq]
      rw [List.getElem?_set_ne (by omega)]
      exact same1 i (by omega)
    · intro i hi' hik
      simp only [eback, alloc.vec.Vec.set_val_eq] at hi' ⊢
      rw [List.getElem_set]
      split
      · rename_i hik'
        subst hik'
        have a1 := hx1.grows w2.grows
        have a2 := hx2.grows w2.grows
        refine ⟨by rw [ex']; exact ⟨a1.numbers, a1.noise, a1.candidates, a1.has, a1.ready⟩,
          by rw [ex']; exact ⟨a2.parts, a2.has⟩, hlen', fun ys => by rw [if_pos rfl]; exact (hK2 ys).1⟩
      · rename_i hik'
        simp only [if_neg (Ne.symm hik')]
        obtain ⟨a1, a2, a3, a4⟩ := done1 i (by simpa using hi') (by omega)
        exact ⟨a1.grows w2.grows, a2.grows w2.grows, a3, fun ys => (a4 ys).grows w2.grows⟩
    · intro ys n
      have b2 := (hK2 ys).2 n
      rw [show List.range (k.val + 1) = List.range k.val ++ [k.val] from List.range_succ, List.flatMap_append, List.flatMap_append]
      have e3 : (fun i => (if i = k.val then K2 else K1 i) ys) = fun i => if i = k.val then K2 ys else K1 i ys := by
        funext i; split <;> rfl
      have st := (st1 ys n).append (by simpa using b2)
      have ec := flatMap_range_congr k.val (fun i => List.map (mergeRounds n) ((if i = k.val then K2 else K1 i) ys))
        (fun i => List.map (mergeRounds n) (K1 i ys)) fun i hi => by simp only [if_neg (show i ≠ k.val by omega)]
      simp only [List.flatMap_singleton] at st ⊢
      rw [ec]
      simpa using st
  · rintro it ⟨cs1, c1⟩ e ⟨m1, K1, w1, tk1, l1, same1, done1, st1⟩
    simp only at w1 l1 same1 done1 st1
    unfold Circuit.level_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, K1, w1, tk1, l1, fun i hi => done1 i hi (by rw [← l1]; exact hi), st1⟩

theorem joins1_loop_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (cs : alloc.vec.Vec circuit.Coin)
    (B Q : ℕ → ℕ) (bits : ℕ → ℕ → Fp) (p : ℕ → Ys → ℕ → Fp)
    (hb : ∀ i (hi : i < cs.val.length), CoinBits m cs.val[i] (B i) (bits i) ∧ CoinPairs m cs.val[i] (Q i) (p i) ∧
      ¬ m.Waits (Wv.run (Q i) 320))
    (t : m.PreTake false (24 * cs.val.length)) (fit : m.Fits (96 * cs.val.length)) (hc : m.Spare (24 * cs.val.length)) :
    Circuit.level_loop1 ⟨0#usize, alloc.vec.Vec.len cs⟩ cs c 1#usize ⦃ z => ∃ m',
      ∃ s : ℕ → ℕ → Ys → ℕ → Fp, Went pts c m z.2 m' (96 * cs.val.length) ∧ m.Takes m' (24 * cs.val.length) ∧
      z.1.val.length = cs.val.length ∧
      (∀ i (hi : i < z.1.val.length), ∀ (hi' : i < cs.val.length), z.1.val[i] = { cs.val[i] with sets := z.1.val[i].sets } ∧
        CoinSets m' z.1.val[i] made1 (s i)) ∧
      ∀ ys, Steps pts ys m m'
        ((List.range cs.val.length).flatMap fun i => [(coinGate (bits i) (p i ys) 0).oneHot, (coinGate (bits i) (p i ys) 1).oneHot])
        ((List.range cs.val.length).flatMap fun i => [hotAfter (s i 0 ys), hotAfter (s i 1 ys)]) ⦄ := by
  unfold Circuit.level_loop1
  refine Fips.range_loop _ cs.val.length (fun k (z : alloc.vec.Vec circuit.Coin × program.Program) => ∃ m',
      ∃ s : ℕ → ℕ → Ys → ℕ → Fp, Went pts c m z.2 m' (96 * k) ∧ m.Takes m' (24 * k) ∧
      z.1.val.length = cs.val.length ∧ (∀ i, k ≤ i → z.1.val[i]? = cs.val[i]?) ∧
      (∀ i (hi : i < z.1.val.length), ∀ (hi' : i < cs.val.length), i < k →
        z.1.val[i] = { cs.val[i] with sets := z.1.val[i].sets } ∧ CoinSets m' z.1.val[i] made1 (s i)) ∧
      ∀ ys, Steps pts ys m m'
        ((List.range k).flatMap fun i => [(coinGate (bits i) (p i ys) 0).oneHot, (coinGate (bits i) (p i ys) 1).oneHot])
        ((List.range k).flatMap fun i => [hotAfter (s i 0 ys), hotAfter (s i 1 ys)])) _ _ _
    (by simp) (by simp) ⟨m, fun _ _ _ _ => 0, ⟨h, .refl c, .refl m _, f⟩, takes_refl m, rfl, fun _ _ => rfl,
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun ys => by simpa using ((Quiet.refl m).boards f (.refl m 0) (ys := ys)).steps_nil⟩ ?_ ?_
  · rintro k it it' ⟨cs1, c1⟩ hk e ⟨m1, s1, w1, tk1, l1, same1, done1, st1⟩
    simp only at w1 l1 same1 done1 st1
    unfold Circuit.level_loop1.body
    simp only [e, bind_tc_ok]
    have hk1 : k.val < cs1.val.length := by omega
    step as ⟨x, back, ex, eback⟩
    have e0 : cs1.val[k.val]? = cs.val[k.val]? := same1 k.val le_rfl
    have hx : x = cs.val[k.val]'(by omega) := by
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem (by omega)] at e0
      simp only [Option.some.injEq] at e0; rw [← e0]; simpa using ex
    obtain ⟨hbits, hpairs, hready⟩ := hb k.val (by omega)
    have g1 := w1.grows
    have hx1 : CoinBits m1 x (B k.val) (bits k.val) := hx ▸ hbits.grows g1
    have hx2 : CoinPairs m1 x (Q k.val) (p k.val) := hx ▸ hpairs.grows g1
    have hx3 : ¬ m1.Waits (Wv.run (Q k.val) 320) := hpairs.has.ready g1 hready
    have t1 : m1.PreTake false 24 := by
      unfold PreTake at t ⊢; rw [tk1.1, g1.same.2.2.1]; nlinarith
    refine spec_bind (joins1_spec w1.is w1.fine hx1 hx2 hx3 t1
      (Fits.after (fit.mono (show 96 * k.val + 96 ≤ 96 * cs.val.length by nlinarith)) g1)
      (Spare.after (hc.mono (show 24 * k.val + 24 ≤ 24 * cs.val.length by nlinarith)) tk1)) fun z hz => ?_
    obtain ⟨x', c2⟩ := z
    obtain ⟨m2, s2, w2, tk2, ex', hs2, st2⟩ := hz
    refine (spec_ok _).2 ⟨_, rfl, m2, fun i => if i = k.val then s2 else s1 i, (w1.trans w2).mono (by ring_nf; omega),
      (by have := takes_trans tk1 tk2; rwa [show 24 * (k.val + 1) = 24 * k.val + 24 by ring]), ?_, ?_, ?_, ?_⟩
    · simp [eback, l1]
    · intro i hi'
      simp only [eback, alloc.vec.Vec.set_val_eq]
      rw [List.getElem?_set_ne (by omega)]
      exact same1 i (by omega)
    · intro i hi' hi2 hik
      simp only [eback, alloc.vec.Vec.set_val_eq] at hi' ⊢
      rw [List.getElem_set]
      split
      · rename_i hik'
        subst hik'
        refine ⟨by rw [ex', hx], by rw [if_pos rfl]; exact hs2⟩
      · rename_i hik'
        simp only [if_neg (Ne.symm hik')]
        obtain ⟨a1, a2⟩ := done1 i (by simpa using hi') hi2 (by omega)
        exact ⟨a1, fun k' hk' => (a2 k' hk').grows w2.grows⟩
    · intro ys
      have st := (st1 ys).append (st2 ys)
      have ec := flatMap_range_congr k.val (fun i => [hotAfter ((if i = k.val then s2 else s1 i) 0 ys),
          hotAfter ((if i = k.val then s2 else s1 i) 1 ys)])
        (fun i => [hotAfter (s1 i 0 ys), hotAfter (s1 i 1 ys)]) fun i hi => by simp only [if_neg (show i ≠ k.val by omega)]
      rw [show List.range (k.val + 1) = List.range k.val ++ [k.val] from List.range_succ, List.flatMap_append, List.flatMap_append]
      simp only [List.flatMap_singleton] at st ⊢
      rw [ec]
      simpa using st
  · rintro it ⟨cs1, c1⟩ e ⟨m1, s1, w1, tk1, l1, same1, done1, st1⟩
    simp only at w1 l1 same1 done1 st1
    unfold Circuit.level_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, s1, w1, tk1, l1, fun i hi hi' => done1 i hi hi' (by omega), st1⟩

theorem round1_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (x : batch.Circuit)
    (B Q : ℕ → ℕ) (bits : ℕ → ℕ → Fp) (p : ℕ → Ys → ℕ → Fp)
    (hb : ∀ i (hi : i < x.coins.val.length), CoinBits m x.coins.val[i] (B i) (bits i) ∧ CoinPairs m x.coins.val[i] (Q i) (p i) ∧
      ¬ m.Waits (Wv.run (Q i) 320) ∧ segsOf x.coins.val[i].comparisons = [])
    (t : m.PreTake false (352 * x.coins.val.length)) (fit : m.Fits (2259 * x.coins.val.length))
    (hc : m.Spare (352 * x.coins.val.length)) :
    x.level c 1#usize ⦃ z => ∃ m', ∃ K' : ℕ → Ys → List (List (Fp × Fp)), ∃ s : ℕ → ℕ → Ys → ℕ → Fp,
      Went pts c m z.2 m' (2259 * x.coins.val.length) ∧ m.Takes m' (352 * x.coins.val.length) ∧ z.1.blocks = x.blocks ∧
      z.1.coins.val.length = x.coins.val.length ∧
      (∀ i (hi : i < z.1.coins.val.length), CoinBits m' z.1.coins.val[i] (B i) (bits i) ∧
        CoinPairs m' z.1.coins.val[i] (Q i) (p i) ∧
        (segsOf z.1.coins.val[i].comparisons).map (·.length) = List.replicate 13 12 ++ List.replicate 2 11 ∧
        (∀ ys, m'.SegsAt ys (segsOf z.1.coins.val[i].comparisons) (K' i ys)) ∧ CoinSets m' z.1.coins.val[i] made1 (s i)) ∧
      ∃ mr, (∀ ys n, Steps pts ys m mr
        ((List.range x.coins.val.length).flatMap fun i => ((List.range 15).map (coinSeg (bits i) (p i ys))).map (mergeRounds (n + 1)))
        ((List.range x.coins.val.length).flatMap fun i => (K' i ys).map (mergeRounds n))) ∧
      ∀ ys, Steps pts ys mr m'
        ((List.range x.coins.val.length).flatMap fun i => [(coinGate (bits i) (p i ys) 0).oneHot, (coinGate (bits i) (p i ys) 1).oneHot])
        ((List.range x.coins.val.length).flatMap fun i => [hotAfter (s i 0 ys), hotAfter (s i 1 ys)]) ⦄ := by
  unfold Circuit.level
  refine spec_bind (round1_loop_spec h f x.coins B Q bits p hb (by unfold PreTake at t ⊢; nlinarith)
    (fit.mono (by nlinarith)) (hc.mono (by nlinarith))) fun z hz => ?_
  obtain ⟨v, c1⟩ := z
  obtain ⟨m1, K1, w1, tk1, l1, d1, st1⟩ := hz
  dsimp only at w1 l1 d1 st1
  simp only [show (1#usize : Usize) < 3#usize from by decide, if_true]
  have g1 := w1.grows
  refine spec_bind (joins1_loop_spec w1.is w1.fine v B Q bits p (fun i hi => ?_) ?_ ?_ ?_) fun z hz => ?_
  · obtain ⟨a1, a2, -, -⟩ := d1 i hi
    obtain ⟨-, b2, b3, -⟩ := hb i (by omega)
    exact ⟨a1, a2, b2.has.ready g1 b3⟩
  · unfold PreTake at t ⊢; rw [tk1.1, g1.same.2.2.1, l1]; nlinarith
  · rw [l1]; exact Fits.after (fit.mono (by nlinarith)) g1
  · rw [l1]; exact Spare.after (hc.mono (by nlinarith)) tk1
  obtain ⟨v1, c2⟩ := z
  obtain ⟨m2, s, w2, tk2, l2, d2, st2⟩ := hz
  dsimp only at w2 l2 d2 st2 ⊢
  refine (spec_ok _).2 ⟨m2, K1, s, (w1.trans w2).mono (by rw [l1]; omega), ?_, rfl, by rw [l2, l1], fun i hi => ?_, m1, st1, ?_⟩
  · have := takes_trans tk1 tk2; rw [l1] at this; rwa [show 352 * x.coins.val.length = 328 * x.coins.val.length + 24 * x.coins.val.length by ring]
  · have hi1 : i < v.val.length := by rw [← l2]; exact hi
    obtain ⟨e2, hs⟩ := d2 i hi hi1
    obtain ⟨a1, a2, a3, a4⟩ := d1 i hi1
    refine ⟨?_, ?_, by rw [e2]; exact a3, fun ys => by rw [e2]; exact (a4 ys).grows w2.grows, hs⟩
    · have b1 := a1.grows w2.grows; rw [e2]; exact ⟨b1.numbers, b1.noise, b1.candidates, b1.has, b1.ready⟩
    · have b2 := a2.grows w2.grows; rw [e2]; exact ⟨b2.parts, b2.has⟩
  · rw [← l1]; exact st2

end Refine.MoulinMajorityFull.Batch
