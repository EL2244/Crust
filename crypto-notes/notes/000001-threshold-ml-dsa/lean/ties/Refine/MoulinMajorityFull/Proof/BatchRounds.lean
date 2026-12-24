import Refine.MoulinMajorityFull.Proof.BatchRound1
open Moulin moulin_majority_full.program
open moulin_majority_full.batch
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

def sizeOf (ls : List ℕ) : ℕ := (ls.map joinCount).sum
def roomOf (ls : List ℕ) : ℕ := 4 * sizeOf ls + (ls.map (· / 2)).sum
theorem sizeOf_eq {L : List (List (ℕ × ℕ))} {ls : List ℕ} (e : L.map (·.length) = ls) : roundSize L = sizeOf ls := by
  rw [roundSize, sizeOf, ← e, List.map_map]; rfl
theorem roomOf_eq {L : List (List (ℕ × ℕ))} {ls : List ℕ} (e : L.map (·.length) = ls) : roundRoom L = roomOf ls := by
  rw [roundRoom, roomOf, sizeOf_eq e, ← e, List.map_map]; rfl

theorem rounds_loop_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (cs : alloc.vec.Vec circuit.Coin)
    (r : Usize) (hr : r.val ≠ 1) (ls : List ℕ) (K : ℕ → Ys → List (List (Fp × Fp)))
    (hb : ∀ i (hi : i < cs.val.length), (segsOf cs.val[i].comparisons).map (·.length) = ls ∧
      (∀ ys, m.SegsAt ys (segsOf cs.val[i].comparisons) (K i ys)) ∧ m.SegsFree (segsOf cs.val[i].comparisons))
    (t : m.PreTake false (sizeOf ls * cs.val.length)) (fit : m.Fits (roomOf ls * cs.val.length))
    (hc : m.Spare (sizeOf ls * cs.val.length)) :
    Circuit.level_loop0 ⟨0#usize, alloc.vec.Vec.len cs⟩ cs c r ⦃ z => ∃ m', ∃ K' : ℕ → Ys → List (List (Fp × Fp)),
      Went pts c m z.2 m' (roomOf ls * cs.val.length) ∧ m.Takes m' (sizeOf ls * cs.val.length) ∧
      z.1.val.length = cs.val.length ∧
      (∀ i (hi : i < z.1.val.length), ∀ (hi' : i < cs.val.length),
        z.1.val[i] = { cs.val[i] with comparisons := z.1.val[i].comparisons } ∧
        (segsOf z.1.val[i].comparisons).map (·.length) = ls.map (fun n => (n + 1) / 2) ∧
        ∀ ys, m'.SegsAt ys (segsOf z.1.val[i].comparisons) (K' i ys)) ∧
      ∀ ys n, Steps pts ys m m'
        ((List.range cs.val.length).flatMap fun i => (K i ys).map (mergeRounds (n + 1)))
        ((List.range cs.val.length).flatMap fun i => (K' i ys).map (mergeRounds n)) ⦄ := by
  unfold Circuit.level_loop0
  refine Fips.range_loop _ cs.val.length (fun k (z : alloc.vec.Vec circuit.Coin × program.Program) => ∃ m',
      ∃ K' : ℕ → Ys → List (List (Fp × Fp)), Went pts c m z.2 m' (roomOf ls * k) ∧ m.Takes m' (sizeOf ls * k) ∧
      z.1.val.length = cs.val.length ∧ (∀ i, k ≤ i → z.1.val[i]? = cs.val[i]?) ∧
      (∀ i (hi : i < z.1.val.length), ∀ (hi' : i < cs.val.length), i < k →
        z.1.val[i] = { cs.val[i] with comparisons := z.1.val[i].comparisons } ∧
        (segsOf z.1.val[i].comparisons).map (·.length) = ls.map (fun n => (n + 1) / 2) ∧
        ∀ ys, m'.SegsAt ys (segsOf z.1.val[i].comparisons) (K' i ys)) ∧
      ∀ ys n, Steps pts ys m m'
        ((List.range k).flatMap fun i => (K i ys).map (mergeRounds (n + 1)))
        ((List.range k).flatMap fun i => (K' i ys).map (mergeRounds n))) _ _ _
    (by simp) (by simp) ⟨m, fun _ _ => [], ⟨h, .refl c, .refl m _, f⟩, takes_refl m, rfl, fun _ _ => rfl,
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun ys n => by simpa using ((Quiet.refl m).boards f (.refl m 0) (ys := ys)).steps_nil⟩ ?_ ?_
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
    obtain ⟨hlen, hK, hfree⟩ := hb k.val (by omega)
    have g1 := w1.grows
    have ex0 := hx ▸ hlen
    have t1 : m1.PreTake false (roundSize (segsOf x.comparisons)) := by
      rw [hx, sizeOf_eq hlen]; unfold PreTake at t ⊢; rw [tk1.1, g1.same.2.2.1]; nlinarith
    refine spec_bind (coin_round_spec w1.is w1.fine r hr (fun ys => hx ▸ (hK ys).grows g1) (hx ▸ hfree.grows g1) t1
      (by rw [hx, roomOf_eq hlen]; exact Fits.after (fit.mono (show roomOf ls * k.val + roomOf ls ≤ roomOf ls * cs.val.length by nlinarith)) g1)
      (by rw [hx, sizeOf_eq hlen]; exact Spare.after (hc.mono (show sizeOf ls * k.val + sizeOf ls ≤ sizeOf ls * cs.val.length by nlinarith)) tk1))
      fun z hz => ?_
    obtain ⟨x', c2⟩ := z
    obtain ⟨m2, w2, tk2, ex', hlen', K2, hK2⟩ := hz
    rw [hx, roomOf_eq hlen] at w2
    rw [hx, sizeOf_eq hlen] at tk2
    refine (spec_ok _).2 ⟨_, rfl, m2, fun i => if i = k.val then K2 else K1 i, (w1.trans w2).mono (by ring_nf; omega),
      (by have := takes_trans tk1 tk2; rwa [show sizeOf ls * (k.val + 1) = sizeOf ls * k.val + sizeOf ls by ring]), ?_, ?_, ?_, ?_⟩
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
        refine ⟨by rw [ex', hx], by rw [hlen', hx, ← hlen, List.map_map]; rfl, fun ys => by rw [if_pos rfl]; exact (hK2 ys).1⟩
      · rename_i hik'
        simp only [if_neg (Ne.symm hik')]
        obtain ⟨a1, a2, a3⟩ := done1 i (by simpa using hi') hi2 (by omega)
        exact ⟨a1, a2, fun ys => (a3 ys).grows w2.grows⟩
    · intro ys n
      have b2 := (hK2 ys).2 n
      have st := (st1 ys n).append b2
      have ec := flatMap_range_congr k.val (fun i => List.map (mergeRounds n) ((if i = k.val then K2 else K1 i) ys))
        (fun i => List.map (mergeRounds n) (K1 i ys)) fun i hi => by simp only [if_neg (show i ≠ k.val by omega)]
      rw [show List.range (k.val + 1) = List.range k.val ++ [k.val] from List.range_succ, List.flatMap_append, List.flatMap_append]
      simp only [List.flatMap_singleton] at st ⊢
      rw [ec]
      simpa using st
  · rintro it ⟨cs1, c1⟩ e ⟨m1, K1, w1, tk1, l1, same1, done1, st1⟩
    simp only at w1 l1 same1 done1 st1
    unfold Circuit.level_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, K1, w1, tk1, l1, fun i hi hi' => done1 i hi hi' (by omega), st1⟩

theorem joins2_loop_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (cs : alloc.vec.Vec circuit.Coin)
    (s : ℕ → ℕ → Ys → ℕ → Fp)
    (hb : ∀ i (hi : i < cs.val.length), CoinSets m cs.val[i] made1 (s i) ∧ CoinSetsFree m cs.val[i] made1)
    (t : m.PreTake false (210 * cs.val.length)) (fit : m.Fits (840 * cs.val.length)) (hc : m.Spare (210 * cs.val.length)) :
    Circuit.level_loop1 ⟨0#usize, alloc.vec.Vec.len cs⟩ cs c 2#usize ⦃ z => ∃ m',
      ∃ s' : ℕ → ℕ → Ys → ℕ → Fp, Went pts c m z.2 m' (840 * cs.val.length) ∧ m.Takes m' (210 * cs.val.length) ∧
      z.1.val.length = cs.val.length ∧
      (∀ i (hi : i < z.1.val.length), ∀ (hi' : i < cs.val.length), z.1.val[i] = { cs.val[i] with sets := z.1.val[i].sets } ∧
        CoinSets m' z.1.val[i] made2 (s' i)) ∧
      ∀ ys, Steps pts ys m m'
        ((List.range cs.val.length).flatMap fun i => [hotAfter (s i 0 ys), hotAfter (s i 1 ys)])
        ((List.range cs.val.length).flatMap fun i => [.done (hotEnd (s' i 0 ys)), .done (hotEnd (s' i 1 ys))]) ⦄ := by
  unfold Circuit.level_loop1
  refine Fips.range_loop _ cs.val.length (fun k (z : alloc.vec.Vec circuit.Coin × program.Program) => ∃ m',
      ∃ s' : ℕ → ℕ → Ys → ℕ → Fp, Went pts c m z.2 m' (840 * k) ∧ m.Takes m' (210 * k) ∧
      z.1.val.length = cs.val.length ∧ (∀ i, k ≤ i → z.1.val[i]? = cs.val[i]?) ∧
      (∀ i (hi : i < z.1.val.length), ∀ (hi' : i < cs.val.length), i < k →
        z.1.val[i] = { cs.val[i] with sets := z.1.val[i].sets } ∧ CoinSets m' z.1.val[i] made2 (s' i)) ∧
      ∀ ys, Steps pts ys m m'
        ((List.range k).flatMap fun i => [hotAfter (s i 0 ys), hotAfter (s i 1 ys)])
        ((List.range k).flatMap fun i => [.done (hotEnd (s' i 0 ys)), .done (hotEnd (s' i 1 ys))])) _ _ _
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
    obtain ⟨hsets, hfree⟩ := hb k.val (by omega)
    have g1 := w1.grows
    have hx1 : CoinSets m1 x made1 (s k.val) := hx ▸ fun k' hk' => (hsets k' hk').grows g1
    have hx2 : CoinSetsFree m1 x made1 := hx ▸ fun k' hk' => (hfree k' hk').grows (hsets k' hk') g1
    have t1 : m1.PreTake false 210 := by
      unfold PreTake at t ⊢; rw [tk1.1, g1.same.2.2.1]; nlinarith
    refine spec_bind (joins2_spec w1.is w1.fine hx1 hx2 t1
      (Fits.after (fit.mono (show 840 * k.val + 840 ≤ 840 * cs.val.length by nlinarith)) g1)
      (Spare.after (hc.mono (show 210 * k.val + 210 ≤ 210 * cs.val.length by nlinarith)) tk1)) fun z hz => ?_
    obtain ⟨x', c2⟩ := z
    obtain ⟨m2, s2, w2, tk2, ex', hs2, st2⟩ := hz
    refine (spec_ok _).2 ⟨_, rfl, m2, fun i => if i = k.val then s2 else s1 i, (w1.trans w2).mono (by ring_nf; omega),
      (by have := takes_trans tk1 tk2; rwa [show 210 * (k.val + 1) = 210 * k.val + 210 by ring]), ?_, ?_, ?_, ?_⟩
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
      have ec := flatMap_range_congr k.val (fun i => [(Program.done (hotEnd ((if i = k.val then s2 else s1 i) 0 ys)) : MoulinMajority.Program Fp (ℕ → Fp)),
          .done (hotEnd ((if i = k.val then s2 else s1 i) 1 ys))])
        (fun i => [.done (hotEnd (s1 i 0 ys)), .done (hotEnd (s1 i 1 ys))]) fun i hi => by simp only [if_neg (show i ≠ k.val by omega)]
      rw [show List.range (k.val + 1) = List.range k.val ++ [k.val] from List.range_succ, List.flatMap_append, List.flatMap_append]
      simp only [List.flatMap_singleton] at st ⊢
      rw [ec]
      simpa using st
  · rintro it ⟨cs1, c1⟩ e ⟨m1, s1, w1, tk1, l1, same1, done1, st1⟩
    simp only at w1 l1 same1 done1 st1
    unfold Circuit.level_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, s1, w1, tk1, l1, fun i hi hi' => done1 i hi hi' (by omega), st1⟩

theorem round2_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (x : batch.Circuit)
    (B : ℕ → ℕ) (bits : ℕ → ℕ → Fp) (ls : List ℕ) (K : ℕ → Ys → List (List (Fp × Fp))) (s : ℕ → ℕ → Ys → ℕ → Fp)
    (hb : ∀ i (hi : i < x.coins.val.length), CoinBits m x.coins.val[i] (B i) (bits i) ∧
      (segsOf x.coins.val[i].comparisons).map (·.length) = ls ∧ (∀ ys, m.SegsAt ys (segsOf x.coins.val[i].comparisons) (K i ys)) ∧
      m.SegsFree (segsOf x.coins.val[i].comparisons) ∧ CoinSets m x.coins.val[i] made1 (s i) ∧ CoinSetsFree m x.coins.val[i] made1)
    (t : m.PreTake false ((sizeOf ls + 210) * x.coins.val.length)) (fit : m.Fits ((roomOf ls + 840) * x.coins.val.length))
    (hc : m.Spare ((sizeOf ls + 210) * x.coins.val.length)) :
    x.level c 2#usize ⦃ z => ∃ m', ∃ K' : ℕ → Ys → List (List (Fp × Fp)), ∃ s' : ℕ → ℕ → Ys → ℕ → Fp,
      Went pts c m z.2 m' ((roomOf ls + 840) * x.coins.val.length) ∧ m.Takes m' ((sizeOf ls + 210) * x.coins.val.length) ∧
      z.1.blocks = x.blocks ∧ z.1.coins.val.length = x.coins.val.length ∧
      (∀ i (hi : i < z.1.coins.val.length), CoinBits m' z.1.coins.val[i] (B i) (bits i) ∧
        (segsOf z.1.coins.val[i].comparisons).map (·.length) = ls.map (fun n => (n + 1) / 2) ∧
        (∀ ys, m'.SegsAt ys (segsOf z.1.coins.val[i].comparisons) (K' i ys)) ∧ CoinSets m' z.1.coins.val[i] made2 (s' i)) ∧
      ∃ mr, (∀ ys n, Steps pts ys m mr
        ((List.range x.coins.val.length).flatMap fun i => (K i ys).map (mergeRounds (n + 1)))
        ((List.range x.coins.val.length).flatMap fun i => (K' i ys).map (mergeRounds n))) ∧
      ∀ ys, Steps pts ys mr m'
        ((List.range x.coins.val.length).flatMap fun i => [hotAfter (s i 0 ys), hotAfter (s i 1 ys)])
        ((List.range x.coins.val.length).flatMap fun i => [.done (hotEnd (s' i 0 ys)), .done (hotEnd (s' i 1 ys))]) ⦄ := by
  unfold Circuit.level
  refine spec_bind (rounds_loop_spec h f x.coins 2#usize (by decide) ls K (fun i hi => ⟨(hb i hi).2.1, (hb i hi).2.2.1, (hb i hi).2.2.2.1⟩)
    (by unfold PreTake at t ⊢; nlinarith) (fit.mono (by nlinarith)) (hc.mono (by nlinarith))) fun z hz => ?_
  obtain ⟨v, c1⟩ := z
  obtain ⟨m1, K1, w1, tk1, l1, d1, st1⟩ := hz
  dsimp only at w1 l1 d1 st1
  simp only [show (2#usize : Usize) < 3#usize from by decide, if_true]
  have g1 := w1.grows
  have hsv : ∀ i (hi : i < v.val.length), CoinSets m1 v.val[i] made1 (s i) ∧ CoinSetsFree m1 v.val[i] made1 := fun i hi => by
    have hi' : i < x.coins.val.length := by omega
    obtain ⟨e1, -, -⟩ := d1 i hi hi'
    obtain ⟨-, -, -, -, b5, b6⟩ := hb i hi'
    rw [e1]
    exact ⟨fun k hk => (b5 k hk).grows g1, fun k hk => (b6 k hk).grows (b5 k hk) g1⟩
  refine spec_bind (joins2_loop_spec w1.is w1.fine v s hsv ?_ ?_ ?_) fun z hz => ?_
  · unfold PreTake at t ⊢; rw [tk1.1, g1.same.2.2.1, l1]; nlinarith
  · rw [l1]; exact Fits.after (fit.mono (by nlinarith)) g1
  · rw [l1]; exact Spare.after (hc.mono (by nlinarith)) tk1
  obtain ⟨v1, c2⟩ := z
  obtain ⟨m2, s', w2, tk2, l2, d2, st2⟩ := hz
  dsimp only at w2 l2 d2 st2 ⊢
  refine (spec_ok _).2 ⟨m2, K1, s', (w1.trans w2).mono (by rw [l1]; ring_nf; omega), ?_, rfl, by rw [l2, l1], fun i hi => ?_, m1,
    st1, by rw [← l1]; exact st2⟩
  · have := takes_trans tk1 tk2; rw [l1] at this; rwa [show (sizeOf ls + 210) * x.coins.val.length =
      sizeOf ls * x.coins.val.length + 210 * x.coins.val.length by ring]
  · have hi1 : i < v.val.length := by rw [← l2]; exact hi
    have hi2 : i < x.coins.val.length := by omega
    obtain ⟨e2, hs⟩ := d2 i hi hi1
    obtain ⟨e1, a2, a3⟩ := d1 i hi1 hi2
    have b1 := ((hb i hi2).1.grows g1).grows w2.grows
    refine ⟨?_, by rw [e2]; exact a2, fun ys => by rw [e2]; exact (a3 ys).grows w2.grows, hs⟩
    rw [e2, e1]; exact ⟨b1.numbers, b1.noise, b1.candidates, b1.has, b1.ready⟩

theorem round_later_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (x : batch.Circuit)
    (r : Usize) (hr : 3 ≤ r.val) (ls : List ℕ) (K : ℕ → Ys → List (List (Fp × Fp)))
    (hb : ∀ i (hi : i < x.coins.val.length), (segsOf x.coins.val[i].comparisons).map (·.length) = ls ∧
      (∀ ys, m.SegsAt ys (segsOf x.coins.val[i].comparisons) (K i ys)) ∧ m.SegsFree (segsOf x.coins.val[i].comparisons))
    (t : m.PreTake false (sizeOf ls * x.coins.val.length)) (fit : m.Fits (roomOf ls * x.coins.val.length))
    (hc : m.Spare (sizeOf ls * x.coins.val.length)) :
    x.level c r ⦃ z => ∃ m', ∃ K' : ℕ → Ys → List (List (Fp × Fp)),
      Went pts c m z.2 m' (roomOf ls * x.coins.val.length) ∧ m.Takes m' (sizeOf ls * x.coins.val.length) ∧
      z.1.blocks = x.blocks ∧ z.1.coins.val.length = x.coins.val.length ∧
      (∀ i (hi : i < z.1.coins.val.length), ∀ (hi' : i < x.coins.val.length),
        z.1.coins.val[i] = { x.coins.val[i] with comparisons := z.1.coins.val[i].comparisons } ∧
        (segsOf z.1.coins.val[i].comparisons).map (·.length) = ls.map (fun n => (n + 1) / 2) ∧
        ∀ ys, m'.SegsAt ys (segsOf z.1.coins.val[i].comparisons) (K' i ys)) ∧
      ∀ ys n, Steps pts ys m m'
        ((List.range x.coins.val.length).flatMap fun i => (K i ys).map (mergeRounds (n + 1)))
        ((List.range x.coins.val.length).flatMap fun i => (K' i ys).map (mergeRounds n)) ⦄ := by
  unfold Circuit.level
  refine spec_bind (rounds_loop_spec h f x.coins r (by omega) ls K hb t fit hc) fun z hz => ?_
  obtain ⟨v, c1⟩ := z
  obtain ⟨m1, K1, w1, tk1, l1, d1, st1⟩ := hz
  dsimp only at w1 l1 d1 st1
  simp only [show ¬ (r < 3#usize) from by scalar_tac, if_false]
  exact (spec_ok _).2 ⟨m1, K1, w1, tk1, rfl, l1, d1, st1⟩

end Refine.MoulinMajorityFull.Batch
