import Refine.MoulinMajorityFull.Proof.BatchNew
open Moulin MoulinMajority moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

theorem pairs_loop_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (cs : alloc.vec.Vec circuit.Coin)
    (B : ℕ → ℕ) (bits : ℕ → ℕ → Fp) (hb : ∀ i (hi : i < cs.val.length), CoinBits m cs.val[i] (B i) (bits i) ∧ cs.val[i].pairs.val = [] ∧
      segsOf cs.val[i].comparisons = [])
    (t : m.PreTake false (320 * cs.val.length)) (fit : m.Fits (1280 * cs.val.length)) (hc : m.Spare (320 * cs.val.length)) :
    batch.Circuit.new_loop3 ⟨0#usize, alloc.vec.Vec.len cs⟩ c cs ⦃ z => ∃ m', ∃ p : ℕ → Ys → ℕ → Fp, Went pts c m z.1 m' (1280 * cs.val.length) ∧
      m.Takes m' (320 * cs.val.length) ∧ z.2.val.length = cs.val.length ∧
      (∀ i (hi : i < z.2.val.length), CoinBits m' z.2.val[i] (B i) (bits i) ∧ segsOf z.2.val[i].comparisons = [] ∧
        ∃ Q, CoinPairs m' z.2.val[i] Q (p i)) ∧
      ∀ ys, Steps pts ys m m' ((List.range cs.val.length).map fun i => MoulinMajority.paired 320 fun j => bits i (pastNoise j))
        ((List.range cs.val.length).map fun i => .done (p i ys)) ⦄ := by
  unfold batch.Circuit.new_loop3
  refine Fips.range_loop _ cs.val.length (fun k (z : program.Program × alloc.vec.Vec circuit.Coin) => ∃ m', ∃ p : ℕ → Ys → ℕ → Fp,
      Went pts c m z.1 m' (1280 * k) ∧ m.Takes m' (320 * k) ∧ z.2.val.length = cs.val.length ∧ (∀ i, k ≤ i → z.2.val[i]? = cs.val[i]?) ∧
      (∀ i (hi : i < z.2.val.length), i < k → CoinBits m' z.2.val[i] (B i) (bits i) ∧ segsOf z.2.val[i].comparisons = [] ∧
        ∃ Q, CoinPairs m' z.2.val[i] Q (p i)) ∧
      ∀ ys, Steps pts ys m m' ((List.range k).map fun i => MoulinMajority.paired 320 fun j => bits i (pastNoise j))
        ((List.range k).map fun i => .done (p i ys))) _ _ _
    (by simp) (by simp) ⟨m, fun _ _ _ => 0, ⟨h, .refl c, .refl m _, f⟩, takes_refl m, rfl, fun _ _ => rfl,
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun ys => ((Quiet.refl m).boards f (.refl m 0)).steps_nil⟩ ?_ ?_
  · rintro k it it' ⟨c1, cs1⟩ hk e ⟨m1, p1, w1, tk1, l1, same1, done1, bd1⟩
    simp only at w1 l1 same1 done1 bd1
    unfold batch.Circuit.new_loop3.body
    simp only [e, bind_tc_ok]
    have hk1 : k.val < cs1.val.length := by omega
    step as ⟨x, back, ex, eback⟩
    have e0 : cs1.val[k.val]? = cs.val[k.val]? := same1 k.val le_rfl
    have hx : x = cs.val[k.val]'(by omega) := by
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem (by omega)] at e0
      simp only [Option.some.injEq] at e0; rw [← e0]; simpa using ex
    obtain ⟨hbits, hnil, hseg⟩ := hb k.val (by omega)
    have g1 := w1.grows
    have hx1 : CoinBits m1 x (B k.val) (bits k.val) := hx ▸ hbits.grows g1
    have t1 : m1.PreTake false 320 := by
      unfold PreTake at t ⊢; rw [tk1.1, g1.same.2.2.1]; nlinarith
    step with coin_pairs_spec w1.is w1.fine hx1 (hx ▸ hnil) t1
      (Fits.after (fit.mono (show 1280 * k.val + 1280 ≤ 1280 * cs.val.length by nlinarith)) g1)
      (Spare.after (hc.mono (show 320 * k.val + 320 ≤ 320 * cs.val.length by nlinarith)) tk1)
      as ⟨x', c2, m2, p2, w2, tk2, ex', hp', hs'⟩
    refine ⟨_, rfl, m2, fun i => if i = k.val then p2 else p1 i, (w1.trans w2).mono (by ring_nf; omega),
      (by have := takes_trans tk1 tk2; rwa [show 320 * (k.val + 1) = 320 * k.val + 320 by ring]), ?_, ?_, ?_, ?_⟩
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
        have h2 := hx1.grows w2.grows
        refine ⟨?_, by rw [ex']; exact hx ▸ hseg, _, by rw [if_pos rfl]; exact hp'⟩
        rw [ex']; exact ⟨h2.numbers, h2.noise, h2.candidates, h2.has, h2.ready⟩
      · rename_i hik'
        simp only [if_neg (Ne.symm hik')]
        obtain ⟨a1, a3, Q, a2⟩ := done1 i (by simpa using hi') (by omega)
        exact ⟨a1.grows w2.grows, a3, Q, a2.grows w2.grows⟩
    · intro ys
      rw [List.range_succ, List.map_append, List.map_append, List.map_congr_left (l := List.range k.val)
        (f := fun i => (Program.done ((if i = k.val then p2 else p1 i) ys) : MoulinMajority.Program Fp _))
        (g := fun i => Program.done (p1 i ys)) fun b hb => by rw [if_neg (List.mem_range.1 hb).ne]]
      simp only [List.map_cons, List.map_nil, if_true]
      exact (bd1 ys).append (hs' ys)
  · rintro it ⟨c1, cs1⟩ e ⟨m1, p1, w1, tk1, l1, same1, done1, bd1⟩
    simp only at w1 l1 same1 done1 bd1
    unfold batch.Circuit.new_loop3.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, p1, w1, tk1, l1, fun i hi => done1 i hi (by rw [← l1]; exact hi), bd1⟩

end Refine.MoulinMajorityFull.Batch
