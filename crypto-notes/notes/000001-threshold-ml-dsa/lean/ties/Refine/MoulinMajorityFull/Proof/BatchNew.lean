import Refine.MoulinMajorityFull.Proof.CircuitBlock
import Refine.MoulinMajorityFull.Proof.CircuitCoin
import Refine.MoulinMajorityFull.Proof.ClassDist
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.SteerLoops
import Rust.MoulinMajorityFull.Funs.Batch
open Moulin moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

@[step] theorem signs_spec : batch.BLOCK_SIGNS ⦃ r => r.val = 247808 ⦄ := by
  unfold batch.BLOCK_SIGNS batch.BLOCK_RUNS
  step*

theorem runs_spec (c : program.Program) (b : Usize) (hb : 247808 * b.val + 247808 < 2 ^ 32) (runs : Array program.Wires 22#usize) :
    batch.Circuit.new_loop0_loop0 ⟨0#usize, batch.BLOCK_RUNS⟩ b runs ⦃ r =>
      ∀ j < 22, wv r.val[j]! = Wv.run (247808 * b.val + 11264 * j) 11264 ⦄ := by
  unfold batch.Circuit.new_loop0_loop0
  refine Fips.range_loop _ 22 (fun i (a : Array program.Wires 22#usize) =>
      ∀ j < i, wv a.val[j]! = Wv.run (247808 * b.val + 11264 * j) 11264) _ _ _
    (by unfold batch.BLOCK_RUNS; rfl) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
  · intro j it it' a hj e ha
    simp only [batch.Circuit.new_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨at', hat⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    simp only [hi, hi2, hi4] at *
    step with Wires.dealt_spec c ⟨at', i5⟩ (by simp; omega) (by simp; omega) as ⟨w, hw⟩
    refine spec_bind (Array.update_spec a j w (by simpa using hj)) fun a' ea => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    rw [ea, Array.set_val_eq, Steer.set_get _ _ _ _ (by simpa using hj)]
    split
    · subst k; rw [← hw.1]; simp [Wv.run]; omega
    · exact ha k (by omega)
  · intro it a e ha
    simp only [batch.Circuit.new_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨a, rfl, ha⟩

theorem blockAt_congr {m : Prog} {b : circuit.Block} {e e' : ℕ → Fp} (h : BlockAt m b e)
    (he : ∀ n < 247808, e n = e' n) : BlockAt m b e' := by
  have hh : ∀ (w : Fin 14 → ℤ) g, g < 11264 → blockHalf e w g = blockHalf e' w g := fun w g hg => by
    unfold blockHalf; congr 1; refine Finset.sum_congr rfl fun i _ => by rw [he _ (by omega)]
  refine ⟨holds_congr h.sg fun _ i hi => ?_, holds_congr h.la fun _ g hg => hh _ g hg,
    holds_congr h.lb fun _ g hg => hh _ g hg, holds_congr h.lc fun _ g hg => ?_⟩
  · simp only [after]; rw [he _ (by omega)]
  · unfold blockCount; refine Finset.sum_congr rfl fun i hi => ?_
    rw [he _ (by simp at hi; omega)]

theorem blocks_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (r : m.Rooted) (n : Usize)
    (hs : 247808 * n.val ≤ m.signs) (fit : m.Fits (45056 * n.val)) :
    batch.Circuit.new_loop0 ⟨0#usize, n⟩ c (alloc.vec.Vec.new circuit.Block) ⦃ z => ∃ m', Added pts c m z.1 m' (45056 * n.val) ∧
      z.2.val.length = n.val ∧ ∀ b (hb : b < z.2.val.length), BlockAt m' z.2.val[b] (after (247808 * b) (m.sign pts)) ⦄ := by
  unfold batch.Circuit.new_loop0
  refine Fips.range_loop _ n.val (fun k (z : program.Program × alloc.vec.Vec circuit.Block) => ∃ m', Added pts c m z.1 m' (45056 * k) ∧
      z.2.val.length = k ∧ ∀ b (hb : b < z.2.val.length), BlockAt m' z.2.val[b] (after (247808 * b) (m.sign pts))) _ _ _
    rfl (by simp) ⟨m, Added.refl h f _, by simp, fun b hb => absurd hb (by simp)⟩ ?_ ?_
  · rintro k it it' ⟨c1, bl⟩ hk e ⟨m1, a1, l1, b1⟩
    simp only at a1 l1 b1
    unfold batch.Circuit.new_loop0.body
    simp only [e, bind_tc_ok]
    have g1 := a1.adds.grows
    have hsg : SignsAre pts m1 (m.sign pts) := SignsAre.adds (fun _ _ => rfl) f r a1.adds
    step with Wires.dealt_spec c1 ⟨0#usize, 0#usize⟩ le_rfl (by simp) as ⟨w, hw⟩
    have := r.2.2.2
    step with runs_spec c1 k (by omega) (Array.repeat 22#usize w) as ⟨runs1, hr⟩
    have hsig : 247808 * k.val + 247808 ≤ m1.signs := by rw [g1.same.2.1]; omega
    step with block_new_spec a1.is a1.adds.fine (r.grows g1) runs1 hr hsig
      (Fits.after (fit.mono (show 45056 * k.val + 45056 ≤ 45056 * n.val by omega)) g1) as ⟨blk, c2, m2, a2, hb2, _⟩
    step as ⟨bl', hbl⟩
    refine ⟨_, rfl, m2, (a1.trans a2).mono (by ring_nf; omega), by simp [hbl, l1], fun b hb => ?_⟩
    simp only [hbl] at hb ⊢
    rw [List.getElem_append]
    split
    · exact (b1 b (by omega)).grows a2.adds.grows
    · have : b = k.val := by simp only [List.length_append, List.length_singleton] at hb; omega
      subst this
      simp only [List.getElem_singleton, l1]
      exact blockAt_congr hb2 fun n hn => by simp only [after]; exact hsg _ (by omega)
  · rintro it ⟨c1, bl⟩ e h'
    unfold batch.Circuit.new_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h'⟩

theorem coinBits_congr {m : Prog} {x : circuit.Coin} {B : ℕ} {b b' : ℕ → Fp} (h : CoinBits m x B b)
    (e : ∀ j < 764, b j = b' j) : CoinBits m x B b' :=
  { h with has := h.has.congr fun _ j hj => e j hj }

theorem coins_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (r : m.Rooted) (n first : Usize)
    (hs : first.val + 764 * n.val ≤ m.signs) (fit : m.Fits (764 * n.val)) :
    batch.Circuit.new_loop1 ⟨0#usize, n⟩ c first (alloc.vec.Vec.new circuit.Coin) ⦃ z => ∃ m', Added pts c m z.1 m' (764 * n.val) ∧
      z.2.val.length = n.val ∧ ∀ i (hi : i < z.2.val.length), z.2.val[i].pairs.val = [] ∧ segsOf z.2.val[i].comparisons = [] ∧
        ∃ B, CoinBits m' z.2.val[i] B (fun j => bit (m.sign pts (first.val + 764 * i + j))) ⦄ := by
  unfold batch.Circuit.new_loop1
  refine Fips.range_loop _ n.val (fun k (z : program.Program × alloc.vec.Vec circuit.Coin) => ∃ m', Added pts c m z.1 m' (764 * k) ∧
      z.2.val.length = k ∧ ∀ i (hi : i < z.2.val.length), z.2.val[i].pairs.val = [] ∧ segsOf z.2.val[i].comparisons = [] ∧
        ∃ B, CoinBits m' z.2.val[i] B (fun j => bit (m.sign pts (first.val + 764 * i + j)))) _ _ _
    rfl (by simp) ⟨m, Added.refl h f _, by simp, fun b hb => absurd hb (by simp)⟩ ?_ ?_
  · rintro k it it' ⟨c1, cs⟩ hk e ⟨m1, a1, l1, b1⟩
    simp only at a1 l1 b1
    unfold batch.Circuit.new_loop1.body
    simp only [e, bind_tc_ok]
    have g1 := a1.adds.grows
    have hsg : SignsAre pts m1 (m.sign pts) := SignsAre.adds (fun _ _ => rfl) f r a1.adds
    have := r.2.2.2
    unfold batch.COIN_SIGNS
    step as ⟨i1, hi1⟩
    step as ⟨at', hat⟩
    step as ⟨i2, hi2⟩
    step with Wires.dealt_spec c1 ⟨at', i2⟩ (by simp; omega) (by simp; omega) as ⟨w, hw⟩
    have ha : at'.val + 764 ≤ m1.signs := by rw [g1.same.2.1]; omega
    step with coin_new_spec a1.is a1.adds.fine (r.grows g1) (a := at'.val) (by rw [← hw.1]; simp [Wv.run]; omega) ha
      (Fits.after (fit.mono (show 764 * k.val + 764 ≤ 764 * n.val by omega)) g1) as ⟨x, c2, m2, a2, hb2, hp2, hs2, _⟩
    step as ⟨cs', hcs⟩
    refine ⟨_, rfl, m2, (a1.trans a2).mono (by ring_nf; omega), by simp [hcs, l1], fun i hi => ?_⟩
    simp only [hcs] at hi ⊢
    rw [List.getElem_append]
    split
    · obtain ⟨p, q, B, hB⟩ := b1 i (by omega)
      exact ⟨p, q, B, hB.grows a2.adds.grows⟩
    · have : i = k.val := by simp only [List.length_append, List.length_singleton] at hi; omega
      subst this
      simp only [List.getElem_singleton]
      refine ⟨hp2, hs2, _, coinBits_congr hb2 fun j hj => ?_⟩
      rw [hsg _ (by omega)]; congr 2; omega
  · rintro it ⟨c1, cs⟩ e h'
    unfold batch.Circuit.new_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h'⟩

theorem takes_trans {m m' m'' : Prog} {n k : ℕ} (h : m.Takes m' n) (h' : m'.Takes m'' k) : m.Takes m'' (n + k) := by
  obtain ⟨a1, a2, a3, a4⟩ := h; obtain ⟨b1, b2, b3, b4⟩ := h'
  exact ⟨by omega, by omega, by omega, by omega⟩
theorem takes_refl (m : Prog) : m.Takes m 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem lblc_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (bl : alloc.vec.Vec circuit.Block)
    (E : ℕ → ℕ → Fp) (hb : ∀ b (hb : b < bl.val.length), BlockAt m bl.val[b] (E b))
    (t : m.PreTake false (11264 * bl.val.length)) (fit : m.Fits (22528 * bl.val.length))
    (hc : m.Spare (11264 * bl.val.length)) :
    batch.Circuit.new_loop2 ⟨0#usize, alloc.vec.Vec.len bl⟩ c bl ⦃ z => ∃ m', ∃ made : ℕ → Ys → ℕ → Fp, Went pts c m z.1 m' (22528 * bl.val.length) ∧
      m.Takes m' (11264 * bl.val.length) ∧ z.2.val.length = bl.val.length ∧
      (∀ b (hb : b < z.2.val.length), BlockAt m' z.2.val[b] (E b) ∧ (wv z.2.val[b].product).listed = 0 ∧
        m'.Has (wv z.2.val[b].product) 11264 (made b)) ∧
      ∀ ys (cx : ℕ → ℕ → Fp), Steps pts ys m m' ((List.range bl.val.length).map fun b => nonceBlock (E b) (cx b))
        ((List.range bl.val.length).map fun b => blockEnd (E b) (made b ys) (cx b)) ⦄ := by
  unfold batch.Circuit.new_loop2
  refine Fips.range_loop _ bl.val.length (fun k (z : program.Program × alloc.vec.Vec circuit.Block) => ∃ m', ∃ made : ℕ → Ys → ℕ → Fp, Went pts c m z.1 m' (22528 * k) ∧
      m.Takes m' (11264 * k) ∧ z.2.val.length = bl.val.length ∧ (∀ b, k ≤ b → z.2.val[b]? = bl.val[b]?) ∧
      (∀ b (hb : b < z.2.val.length), b < k → BlockAt m' z.2.val[b] (E b) ∧ (wv z.2.val[b].product).listed = 0 ∧
        m'.Has (wv z.2.val[b].product) 11264 (made b)) ∧
      ∀ ys (cx : ℕ → ℕ → Fp), Steps pts ys m m' ((List.range k).map fun b => nonceBlock (E b) (cx b))
        ((List.range k).map fun b => blockEnd (E b) (made b ys) (cx b))) _ _ _
    (by simp) (by simp) ⟨m, fun _ _ _ => 0, ⟨h, .refl c, .refl m _, f⟩, takes_refl m, rfl, fun _ _ => rfl,
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun ys cx => ((Quiet.refl m).boards f (.refl m 0)).steps_nil⟩ ?_ ?_
  · rintro k it it' ⟨c1, bl1⟩ hk e ⟨m1, made1, w1, tk1, l1, same1, done1, bd1⟩
    simp only at w1 l1 same1 done1 bd1
    unfold batch.Circuit.new_loop2.body
    simp only [e, bind_tc_ok]
    have hk1 : k.val < bl1.val.length := by omega
    step as ⟨blk, back, eb, eback⟩
    have e0 : bl1.val[k.val]? = bl.val[k.val]? := same1 k.val le_rfl
    have hblk : blk = bl.val[k.val]'(by omega) := by
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem (by omega)] at e0
      simp only [Option.some.injEq] at e0; rw [← e0]; simpa using eb
    have hat : BlockAt m1 blk (E k.val) := hblk ▸ (hb k.val (by omega)).grows w1.grows
    have g1 := w1.grows
    have t1 : m1.PreTake false 11264 := by
      unfold PreTake at t ⊢; rw [tk1.1, g1.same.2.2.1]; nlinarith
    step with lb_lc_spec w1.is w1.fine hat t1 (Fits.after (fit.mono (show 22528 * k.val + 22528 ≤ 22528 * bl.val.length by nlinarith)) g1)
      (Spare.after (hc.mono (show 11264 * k.val + 11264 ≤ 11264 * bl.val.length by nlinarith)) tk1)
      as ⟨b', c2, m2, made2, w2, tk2, eb', hw', hh', hs'⟩
    refine ⟨_, rfl, m2, fun b => if b = k.val then made2 else made1 b, (w1.trans w2).mono (by ring_nf; omega),
      (by have := takes_trans tk1 tk2; rwa [show 11264 * (k.val + 1) = 11264 * k.val + 11264 by ring]), ?_, ?_, ?_, ?_⟩
    · simp [eback, l1]
    · intro b hb'
      simp only [eback, alloc.vec.Vec.set_val_eq]
      rw [List.getElem?_set_ne (by omega)]
      exact same1 b (by omega)
    · intro b hb' hbk
      simp only [eback, alloc.vec.Vec.set_val_eq] at hb' ⊢
      rw [List.getElem_set]
      split
      · rename_i hbk'
        subst hbk'
        refine ⟨?_, by rw [hw']; rfl, by rw [if_pos rfl]; exact hh'⟩
        rw [eb']; have h2 := hat.grows w2.grows; exact ⟨h2.sg, h2.la, h2.lb, h2.lc⟩
      · rename_i hbk'
        simp only [if_neg (Ne.symm hbk')]
        obtain ⟨a1, a2, a3⟩ := done1 b (by simpa using hb') (by omega)
        exact ⟨a1.grows w2.grows, a2, a3.grows w2.grows⟩
    · intro ys cx
      rw [List.range_succ, List.map_append, List.map_append, List.map_congr_left (l := List.range k.val)
        (f := fun b => blockEnd (E b) ((if b = k.val then made2 else made1 b) ys) (cx b))
        (g := fun b => blockEnd (E b) (made1 b ys) (cx b)) fun b hb => by rw [if_neg (List.mem_range.1 hb).ne]]
      simp only [List.map_cons, List.map_nil, if_true]
      exact (bd1 ys cx).append (hs' ys (cx k.val))
  · rintro it ⟨c1, bl1⟩ e ⟨m1, made1, w1, tk1, l1, same1, done1, bd1⟩
    simp only at w1 l1 same1 done1 bd1
    unfold batch.Circuit.new_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, made1, w1, tk1, l1, fun b hb => done1 b hb (by rw [← l1]; exact hb), bd1⟩

end Refine.MoulinMajorityFull.Batch
