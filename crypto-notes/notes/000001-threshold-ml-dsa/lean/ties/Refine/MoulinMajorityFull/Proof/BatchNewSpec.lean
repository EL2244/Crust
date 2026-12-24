import Refine.MoulinMajorityFull.Proof.BatchCircuit
import Refine.MoulinMajorityFull.Proof.BatchPairs
import Refine.MoulinMajorityFull.Proof.BatchRunGameFour
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem new_spec (h : Is c m) (f : m.Fine pts) (r : m.Rooted) (K : Usize) (hK : K.val % 4 = 0) (hK0 : 0 < K.val)
    (hs : 62716 * K.val ≤ m.signs) (t : m.PreTake false (11264 * (K.val / 4) + 320 * K.val))
    (fit : m.Fits (newRoom K.val)) (hc : m.Spare (11264 * (K.val / 4) + 320 * K.val)) :
    batch.Circuit.new c K ⦃ z => ∃ m' made p, Went pts c m z.2 m' (newRoom K.val) ∧
      CircuitAt m' z.1 K.val (m.sign pts) made p ∧ ∀ ys (row : Row) (kept : ℕ → Fp) (live : ℕ → ℕ),
        Steps pts ys m m' [batchingC row kept (m.sign pts) K.val live]
          [stage5 row kept (m.sign pts) K.val live (made · ys) (p · ys)] ⦄ := by
  unfold batch.Circuit.new
  have hs2 := r.2.2.2
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hq : i1.val = K.val / 4 := by rw [hi1, hi]
  refine spec_bind (blocks_spec h f r i1 (by rw [hq]; omega) (fit.mono (by unfold newRoom; rw [hq]; omega))) fun z1 hz1 => ?_
  obtain ⟨c1, bl⟩ := z1
  obtain ⟨m1, a1, l1, b1⟩ := hz1
  dsimp only at a1 l1 b1 ⊢
  have g1 := a1.adds.grows
  have sg1 : SignsAre pts m1 (m.sign pts) := SignsAre.adds (fun _ _ => rfl) f r a1.adds
  step as ⟨i3, hi3⟩
  step as ⟨first, hfirst⟩
  have hf : first.val = 61952 * K.val := by
    rw [hfirst, hi3]; simp only [alloc.vec.Vec.len_val, l1, hq]; omega
  refine spec_bind (coins_spec a1.is a1.adds.fine (r.grows g1) K first (by rw [hf, g1.same.2.1]; omega)
    (Fits.after (fit.mono (show 45056 * i1.val + 764 * K.val ≤ newRoom K.val by unfold newRoom; rw [hq]; omega)) g1)) fun z2 hz2 => ?_
  obtain ⟨c2, cs⟩ := z2
  obtain ⟨m2, a2, l2, b2⟩ := hz2
  dsimp only at a2 l2 b2 ⊢
  have g2 := a2.adds.grows
  have sg2 : SignsAre pts m2 (m.sign pts) := sg1.adds a1.adds.fine (r.grows g1) a2.adds
  simp only [alloc.vec.Vec.len]
  have q12 := a1.adds.quiet.trans a2.adds.quiet
  have g12 := g1.trans g2
  have hL : bl.val.length = K.val / 4 := by rw [l1, hq]
  refine spec_bind (lblc_spec a2.is a2.adds.fine bl (fun b => after (247808 * b) (m.sign pts)) (fun b hb => (b1 b hb).grows g2)
    (by unfold PreTake at t ⊢; rw [q12.2, g12.same.2.2.1, hL]; omega)
    (Fits.after (fit.mono (show 45056 * i1.val + 764 * K.val + 22528 * bl.val.length ≤ newRoom K.val by
      unfold newRoom; rw [hq, hL]; omega)) g12)
    ((hc.mono (by rw [hL]; omega)).quiet q12)) fun z3 hz3 => ?_
  obtain ⟨c3, bl3⟩ := z3
  obtain ⟨m3, made, w3, tk3, l3, bk3, bd3⟩ := hz3
  dsimp only at w3 tk3 l3 bk3 bd3 ⊢
  have g3 := w3.grows
  have hB : ∀ i (hi : i < cs.val.length), ∃ B, CoinBits m3 cs.val[i] B (fun j => bit (m.sign pts (61952 * K.val + 764 * i + j))) ∧
      cs.val[i].pairs.val = [] ∧ segsOf cs.val[i].comparisons = [] := by
    intro i hi
    obtain ⟨hp, hs, B, hb⟩ := b2 i hi
    refine ⟨B, coinBits_congr (hb.grows g3) fun j hj => ?_, hp, hs⟩
    rw [sg1 _ (by rw [g1.same.2.1, hf]; rw [l2] at hi; omega), hf]
  choose B hB using hB
  have hK4 : cs.val.length = K.val := l2
  refine spec_bind (pairs_loop_spec w3.is w3.fine cs (fun i => if hi : i < cs.val.length then B i hi else 0)
    (fun i j => bit (m.sign pts (61952 * K.val + 764 * i + j))) (fun i hi => by simp only [dif_pos hi]; exact hB i hi)
    (by unfold PreTake at t ⊢; rw [tk3.1, q12.2, g3.same.2.2.1, g12.same.2.2.1, hL, hK4]; omega)
    (Fits.after (fit.mono (show 45056 * i1.val + 764 * K.val + 22528 * bl.val.length + 1280 * cs.val.length ≤ newRoom K.val by
      unfold newRoom; rw [hq, hL, hK4]; omega)) (g12.trans g3))
    (Spare.after (n := 11264 * bl.val.length) ((hc.quiet q12).mono (by rw [hL, hK4])) tk3)) fun z4 hz4 => ?_
  obtain ⟨c4, cs4⟩ := z4
  obtain ⟨m4, p, w4, tk4, l4, ck4, bd4⟩ := hz4
  dsimp only at w4 tk4 l4 ck4 bd4 ⊢
  have hK40 : 0 < K.val / 4 := by omega
  refine (spec_ok _).2 ⟨m4, made, p, ((((a1.went.trans a2.went).trans w3).trans w4).mono ?_), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold newRoom; rw [hq, hL, hK4]; omega
  · rw [l3, hL]
  · intro b hb
    obtain ⟨x1, x2, x3⟩ := bk3 b hb
    exact ⟨x1.grows w4.grows, x2, x3.grows w4.grows⟩
  · rw [l4, hK4]
  · intro i hi
    obtain ⟨x1, x3, Q, x2⟩ := ck4 i hi
    exact ⟨_, Q, x1, x2, x3⟩
  · intro ys row kept live
    have b0 := (a1.adds.trans a2.adds).boards f ys
    have b3 := bd3 ys fun b g => liveAt kept live (11264 * b + g)
    have b4 := bd4 ys
    rw [hL] at b3
    rw [hK4] at b4
    exact steps4 hK40 (b3.before b0) b4

end Refine.MoulinMajorityFull.Batch
