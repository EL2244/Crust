import Refine.MoulinMajorityFull.Proof.CircuitBlock
import Rust.MoulinMajorityFull.Funs.Key
open Moulin MoulinMajority moulin_majority_full.program
open moulin_majority_full.key
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem round4_loop_spec {β : Type} (g : ℕ → (ℕ → Fp) → MoulinMajority.Program Fp β) (h : Is c m) (f : m.Fine pts) (cands : alloc.vec.Vec program.Wires) (hcl : cands.val.length = 6)
    {B : ℕ} (hcw : ∀ i < 6, wv cands.val[i]! = Wv.run (B + 44 * i) 44) {b : Ys → ℕ → Fp}
    (hb : ∀ i < 6, Holds m cands.val[i]! 44 (fun ys => after (44 * i) (b ys)))
    (t : m.PreTake false 132) (fit : m.Fits 264) (hc : m.count + 132 < 2 ^ 31) (hpr : m.products + 132 < 2 ^ 32) :
    round4_loop ⟨0#usize, key.CANDIDATES⟩ c cands (alloc.vec.Vec.with_capacity program.Wires key.CANDIDATES) ⦃ c' ps =>
      ∃ m', ∃ pv : ℕ → Ys → ℕ → Fp, m'.kept = m.kept ∧ Went pts c m c' m' 264 ∧ m'.taken false = m.taken false + 132 ∧
        m'.taken true = m.taken true ∧ m'.count = m.count + 132 ∧ m'.products = m.products + 132 ∧ ps.val.length = 6 ∧
        (∀ i < 6, m'.Has (wv ps.val[i]!) 22 (pv i) ∧ (wv ps.val[i]!).listed = 0) ∧
        ∀ ys, Steps pts ys m m' ((List.range 6).map fun i => MoulinMajority.paired 22 (after (44 * i) (b ys)) >>= g i)
          ((List.range 6).map fun i => g i (pv i ys)) ⦄ := by
  unfold round4_loop
  have h6 : key.CANDIDATES.val = 6 := by simp [key.CANDIDATES]
  refine span_loop _ (fun k (s : program.Program × alloc.vec.Vec program.Wires) => ∃ m', ∃ pv : ℕ → Ys → ℕ → Fp,
      m'.kept = m.kept ∧ Went pts c m s.1 m' (44 * k) ∧ m'.taken false = m.taken false + 22 * k ∧ m'.taken true = m.taken true ∧
      m'.count = m.count + 22 * k ∧ m'.products = m.products + 22 * k ∧ s.2.val.length = k ∧
      (∀ i < k, m'.Has (wv s.2.val[i]!) 22 (pv i) ∧ (wv s.2.val[i]!).listed = 0) ∧
      ∀ ys, Steps pts ys m m' ((List.range k).map fun i => MoulinMajority.paired 22 (after (44 * i) (b ys)) >>= g i)
        ((List.range k).map fun i => g i (pv i ys))) _ _ _ _ (by simp)
    ⟨m, fun _ _ _ => 0, rfl, (Added.refl h f 0).went, by simp, rfl, by simp, by simp, by simp [alloc.vec.Vec.with_capacity], by simp,
      fun ys => by simpa using ((Quiet.refl m).boards (ys := ys) f (Grows.refl m 0)).steps_nil⟩ ?_ ?_
  · rintro i it it' ⟨c', ps⟩ _ hi e ⟨m', pv, kp, wt, ht, ht', hct, hpr', hpl, hp, hst⟩
    have hi6 : i.val < 6 := by rw [h6] at hi; exact hi
    unfold round4_loop.body
    simp only [e, bind_tc_ok]
    have hci : i.val < cands.val.length := by rw [hcl]; exact hi6
    step as ⟨w, hw⟩
    have hwi : w = cands.val[i.val]! := by simp [hw, getElem!_pos cands.val i.val hci]
    have hww : wv w = Wv.run (B + 44 * i.val) (2 * 22) := by rw [hwi]; exact hcw i.val hi6
    have hbw : Holds m' w (2 * 22) fun ys => after (44 * i.val) (b ys) := by rw [hwi]; exact (hb i.val hi6).grows wt.grows
    have sd : m'.dealt = m.dealt := wt.grows.same.2.2.1
    have tk' : m'.PreTake false 22 := by unfold PreTake at t ⊢; rw [ht, sd]; omega
    have fit' : m'.Fits (2 * 22) := Fits.after (n := 44 * i.val) ((fit.mono (by omega : 44 * i.val + 2 * 22 ≤ 264))) wt.grows
    step with pairs_kept wt.is wt.fine hww hbw (by norm_num) tk' fit' ⟨by rw [hct]; omega, by rw [hpr']; omega⟩ as ⟨w1, c'', m'', p, kp', wt', tks, hw1, hp1, hsp⟩
    step as ⟨ps', hps'⟩
    obtain ⟨tk1, tk2, tk3, tk4⟩ := tks
    have len' : ps'.val.length = i.val + 1 := by rw [hps']; simp [hpl]
    refine ⟨_, rfl, m'', fun j => if j = i.val then p else pv j, kp'.trans kp, (wt.trans wt').mono (by omega), by rw [tk1, ht]; ring,
      by rw [tk2, ht'], by rw [tk3, hct]; ring, by rw [tk4, hpr']; ring, len', fun j hj => ?_, fun ys => ?_⟩
    · by_cases q : j = i.val
      · subst q
        have : ps'.val[i.val]! = w1 := by rw [hps']; simp [hpl]
        simp only [this]
        exact ⟨hp1, by rw [hw1]; rfl⟩
      · have hj' : j < ps.val.length := by rw [hpl]; omega
        have : ps'.val[j]! = ps.val[j]! := by
          rw [hps', getElem!_pos (ps.val ++ [w1]) j (by simp; omega), getElem!_pos ps.val j hj']
          simp [List.getElem_append_left hj']
        simp only [if_neg q, this]
        exact ⟨(hp j (by omega)).1.grows wt'.grows, (hp j (by omega)).2⟩
    · have e1 : (List.range i.val).map (fun j => g j ((if j = i.val then p else pv j) ys)) =
          (List.range i.val).map fun j => g j (pv j ys) :=
        List.map_congr_left fun j hj => by rw [if_neg (by simp at hj; omega)]
      have fl : (MoulinMajority.paired 22 (after (44 * i.val) (b ys))).Flies := trivial
      rw [List.range_succ, List.map_append, List.map_append, e1]
      have := (hst ys).append ((hsp ys).bind fl (g i.val))
      rw [show (Program.done (p ys) >>= g i.val) = g i.val (p ys) from rfl] at this
      simpa using this
  · rintro it it' ⟨c', ps⟩ e hs
    unfold round4_loop.body
    simp only [e, bind_tc_ok]
    rw [h6] at hs
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

end Refine.MoulinMajorityFull.Key
