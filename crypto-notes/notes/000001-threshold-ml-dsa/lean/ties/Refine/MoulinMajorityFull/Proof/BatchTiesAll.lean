import Refine.MoulinMajorityFull.Proof.BatchTies
open Moulin MoulinMajority moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

def tieProg (bits : ℕ → ℕ → Fp) (p : ℕ → Ys → ℕ → Fp) (K : ℕ → Ys → List (List (Fp × Fp))) (s : ℕ → ℕ → Ys → ℕ → Fp)
    (ys : Ys) (j : ℕ) : MoulinMajority.Program Fp (ℕ → Fp) :=
  maskedOpen true 121 [] (tieVals (bits (j / 2)) (p (j / 2) ys) (K (j / 2) ys) (s (j / 2)) (j % 2) ys)
def tieDone (pts : Bool → ℕ → Fp) (m : Prog) (ys : Ys) (j : ℕ) : MoulinMajority.Program Fp (ℕ → Fp) :=
  .done (below 121 fun t => pts true (m.taken true + 121 * j + t) + ys (m.count + 121 * j + t))

theorem ties_loop_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (v : alloc.vec.Vec circuit.Coin)
    (B : ℕ → ℕ) (bits : ℕ → ℕ → Fp) (p : ℕ → Ys → ℕ → Fp) (K : ℕ → Ys → List (List (Fp × Fp))) (s : ℕ → ℕ → Ys → ℕ → Fp)
    (hb : ∀ i (hi : i < v.val.length), CoinBits m v.val[i] (B i) (bits i) ∧ (∀ ys, m.SegsAt ys (segsOf v.val[i].comparisons) (K i ys)) ∧
      m.SegsFree (segsOf v.val[i].comparisons) ∧ (segsOf v.val[i].comparisons).map (·.length) = List.replicate 15 1 ∧
      CoinSets m v.val[i] made2 (s i) ∧ CoinSetsFree m v.val[i] made2)
    (pt : m.PreTake true (242 * v.val.length)) (hu : ∀ k < 242 * v.val.length, m.first true + m.taken true + k ∉ m.used)
    (fit : m.Fits (1300 * v.val.length)) (hc : m.Spare (242 * v.val.length)) (tied : alloc.vec.Vec (Option program.Masked))
    (ht : tied.val.length + 2 * v.val.length ≤ Usize.max) :
    batch.Circuit.run_loop5 ⟨0#usize, alloc.vec.Vec.len v⟩ v c tied ⦃ z => ∃ m', Went pts c m z.1 m' (1300 * v.val.length) ∧
      m'.taken false = m.taken false ∧ m'.taken true = m.taken true + 242 * v.val.length ∧
      m'.count = m.count + 242 * v.val.length ∧ m'.products = m.products ∧
      ∃ mks : List program.Masked, mks.length = 2 * v.val.length ∧ z.2.val = tied.val ++ mks.map some ∧
      (∀ j (hj : j < mks.length), Places mks[j].masks (m.taken true + 121 * j, m.taken true + 121 * j + 121) ∧
        Places mks[j].revealed (m.count + 121 * j, m.count + 121 * j + 121) ∧
        m'.Has (wv mks[j].values) 121 (fun ys => below 121 fun t => pts true (m.taken true + 121 * j + t) + ys (m.count + 121 * j + t))) ∧
      ∀ ys, Steps pts ys m m' ((List.range (2 * v.val.length)).map (tieProg bits p K s ys))
        ((List.range (2 * v.val.length)).map (tieDone pts m ys)) ⦄ := by
  unfold batch.Circuit.run_loop5
  refine Fips.range_loop _ v.val.length (fun k (z : program.Program × alloc.vec.Vec (Option program.Masked)) => ∃ m',
      Went pts c m z.1 m' (1300 * k) ∧ m'.taken false = m.taken false ∧ m'.taken true = m.taken true + 242 * k ∧
      m'.count = m.count + 242 * k ∧ m'.products = m.products ∧
      ∃ mks : List program.Masked, mks.length = 2 * k ∧ z.2.val = tied.val ++ mks.map some ∧
      (∀ j (hj : j < mks.length), Places mks[j].masks (m.taken true + 121 * j, m.taken true + 121 * j + 121) ∧
        Places mks[j].revealed (m.count + 121 * j, m.count + 121 * j + 121) ∧
        m'.Has (wv mks[j].values) 121 (fun ys => below 121 fun t => pts true (m.taken true + 121 * j + t) + ys (m.count + 121 * j + t))) ∧
      ∀ ys, Steps pts ys m m' ((List.range (2 * k)).map (tieProg bits p K s ys)) ((List.range (2 * k)).map (tieDone pts m ys)))
    _ _ _ (by simp) (by simp) ⟨m, ⟨h, .refl c, .refl m _, f⟩, rfl, by simp, by simp, rfl, [], rfl, by simp,
      fun _ h => absurd h (by simp), fun ys => by simpa using ((Quiet.refl m).boards f (.refl m 0) (ys := ys)).steps_nil⟩ ?_ ?_
  · rintro k it it' ⟨c1, td⟩ hk enx ⟨m1, w1, tf1, tt1, n1, p1, mks, lm, etd, hmk, st⟩
    unfold batch.Circuit.run_loop5.body
    simp only [enx, bind_tc_ok]
    have g1 := w1.grows
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb k.val hk
    have htd : td.val.length + 2 ≤ Usize.max := by
      have := congrArg List.length etd; simp [lm] at this; omega
    refine spec_bind (ties_coin_spec w1.is w1.fine v k hk (B k.val) (bits k.val) (p k.val) (K k.val) (s k.val) (b1.grows g1)
      (fun ys => (b2 ys).grows g1) (b3.grows g1) b4 (fun j hj => (b5 j hj).grows g1) (fun j hj => (b6 j hj).grows (b5 j hj) g1)
      ?_ ?_ ?_ ?_ td htd) fun z hz => ?_
    · unfold PreTake at pt ⊢; rw [tt1, g1.same.2.2.1]; nlinarith
    · intro j hj hm
      rw [g1.first, tt1] at hm
      rcases g1.used _ hm with a | ⟨b', j', j1, j2, ej⟩
      · exact hu (242 * k.val + j) (by nlinarith) (by rwa [show m.first true + (m.taken true + 242 * k.val) + j =
          m.first true + m.taken true + (242 * k.val + j) by ring] at a)
      · cases b'
        · rw [tf1] at j2; omega
        · have : m.first true + (m.taken true + 242 * k.val) + j = m.first true + j' := ej
          rw [tt1] at j2; omega
    · exact Fits.after (fit.mono (show 1300 * k.val + 1300 ≤ 1300 * v.val.length by nlinarith)) g1
    · exact ⟨by rw [n1]; have := hc.1; nlinarith, by rw [p1]; have := hc.2; nlinarith⟩
    obtain ⟨c2, td2⟩ := z
    obtain ⟨m2, w2, tf2, tt2, n2, p2, mks2, lm2, etd2, hmk2, st2⟩ := hz
    refine (spec_ok _).2 ⟨_, rfl, m2, (w1.trans w2).mono (by ring_nf; omega), by rw [tf2, tf1], by rw [tt2, tt1]; ring,
      by rw [n2, n1]; ring, by rw [p2, p1], mks ++ mks2, by simp [lm, lm2]; ring, by simp [etd2, etd], fun j hj => ?_, fun ys => ?_⟩
    · rw [List.getElem_append]
      split
      · obtain ⟨a1, a2, a3⟩ := hmk j (by assumption)
        exact ⟨a1, a2, a3.grows w2.grows⟩
      · rename_i hj'
        have hj2 : j - mks.length < mks2.length := by simp at hj; omega
        obtain ⟨a1, a2, a3⟩ := hmk2 (j - mks.length) hj2
        rw [tt1] at a1; rw [n1] at a2; rw [tt1, n1] at a3
        have e3 : m.taken true + 242 * k.val + 121 * (j - mks.length) = m.taken true + 121 * j := by omega
        have e4 : m.count + 242 * k.val + 121 * (j - mks.length) = m.count + 121 * j := by omega
        rw [e3] at a1 a3; rw [e4] at a2 a3
        exact ⟨a1, a2, a3⟩
    · have s2 := st2 ys
      rw [tt1, n1] at s2
      rw [show 2 * (k.val + 1) = 2 * k.val + 1 + 1 by ring, List.range_succ, List.range_succ, List.map_append, List.map_append,
        List.map_append, List.map_append]
      have e0 : (2 * k.val) / 2 = k.val := by omega
      have e1 : (2 * k.val + 1) / 2 = k.val := by omega
      have e2 : (2 * k.val) % 2 = 0 := by omega
      have e4 : (2 * k.val + 1) % 2 = 1 := by omega
      simp only [tieProg, tieDone, e0, e1, e2, e4, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      have := (st ys).append s2
      rw [show 121 * (2 * k.val) = 242 * k.val by ring, show 121 * (2 * k.val + 1) = 242 * k.val + 121 by ring]
      simpa [tieProg, tieDone, add_assoc] using this
  · rintro it ⟨c1, td⟩ enx h'
    unfold batch.Circuit.run_loop5.body
    simp only [enx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h'⟩

end Refine.MoulinMajorityFull.Batch
