import MoulinMajority.Proof.Simulation.FrontOuts
import MoulinMajority.Witness.Packed.Coin
import MoulinMajority.Witness.Packed.Sound
import MoulinMajority.Witness.Packed.WavePlan
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair} {y₀ y z' : Play five}
  {x : Move five}

abbrev oG (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) : Party five → PartyState five :=
  oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)
abbrev γG (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) : ℕ → Broadcast five :=
  γOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)

theorem points18K (hk : KeyFive g five z key) (ha : AtLock g key z T δ y₀ y z' x) {j : Party five}
    (hj : j ∈ hon (tk key)) (b : Bool) :
    points (tk key) j (ownT T (runK (tk key) T δ (vK key z.1.runs.length T δ) 18 j)) b = pointsOf (tk key) (oG z key T δ) b j := by
  have ht : Ok (tk key) := tp_pack hk.2.1
  have hjC : j ∉ five.corrupt := (mem_sdiff.1 hj).2
  have h17 : (runK (tk key) T δ (vK key z.1.runs.length T δ) 17 j).own.1.received = (oG z key T δ j).received :=
    runK_handed ht (by omega) (ha.goes.mono (by omega)) j
  have h18 : (runK (tk key) T δ (vK key z.1.runs.length T δ) (17 + 1) j).own.1.received =
      (runK (tk key) T δ (vK key z.1.runs.length T δ) 17 j).own.1.received := by
    rw [runK_own_succ]
    simp only [heard, runK_dg, DK, List.length_reverse, LK_length]
    funext b' i' x'
    exact hands_keep ht.packed (by
      have e : place (tk key) b' (17 + 1) = place (tk key) b' 11 := place_high (by omega)
      rw [e]; omega) _ _ i'
  funext n
  apply points_congr
  · rw [ownT_keys hjC]; exact (build_keys _ _ _ _ 17 j).symm
  · show (runK (tk key) T δ _ (17 + 1) j).own.1.received b j n = _
    rw [h18, h17]

theorem loadOwn_out (hk : KeyFive g five z key) (j : Party five) {nm : Output} (hk' : nm ≠ .key) (hp : nm ≠ .pad) :
    loadOwn z key T δ j nm = (κK key z.1.runs.length T δ).out j
      (ownT T (runK (tk key) T δ (vK key z.1.runs.length T δ) 18 j)) nm := by
  have hpass : ∀ p ∈ z.1.committed, p.1.1 = .keygen 0 := hk.2.2.2.2.2.2.2.2.2
  have hnone : z.1.committed.lookup (ridK (tk key) (vK key z.1.runs.length T δ)) = none :=
    lookup_none' _ _ fun p hp' he => by have := hpass p hp'; rw [he] at this; simp [ridK, tk, tp] at this
  have hl : (passedAfter (loadP z key T δ) (ridK (tk key) (vK key z.1.runs.length T δ))).lookup
      (ridK (tk key) (vK key z.1.runs.length T δ)) = some 0 := by
    simp only [loadP, passedAfter_idem]
    unfold passedAfter; rw [hnone]; simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    exact lookup_snoc _ _ _ hnone
  simp only [loadOwn, loadE, entryAtK]
  rw [update_of_ne hk', hl]
  simp [hp]

theorem curveT_fst (f : ℕ) (c : ℕ → Twin) (e : ℕ) : (curve f c e).1 = ∑ m ∈ range (f + 1), (e : Moulin.Fp) ^ m * (c m).1 := by
  simp [curve, Prod.fst_sum]
theorem curveT_zero (f : ℕ) (c : ℕ → Twin) : curve f c 0 = c 0 := by simp [curve, Finset.sum_range_succ']

theorem gatedK (hk : KeyFive g five z key) (ha : AtLock g key z T δ y₀ y z' x) : GatedK z key T δ := by
  have hhome : key.committee = 0 := hk.2.1
  have ht : Ok (tk key) := tp_pack hhome
  have hf : (tk key).f = 1 := by show (five.threshold key.committee - 1) / 2 = 1; simp [five]
  have hdeg : degree (tk key) true = 1 := by simp [degree, hf]
  have hb := hubK_ok (tk key) z.1.runs.length
  have hr : ∀ e ≤ 18, (DK (tk key) (vK key z.1.runs.length T δ) 18).reply e = γG z key T δ e := fun e he => DK_reply hb (by omega) he
  have hκ : κK key z.1.runs.length T δ = ended (tk key) (γG z key T δ) :=
    ended_congr (hr 3 (by omega)) (hr 7 (by omega)) (hr 11 (by omega))
  obtain ⟨htold, hc0, hcj⟩ := coin_c ht rfl ha.true ha.lucky ha.coin
  have hs : Shaped (tk key) (γG z key T δ) := shapes five (tk key) ht _ (ha.goes 3 (by omega))
  have C := curves_values ht (pointsOf (tk key) (oG z key T δ))
  choose cN hcN using fun n => (kept_along C (hs.outs (.nonce 0) n)).1
  choose cC hcC using fun n => (kept_along C (hs.outs (.noise 0) n)).1
  obtain ⟨cT, hcT⟩ := trueFit five (tk key) ht _ _ 17 (by omega) ha.true true
  simp only [hf] at hcN hcC
  rw [hdeg] at hcT
  have hthree : ∀ j ∈ three, j ∈ hon (tk key) ∧ j ∈ holders (tk key) true := fun j hj => by
    have h3 : j.val < 3 := mem_three.1 hj
    refine ⟨(hon_five hhome).2 (by omega), ?_⟩
    show j ∈ (tk key).signers.sort (· ≤ ·)
    rw [mem_sort, tk_keepers hhome]; exact hj
  have held_at : ∀ j ∈ three, ∀ h : Affine, KeptOnly (tk key) (place (tk key) true 7) h →
      eval (tk key) j (ownT T (runK (tk key) T δ (vK key z.1.runs.length T δ) 18 j)) h =
        h (along (tk key) (pointsOf (tk key) (oG z key T δ)) (five.point j)) := by
    intro j hj h hh
    obtain ⟨hjh, hjs⟩ := hthree j hj
    refine hh _ _ fun e he _ => ?_
    rw [Tru.along_seat ht ha.true (by omega) hjs (he.trans_le (place_mono (tk key) true (show 7 ≤ 17 + 1 by omega))),
      points18K hk ha hjh]
    rfl
  let cond (n : ℕ) : Prop := (coinOf (tk key) (γG z key T δ) 0).isSome ∧ n < 2816
  let idx (n : ℕ) : ℕ := 2816 * candidateOf (tk key) (γG z key T δ 3) 0 + n
  refine ⟨by rw [hκ]; exact htold, fun m n => ((cN n m).1, if cond n then (cT m (idx n)).2 else 0),
    fun m n => ((cC n m).1, 0), fun j hj => ?_, fun j hj => ?_, ?_, fun j => ?_⟩
  · rw [loadOwn_out hk j (by simp) (by simp), hκ]
    funext n
    refine Prod.ext ?_ ?_
    · show eval (tk key) j _ _ = _
      rw [held_at j hj _ (hs.outs (.nonce 0) n), curve_fst]
      have := congrArg Prod.fst (hcN n (five.point j))
      rw [curveT_fst] at this
      exact this
    · show (if cond n then (points (tk key) j _ true (idx n)).2 else 0) = _
      rw [curve_snd]
      split_ifs with hc
      · rw [points18K hk ha (hthree j hj).1]
        have := congrArg (fun v : Vals => (v (idx n)).2) (hcT j (hthree j hj).2)
        simp only [cut] at this
        rw [if_pos (by
          have hl : candidateOf (tk key) (γG z key T δ 3) 0 < (tk key).candidates :=
            live_lt _ 0 (by unfold Task.candidates; have : (tk key).attempts = 4 := rfl; omega)
          have hc2 : (count (tk key) true).2 = 2816 * (tk key).candidates + 32 := rfl
          show idx n < (count (tk key) true).2
          rw [hc2]; simp only [idx]; have := hc.2; nlinarith)] at this
        rw [this, curve_snd]
      · simp
  · rw [loadOwn_out hk j (by simp) (by simp), hκ]
    funext n
    refine Prod.ext ?_ ?_
    · show eval (tk key) j _ _ = _
      rw [held_at j hj _ (hs.outs (.noise 0) n), curve_fst]
      have := congrArg Prod.fst (hcC n (five.point j))
      rw [curveT_fst] at this
      exact this
    · show 0 = _
      rw [curve_snd]; simp
  · show (cC 0 0).1 = _
    have h0 := congrArg Prod.fst (hcC 0 0)
    rw [curveT_zero] at h0
    rw [← h0, (kept_along C (hs.outs (.noise 0) 0)).2]
    exact hc0
  · show (cC (1 + j) 0).1 = _
    have h0 := congrArg Prod.fst (hcC (1 + j) 0)
    rw [curveT_zero] at h0
    rw [← h0, (kept_along C (hs.outs (.noise 0) (1 + j))).2]
    exact hcj j
end MoulinMajority.Packed.Wit
