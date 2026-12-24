import MoulinHelped.Witness.Packed.LoadKeep
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair}

theorem three_C {j : Party five} (hj : j ∈ three) : j ∉ five.corrupt := by
  rw [mem_C]; simp [three] at hj; omega

theorem share_line (hk : KeyFive g five z key) :
    ∃ u : ℕ → Vals, ∀ j ∈ three, (z.2.1.share (ta key) j).getD 0 = curve 1 u (five.point j) := by
  obtain ⟨-, -, -, hst, -, ⟨c, hc⟩, -⟩ := hk
  refine ⟨c, fun j hj => ?_⟩
  have hjC := three_C hj
  obtain ⟨v, hv⟩ := hst j (by rw [five_on0]; exact mem_sdiff.2 ⟨mem_univ _, hjC⟩)
  have hsome : (z.2.1.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome := List.find?_isSome.2 ⟨_, hv, by simp⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hym := List.mem_of_find?_eq_some hy
  have hyp := List.find?_some hy
  simp only [decide_eq_true_eq] at hyp
  obtain ⟨hy1, hy2⟩ := hyp
  have hval := hc j (mem_sdiff.2 ⟨mem_univ _, hjC⟩) y.2.2 (by rw [← hy1, ← hy2]; exact hym)
  have hold : j ∈ (ta key).parties := hj
  simp only [State.share, if_pos hold, hy, Option.map_some, Option.getD_some]
  exact hval

theorem tk_f (hhome : key.committee = 0) : (tk key).f = 1 := by
  show five.f key.committee = 1; rw [hhome]; rfl

theorem kept_line (hhome : key.committee = 0) {y₀ y z' : Play five} {x : Move five} (ha : AtLock g key z T δ y₀ y z' x) :
    ∃ c : ℕ → Vals, ∀ j ∈ three, ∀ n < 2816, (pointsOf (tk key) (oK z key T δ) true j (rest (tk key) true + n)).1 =
      (curve 1 c (five.point j) (rest (tk key) true + n)).1 := by
  obtain ⟨c, hc⟩ := trueFit five (tk key) (tp_pack hhome) _ _ 17 (by omega) ha.true true
  refine ⟨c, fun j hj n hn => ?_⟩
  have hjs : j ∈ dealtTo (tk key) true := by
    show j ∈ (tk key).holders.sort (· ≤ ·)
    rw [mem_sort, tk_holders hhome]; exact hj
  have h := congrFun (hc j hjs) (rest (tk key) true + n)
  have hcount : (count (tk key) true).1 = rest (tk key) true + 2856 + 256 * (tk key).attempts + 16 * (plan (tk key)).k1 +
    16 * (plan (tk key)).k2 + (tk key).macCount.1 := rfl
  have hp : rest (tk key) true + n < place (tk key) true (min 17 10 + 1) := by
    rw [show min 17 10 + 1 = 11 by rfl]
    have := place_le (t := tk key) (b := true) 3
    rw [place_three] at this; omega
  simp only [cut, if_pos hp] at h
  have h1 := congrArg Prod.fst h
  simp only [degree, if_true, tk_f hhome] at h1
  exact h1

theorem keep_line (hk : KeyFive g five z key) {y₀ y z' : Play five} {x : Move five} (ha : AtLock g key z T δ y₀ y z' x) :
    ∃ A : ℕ → Vals, ∀ j ∈ three, loadOwn z key T δ j .key - loadOwn z key T δ j .keyMask = curve 1 A (five.point j) := by
  obtain ⟨u, hu⟩ := share_line hk
  obtain ⟨-, hhome, -, -, -, -, -, -, -, hpass⟩ := hk
  obtain ⟨c, hc⟩ := kept_line hhome ha
  let cm : ℕ → Vals := fun k n => ((if n < 2816 then (c k (rest (tk key) true + n)).1 else 0), 0)
  refine ⟨fun k => cut (2944, 1280) (u k) - cm k, fun j hj => ?_⟩
  have hm : loadOwn z key T δ j .keyMask = curve 1 cm (five.point j) := by
    funext n
    rw [loadOwn_m hpass]
    apply Prod.ext
    · rw [loadCurve_fst]
      simp only [cm]
      split_ifs with h
      · rw [points18 hhome ha (three_C hj), hc j hj n h, loadCurve_fst]
      · simp
    · rw [loadCurve_snd]; simp [cm]
  rw [loadOwn_key, hu j hj, hm]
  have e : cut (2944, 1280) (curve 1 u (five.point j)) = curve 1 (fun k => cut (2944, 1280) (u k)) (five.point j) := by
    simp only [curve]
    exact (map_sum (cutL (2944, 1280)) _ _).trans (Finset.sum_congr rfl fun k _ => (cutL (2944, 1280)).map_smul _ _)
  rw [e]
  simp only [curve, ← Finset.sum_sub_distrib, smul_sub]
end MoulinHelped.Packed.Wit
