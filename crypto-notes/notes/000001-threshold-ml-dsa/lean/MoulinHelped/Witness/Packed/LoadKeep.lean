import MoulinHelped.Witness.Packed.LoadBase
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair}

abbrev oK (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) : Party five → PartyState five :=
  oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)

theorem loadCurve_fst (f : ℕ) (c : ℕ → Vals) (e k : ℕ) : (curve f c e k).1 = ∑ m ∈ range (f + 1), (e : Moulin.Fp) ^ m * (c m k).1 := by
  simp [curve, Prod.fst_sum]
theorem loadCurve_snd (f : ℕ) (c : ℕ → Vals) (e k : ℕ) : (curve f c e k).2 = ∑ m ∈ range (f + 1), (e : Fq) ^ m * (c m k).2 := by
  simp [curve, Prod.snd_sum]

theorem handed18 (hhome : key.committee = 0) {y₀ y z' : Play five} {x : Move five} (ha : AtLock g key z T δ y₀ y z' x)
    (j : Party five) : (runK (tk key) T δ (vK key z.1.runs.length T δ) 18 j).own.1.received = (oK z key T δ j).received := by
  have ht : Ok (tk key) := tp_pack hhome
  rw [runK_own_succ]
  have hl : (runK (tk key) T δ (vK key z.1.runs.length T δ) 17 j).transcript.past.length = 17 := by
    rw [runK_dg]; simp [DK, LK_length]
  show (runK (tk key) T δ (vK key z.1.runs.length T δ) 17 j).transcript.task.receives _ _ _ = _
  rw [hl, runK_dg]
  funext b i p
  have h18 : place (tk key) b (17 + 1) = place (tk key) b 11 := place_high (by omega)
  rw [show (DK (tk key) (vK key z.1.runs.length T δ) 17).task = tk key from rfl,
    hands_keep ht.packed (by rw [h18]; omega) _ _ i,
    runK_handed ht (n := 17) le_rfl (ha.goes.mono (by omega)) j]
  rfl

theorem points18 (hhome : key.committee = 0) {y₀ y z' : Play five} {x : Move five} (ha : AtLock g key z T δ y₀ y z' x)
    {j : Party five} (hj : j ∉ five.corrupt) (b : Bool) (p : ℕ) :
    points (tk key) j (ownT T (runK (tk key) T δ (vK key z.1.runs.length T δ) 18 j)) b p = pointsOf (tk key) (oK z key T δ) b j p := by
  show _ = points (tk key) j (oK z key T δ j) b p
  refine points_congr ?_ ?_
  · rw [ownT_keys hj]; exact (build_keys _ _ _ _ 17 j).symm
  · show (runK (tk key) T δ (vK key z.1.runs.length T δ) 18 j).own.1.received b j p = _
    rw [handed18 hhome ha]

theorem passedQ (hp : ∀ p ∈ z.1.committed, p.1.1 = .keygen 0) :
    ((passedAfter (loadP z key T δ) (ridK (tk key) (vK key z.1.runs.length T δ))).lookup
      (ridK (tk key) (vK key z.1.runs.length T δ))).getD 0 = 0 := by
  have hn : z.1.committed.lookup (ridK (tk key) (vK key z.1.runs.length T δ)) = none :=
    lookup_none' _ _ fun p hp' he => by have := hp p hp'; rw [he] at this; cases this
  have hP : loadP z key T δ = z.1.committed ++ [(ridK (tk key) (vK key z.1.runs.length T δ), 0)] := by
    simp only [loadP, passedAfter, hn, Option.isSome_none, Bool.false_eq_true, if_false]
  have hl : (loadP z key T δ).lookup (ridK (tk key) (vK key z.1.runs.length T δ)) = some 0 := by
    rw [hP, List.lookup_append, hn]; simp [List.lookup]
  simp only [passedAfter, hl, Option.isSome_some, if_true, Option.getD_some]

theorem loadOwn_m (hp : ∀ p ∈ z.1.committed, p.1.1 = .keygen 0) (j : Party five) (n : ℕ) : loadOwn z key T δ j .keyMask n =
    ((if n < 2816 then (points (tk key) j (ownT T (runK (tk key) T δ (vK key z.1.runs.length T δ) 18 j)) true
      (rest (tk key) true + n)).1 else 0), 0) := by
  have hq := passedQ (z := z) (key := key) (T := T) (δ := δ) hp
  have e1 : loadOwn z key T δ j .keyMask = (κK key z.1.runs.length T δ).out j
      (ownT T (runK (tk key) T δ (vK key z.1.runs.length T δ) 18 j)) .keyMask := by
    simp only [loadOwn, Function.update_of_ne (show Output.keyMask ≠ Output.key by intro h; cases h), loadE, entryAtK]
    rw [hq]
    funext n'
    simp only [Pi.add_apply, Pi.single_apply, if_neg (show Output.keyMask ≠ Output.pad by intro h; cases h)]
    simp
  rw [e1]
  show (eval (tk key) j (ownT T (runK (tk key) T δ (vK key z.1.runs.length T δ) 18 j))
    (below 2816 (keptValue (tk key)) n), (0 : Fq)) = _
  unfold below
  split_ifs
  · rfl
  · simp [eval]

theorem loadOwn_key (j : Party five) : loadOwn z key T δ j .key = cut (2944, 1280) ((z.2.1.share (ta key) j).getD 0) := by
  simp only [loadOwn, Function.update_self]
end MoulinHelped.Packed.Wit
